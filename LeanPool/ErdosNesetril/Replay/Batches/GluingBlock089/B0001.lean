/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block089.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000



public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block089.Rows008From000

open EN.Certificate.ReplayGluingRows.Block089
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v17858 v21580 v22932 v23298 v22932 v23298 v31359 v31709 v34779 v43751 v38449 v4386\
    6 v38449 v43866 v44923 v44963;v09134 v12083 v13002 v13361;v17859 v21583 v22940 v23309 v22935 v\
    23303 v31364 v31715 v34781 v43755 v38473 v43896 v38452 v43872 v44920 v44960;v09141 v12078 v129\
    06 v13265;v17860 v21582 v22941 v23308 v22933 v23300 v31362 v31713 v34782 v43754 v38475 v43895 \
    v38453 v43870 v44903 v44943;v09141 v12078 v12906 v13265;v17860 v21582 v22941 v23308 v22933 v23\
    300 v31362 v31713 v34782 v43754 v38475 v43895 v38453 v43870 v44903 v44943;v06266 v08721 v1253\
    0 v12623;v18440 v22532 v22719 v26553 v25854 v26750 v32203 v32324 v28443 v38267 v31383 v38808 v\
    37214 v38894 v40987 v41057;v06315 v08798 v12579 v12743;v18447 v22534 v22728 v26566 v25843 v267\
    35 v32194 v32315 v28444 v38268 v31385 v38821 v37208 v38888 v40988 v41066;v18449 v22539 v22732 \
    v26567 v25850 v26743 v32199 v32320 v28447 v38275 v31388 v38810 v37210 v38889 v40989 v41065;v06\
    322 v08791 v12561 v12691;v18451 v22542 v22729 v26568 v25859 v26761 v32208 v32329 v28446 v3827\
    9 v31386 v38822 v37212 v38893 v40983 v41052;v06266 v08721 v12530 v12623;v18440 v22719 v22532 v\
    26553 v28443 v31383 v38267 v38808 v25854 v32203 v26750 v32324 v37214 v40987 v38894 v41057;v063\
    15 v08798 v12579 v12743;v18447 v22728 v22534 v26566 v28444 v31385 v38268 v38821 v25843 v32194 \
    v26735 v32315 v37208 v40988 v38888 v41066;v06322 v08791 v12561 v12691;v18451 v22729 v22542 v26\
    568 v28446 v31386 v38279 v38822 v25859 v32208 v26761 v32329 v37212 v40983 v38893 v41052;v1844\
    9 v22732 v22539 v26567 v28447 v31388 v38275 v38810 v25850 v32199 v26743 v32320 v37210 v40989 v\
    38889 v41065;v18717 v22967 v22975 v27023 v28535 v31410 v38290 v38835 v28553 v38309 v31429 v388\
    51 v40955 v45136 v45154 v45305"

/-- Consecutive entries of Row012From000Witnesses, part 0. -/
noncomputable def Row012From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;v17858/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
    es.P\
    art0001.maskMove196 v21580/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove216 v22932/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove236 v23298/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove250 v22932/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v23298/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v31359/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v31709/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v34779/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v43751/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v3\
    8449/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve375 v43866/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove389 v38449/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove403 v43866/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove420 v44923/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove437 v44963/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove454;v09134/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v12083/EN.Certificate.ReplayGluingRows.Bl\
    ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v13002/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184 v13361/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194;v17859/EN.Certifi\
    cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v21583/EN\
    .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove216 v\
    22940/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove236 v23309/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove250 v22935/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove264 v23303/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove278 v31364/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove291 v31715/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v34781/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v43755/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v38473/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v43896/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v38452/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v43872/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove42\
    0 v44920/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove436 v44960/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove453;v09141/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove86 v12078/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove145 v12906/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove184 v13265/EN.Certificate.ReplayGluingRows.Block089.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194;v17860/EN.Certificate.ReplayGluingRows.Block0\
    89.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v21582/EN.Certificate.ReplayGluingRow\
    s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v22941/EN.Certificate.ReplayG\
    luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v23308/EN.Certificate\
    .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v22933/EN.Cer\
    tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v2330\
    0/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove2\
    78 v31362/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove291 v31713/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove313 v34782/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove333 v43754/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove355 v38475/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove375 v43895/EN.Certificate.ReplayGluingRows.Block089.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v38453/EN.Certificate.ReplayGluingRows.Bloc\
    k089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v43870/EN.Certificate.ReplayGluingR\
    ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v44903/EN.Certificate.Repla\
    yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v44943/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454;v09141/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v120\
    78/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    147 v12906/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove185 v13265/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove195;v17860/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove200 v21582/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove220 v22941/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove237 v23308/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v22933/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v23300/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v31362/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v31713/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v34782/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v4\
    3754/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve357 v38475/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove376 v43895/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove390 v38453/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove404 v43870/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove421 v44903/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v44943/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455;v06266/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v08721/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v12530/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178 v12623/EN.Certifi\
    cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191;v18440/EN\
    .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v\
    22532/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove221 v22719/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove238 v26553/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove252 v25854/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove266 v26750/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove280 v32203/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v32324/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v28443/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v38267/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v31383/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v38808/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v37214/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove40\
    6 v38894/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove423 v40987/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove440 v41057/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove456;v06315/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove82 v08798/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove141 v12579/EN.Certificate.ReplayGluingRows.Block089.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180 v12743/EN.Certificate.ReplayGluingRows.Block0\
    89.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192;v18447/EN.Certificate.ReplayGluingRow\
    s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v22534/EN.Certificate.ReplayG\
    luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v22728/EN.Certificate\
    .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v26566/EN.Cer\
    tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v2584\
    3/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove2\
    66 v26735/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove280 v32194/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove295 v32315/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove317 v28444/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove336 v38268/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove359 v31385/EN.Certificate.ReplayGluingRows.Block089.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v38821/EN.Certificate.ReplayGluingRows.Bloc\
    k089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v37208/EN.Certificate.ReplayGluingR\
    ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v38888/EN.Certificate.Repla\
    yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v40988/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v41066/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456;v18\
    449/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e201 v22539/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove221 v22732/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove238 v26567/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove252 v25850/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove266 v26743/EN.Certificate.ReplayGluingRows.Block089.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove280 v32199/EN.Certificate.ReplayGluingRows.Block089.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v32320/EN.Certificate.ReplayGluingRows.Bl\
    ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v28447/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v38275/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v31388/EN.Certifi\
    cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v38810/EN\
    .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v\
    37210/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove406 v38889/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove423 v40989/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove439 v41065/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove456;v06322/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove82 v08791/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v12561/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179 v12691/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191;v18451/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v22542/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v22729/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v26568/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 \
    v25859/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move267 v26761/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove280 v32208/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove295 v32329/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove317 v28446/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove336 v38279/EN.Certificate.ReplayGluingRows.Block089.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v31386/EN.Certificate.ReplayGluingRows.Block08\
    9.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v38822/EN.Certificate.ReplayGluingRows\
    .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v37212/EN.Certificate.ReplayGl\
    uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v38893/EN.Certificate.\
    ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v40983/EN.Cert\
    ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v41052\
    /EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove45\
    6;v06266/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove53 v08721/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove112 v12530/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove170 v12623/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove186;v18440/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove202 v22719/EN.Certificate.ReplayGluingRows.Block089.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v22532/EN.Certificate.ReplayGluingRows.Block0\
    89.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v26553/EN.Certificate.ReplayGluingRow\
    s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v28443/EN.Certificate.ReplayG\
    luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v31383/EN.Certificate\
    .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v38267/EN.Cer\
    tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v3880\
    8/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove3\
    18 v25854/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove337 v32203/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove360 v26750/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove379 v32324/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0003.maskMove393 v37214/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0003.maskMove409 v40987/EN.Certificate.ReplayGluingRows.Block089.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v38894/EN.Certificate.ReplayGluingRows.Bloc\
    k089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v41057/EN.Certificate.ReplayGluingR\
    ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457"

/-- Consecutive entries of Row012From000Witnesses, part 1. -/
noncomputable def Row012From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v06315/EN.Certificate.Repla\
    yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v08798/EN.Certificat\
    e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v12579/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172 v127\
    43/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    187;v18447/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove202 v22728/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove223 v22534/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove240 v26566/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove253 v28444/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove268 v31385/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v38268/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v38821/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v25843/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v32194/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v26735/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v3\
    2315/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve393 v37208/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove408 v40988/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove424 v38888/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove441 v41066/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove457;v06322/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v08791/EN.Certificate.ReplayGluingRows.Block089.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v12561/EN.Certificate.ReplayGluingRows.Bl\
    ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171 v12691/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186;v18451/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v22729/EN.Certifi\
    cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v22542/EN\
    .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v\
    26568/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove253 v28446/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove268 v31386/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove281 v38279/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove296 v38822/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove318 v25859/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v32208/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v26761/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v32329/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v37212/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v40983/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v38893/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove44\
    2 v41052/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove457;v18449/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove202 v22732/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove223 v22539/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove240 v26567/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove253 v28447/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v31388/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v38275/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v38810/EN.Certificate.Replay\
    GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v25850/EN.Certificat\
    e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v32199/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v267\
    43/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    379 v32320/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove393 v37210/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove409 v40989/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove424 v38889/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove442 v41065/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove457;v18717/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v22967/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v22975/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v27023/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v28535/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v31410/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v3\
    8290/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve298 v38835/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove320 v28553/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove339 v38309/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove361 v31429/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove380 v38851/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v40955/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v45136/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v45154/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443 v45305/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458"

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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
    ";;;;;;;;;;;;;v03264 v03510;v09146 v12136 v13028 v13387;v03199 v03445;v09153 v12131 v1302\
      2 v13381;v03199 v03445;v09153 v12131 v13022 v13381;v02758 v03079;v08271 v08756 v10004 v1\
      0199;v02724 v03059;v08231 v08714 v09983 v10180;v08243 v08721 v09990 v10187;v02648 v03038\
      \x3bv08257 v08749 v09997 v10193;v02758 v03079;v08271 v10004 v08756 v10199;v02724 v03059;\
      v08231 v09983 v08714 v10180;v02648 v03038;v08257 v09997 v08749 v10193;v08243 v09990 v087\
      21 v10187;v10325 v13537 v13543 v14647"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;v03264/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove29 v03510/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove49;v09146/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove66 v12136/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove97 v13028/EN.Certificate.ReplayGluingRows.Block089.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v13387/EN.Certificate.ReplayGluingRows.Block0\
    89.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v03199/EN.Certificate.ReplayGluingRow\
    s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30 v03445/EN.Certificate.ReplayGl\
    uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50;v09153/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v12131/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v13022/EN\
    .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v\
    13381/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove157;v03199/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove32 v03445/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove52;v09153/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove69 v12131/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove100 v13022/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove130 v13381/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v02758/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25 v03079/EN.Certificate.ReplayGluingR\
    ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45;v08271/EN.Certificate.Replay\
    GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v08756/EN.Certificate\
    .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v10004/EN.Cer\
    tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v1019\
    9/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    62;v02724/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove25 v03059/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove45;v08231/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove77 v08714/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove108 v09983/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove137 v10180/EN.Certificate.ReplayGluingRows.Block089.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v08243/EN.Certificate.ReplayGluingRows.Block08\
    9.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v08721/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v09990/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10187/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v02648/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25 v03038/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45;v\
    08257/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove77 v08749/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove108 v09997/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove137 v10193/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove163;v02758/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove11 v03079/EN.Certificate.ReplayGluingRows.Block089.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove37;v08271/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v10004/EN.Certificate.ReplayGluingRows.Bloc\
    k089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v08756/EN.Certificate.ReplayGluingR\
    ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v10199/EN.Certificate.Repla\
    yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v02724/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v03059/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37;v0823\
    1/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7\
    9 v09983/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove109 v08714/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove138 v10180/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove164;v02648/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove11 v03038/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove37;v08257/EN.Certificate.ReplayGluingRows.Block089.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v09997/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v08749/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v10193/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165;v08243/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v09990/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v08721/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 \
    v10187/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move164;v10325/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove81 v13537/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove111 v13543/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove140 v14647/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove167"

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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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

end EN.Certificate.ReplayGluingRows.Block089.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block089.Rows008From000

open EN.Certificate.ReplayGluingRows.Block089
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v17861 v21592 v22951 v23327 v22951 v23327 v31375 v31730 v34790 v43775 v38485 v43\
    920 v38485 v43920 v44919 v44959;v09153 v12131 v12927 v13286;v17862 v21591 v22952 v23326 v2294\
    5 v23320 v31371 v31726 v34791 v43774 v38487 v43919 v38486 v43916 v44901 v44941;v09153 v12131 v\
    12927 v13286;v17862 v21591 v22952 v23326 v22945 v23320 v31371 v31726 v34791 v43774 v38487 v439\
    19 v38486 v43916 v44901 v44941;v06280 v08756 v12540 v12641;v18441 v22533 v22721 v26558 v25841 \
    v26730 v32191 v32312 v28451 v38272 v31388 v38814 v37211 v38891 v40989 v41059;v06364 v08903 v12\
    567 v12736;v18452 v22531 v22739 v26591 v25838 v26728 v32189 v32310 v28457 v38266 v31398 v3883\
    0 v37205 v38886 v40990 v41069;v18454 v22532 v22743 v26592 v25840 v26729 v32190 v32311 v28460 v\
    38267 v31400 v38815 v37207 v38887 v40991 v41068;v06371 v08896 v12550 v12705;v18456 v22537 v227\
    40 v26593 v25844 v26732 v32193 v32314 v28459 v38273 v31399 v38831 v37213 v38892 v40985 v41054;\
    v06280 v08756 v12540 v12641;v18441 v22721 v22533 v26558 v28451 v31388 v38272 v38814 v25841 v32\
    191 v26730 v32312 v37211 v40989 v38891 v41059;v06364 v08903 v12567 v12736;v18452 v22739 v2253\
    1 v26591 v28457 v31398 v38266 v38830 v25838 v32189 v26728 v32310 v37205 v40990 v38886 v41069;v\
    06371 v08896 v12550 v12705;v18456 v22740 v22537 v26593 v28459 v31399 v38273 v38831 v25844 v321\
    93 v26732 v32314 v37213 v40985 v38892 v41054;v18454 v22743 v22532 v26592 v28460 v31400 v38267 \
    v38815 v25840 v32190 v26729 v32311 v37207 v40991 v38887 v41068;v18718 v22969 v22977 v27028 v28\
    537 v31415 v38296 v38838 v28561 v38315 v31434 v38857 v40964 v45139 v45157 v45308"

/-- Consecutive entries of Row014From000Witnesses, part 0. -/
noncomputable def Row014From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;v17861/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves\
    .Part0001.maskMove196 v21592/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove216 v22951/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove236 v23327/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v22951/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v23327/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v31375/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v31730/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v34790/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v43775/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 \
    v38485/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move375 v43920/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove389 v38485/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove403 v43920/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove420 v44919/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove437 v44959/EN.Certificate.ReplayGluingRows.Block089.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove454;v09153/EN.Certificate.ReplayGluingRows.Block08\
    9.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v12131/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145 v12927/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184 v13286/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194;v17862/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v21591/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove21\
    8 v22952/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove236 v23326/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove250 v22945/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove264 v23320/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove278 v31371/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove292 v31726/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v34791/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v43774/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v38487/EN.Certificate.Replay\
    GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v43919/EN.Certificat\
    e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v38486/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v439\
    16/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    420 v44901/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove437 v44941/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove454;v09153/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove88 v12131/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove147 v12927/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove185 v13286/EN.Certificate.ReplayGluingRows.Block089.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195;v17862/EN.Certificate.ReplayGluingRows.Bloc\
    k089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v21591/EN.Certificate.ReplayGluingR\
    ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v22952/EN.Certificate.Repla\
    yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v23326/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v22945/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v23\
    320/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e279 v31371/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove294 v31726/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove316 v34791/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove335 v43774/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove357 v38487/EN.Certificate.ReplayGluingRows.Block089.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove376 v43919/EN.Certificate.ReplayGluingRows.Block089.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v38486/EN.Certificate.ReplayGluingRows.Bl\
    ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v43916/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v44901/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v44941/EN.Certifi\
    cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455;v06280/EN\
    .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v0\
    8756/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve141 v12540/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove178 v12641/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove191;v18441/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove201 v22533/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove221 v22721/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v26558/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v25841/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v26730/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v32191/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v32312/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v28451/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 \
    v38272/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move359 v31388/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove378 v38814/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove391 v37211/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove405 v38891/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove422 v40989/EN.Certificate.ReplayGluingRows.Block089.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v41059/EN.Certificate.ReplayGluingRows.Block08\
    9.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456;v06364/EN.Certificate.ReplayGluingRows\
    .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v08903/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v12567/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180 v12736/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192;v18452/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove20\
    1 v22531/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove222 v22739/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove238 v26591/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove252 v25838/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove266 v26728/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove280 v32189/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v32310/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v28457/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v38266/EN.Certificate.Replay\
    GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v31398/EN.Certificat\
    e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v38830/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v372\
    05/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    405 v38886/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove422 v40990/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove439 v41069/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove456;v18454/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove201 v22532/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove222 v22743/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v26592/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v25840/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v26729/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v32190/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v32311/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v2\
    8460/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve336 v38267/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove359 v31400/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove377 v38815/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove392 v37207/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove405 v38887/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v40991/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v41068/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456;v06371/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v08896/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v12550/EN.Certifi\
    cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180 v12705/EN\
    .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191;v\
    18456/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove201 v22537/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove222 v22740/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove238 v26593/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove252 v25844/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove266 v26732/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v32193/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v32314/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v28459/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v38273/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v31399/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v38831/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    1 v37213/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove405 v38892/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove422 v40985/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove440 v41054/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove456;v06280/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove53 v08756/EN.Certificate.ReplayGluingRows.Block089.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v12540/EN.Certificate.ReplayGluingRows.Block0\
    89.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v12641/EN.Certificate.ReplayGluingRow\
    s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186;v18441/EN.Certificate.ReplayG\
    luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v22721/EN.Certificate\
    .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v22533/EN.Cer\
    tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v2655\
    8/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove2\
    53 v28451/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove268 v31388/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove282 v38272/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove297 v38814/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove318 v25841/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove337 v32191/EN.Certificate.ReplayGluingRows.Block089.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v26730/EN.Certificate.ReplayGluingRows.Bloc\
    k089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v32312/EN.Certificate.ReplayGluingR\
    ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v37211/EN.Certificate.Repla\
    yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v40989/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v38891/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v41\
    059/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e457;v06364/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove53 v08903/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove112 v12567/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove172 v12736/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove187;v18452/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove202 v22739/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v22531/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v26591/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v28457/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v31398/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v38266/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v3\
    8830/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve318 v25838/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove337 v32189/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove360 v26728/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove379 v32310/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove393 v37205/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v40990/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v38886/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v41069/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457"

/-- Consecutive entries of Row014From000Witnesses, part 1. -/
noncomputable def Row014From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v06371/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v08896/EN.Certifi\
    cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v12550/EN\
    .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172 v\
    12705/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove186;v18456/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove202 v22740/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove223 v22537/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove240 v26593/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove253 v28459/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v31399/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v38273/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v38831/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v25844/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v32193/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v26732/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove37\
    9 v32314/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove393 v37213/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove408 v40985/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove425 v38892/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove441 v41054/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove457;v18454/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v22743/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v22532/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v26592/EN.Certificate.Replay\
    GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v28460/EN.Certificat\
    e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v31400/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v382\
    67/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    297 v38815/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove319 v25840/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove337 v32190/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove360 v26729/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove379 v32311/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove393 v37207/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v40991/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v38887/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v41068/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457;v18718/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v22969/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v2\
    2977/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve241 v27028/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove254 v28537/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove269 v31415/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove283 v38296/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove298 v38838/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v28561/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v38315/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v31434/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v38857/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v40964/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v45139/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 \
    v45157/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move443 v45308/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove458"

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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
    ";;;;;;;;;;;;;;;v03149 v03395;v09166 v12119 v12913 v13272;v03165 v03411;v09177 v12124 v12920 v1\
    3279;v02755 v02983;v08269 v08707 v09850 v10107;v02742 v03004;v08236 v08665 v09829 v10086;v0824\
    1 v08672 v09836 v10093;v02682 v02962;v08262 v08700 v09843 v10100;v02611 v02907;v08310 v09899 v\
    08861 v10132;v02593 v02886;v08250 v09878 v08735 v10126;v02572 v02865;v08305 v09892 v08854 v101\
    25;v08281 v09885 v08777 v10133;v10332 v13489 v13584 v14624"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v03149/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove29 v03395/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove49;v09166/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove66 v12119/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove97 v12913/EN.Certificate.ReplayGluingRows.Block089.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v13272/EN.Certificate.ReplayGluingRows.Bloc\
    k089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v03165/EN.Certificate.ReplayGluingR\
    ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29 v03411/EN.Certificate.Replay\
    GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49;v09177/EN.Certificate\
    .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v12124/EN.Cert\
    ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v12920/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove12\
    9 v13279/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove157;v02755/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove26 v02983/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove46;v08269/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove78 v08707/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove108 v09850/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10107/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v02742/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove26 v03004/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46;v08236/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v08665/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v09829/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v1\
    0086/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve162;v08241/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove78 v08672/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove108 v09836/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove137 v10093/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove162;v02682/EN.Certificate.ReplayGluingRows.Block089.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove25 v02962/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46;v08262/EN.Certificate.ReplayGluingRows.Bloc\
    k089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v08700/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v09843/EN.Certificate.Replay\
    GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10100/EN.Certificat\
    e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v02611/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12 v0290\
    7/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove3\
    7;v08310/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove80 v09899/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove109 v08861/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove138 v10132/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove165;v02593/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove11 v02886/EN.Certificate.ReplayGluingRows.Block089.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove37;v08250/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v09878/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v08735/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v10126/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v02572/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v02865/EN\
    .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37;v0\
    8305/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve79 v09892/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove109 v08854/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove138 v10125/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove165;v08281/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove80 v09885/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove109 v08777/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v10133/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v10332/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v13489/EN.Certificate.Repla\
    yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v13584/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v14624/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169"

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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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

end EN.Certificate.ReplayGluingRows.Block089.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block089.Rows016From000

open EN.Certificate.ReplayGluingRows.Block089
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v17864 v21589 v22946 v23318 v22946 v23318 v31368 v31723 v34794 v43772 v38\
      489 v43914 v38489 v43914 v44897 v44937;v09177 v12124 v12920 v13279;v17866 v21590 v22947 \
      v23319 v22947 v23319 v31369 v31724 v34796 v43773 v38491 v43915 v38491 v43915 v44900 v449\
      40;v06294 v08742 v12540 v12634;v18442 v22526 v22723 v26554 v25841 v26721 v32161 v32272 v\
      28456 v38264 v31390 v38812 v37211 v38882 v40959 v41010;v06378 v08882 v12574 v12718;v1845\
      3 v22523 v22741 v26573 v25839 v26719 v32159 v32270 v28462 v38257 v31402 v38828 v37206 v3\
      8876 v40960 v41014;v18458 v22524 v22750 v26574 v25840 v26720 v32160 v32271 v28474 v3825\
      8 v31402 v38813 v37207 v38877 v40960 v41013;v06392 v08875 v12560 v12698;v18460 v22530 v2\
      2745 v26575 v25842 v26723 v32163 v32274 v28471 v38265 v31405 v38829 v37212 v38883 v4095\
      8 v41009;v06273 v08728 v12536 v12629;v18444 v22720 v22535 v26555 v28452 v31387 v38270 v3\
      8811 v25855 v32178 v26751 v32299 v37222 v40968 v38908 v41029;v06343 v08833 v12529 v12622\
      \x3bv18455 v22734 v22536 v26579 v28458 v31392 v38271 v38825 v25846 v32176 v26736 v32297 \
      v37214 v40969 v38894 v41033;v06350 v08826 v12522 v12615;v18465 v22735 v22545 v26581 v284\
      64 v31393 v38285 v38825 v25860 v32180 v26762 v32301 v37221 v40967 v38907 v41028;v18462 v\
      22738 v22541 v26580 v28465 v31395 v38278 v38811 v25851 v32177 v26744 v32298 v37219 v4097\
      0 v38901 v41032;v18719 v22968 v22979 v27024 v28538 v31414 v38293 v38836 v28566 v38313 v3\
      1436 v38855 v40966 v45137 v45156 v45306"

/-- Consecutive entries of Row016From000Witnesses, part 0. -/
noncomputable def Row016From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;v17864/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMov\
    es.Part0001.maskMove196 v21589/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove216 v22946/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove236 v23318/EN.Certificate.ReplayGluingRows.Block089.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v22946/EN.Certificate.ReplayGluingRows.Block08\
    9.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v23318/EN.Certificate.ReplayGluingRows\
    .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v31368/EN.Certificate.ReplayGl\
    uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v31723/EN.Certificate.\
    ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v34794/EN.Cert\
    ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v43772\
    /EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove35\
    3 v38489/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove375 v43914/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove389 v38489/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove403 v43914/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove420 v44897/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove437 v44937/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454;v09177/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v12124/EN.Certificate.ReplayGluingRow\
    s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v12920/EN.Certificate.ReplayG\
    luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185 v13279/EN.Certificate\
    .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195;v17866/EN.Cer\
    tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v2159\
    0/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove2\
    16 v22947/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove236 v23319/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove250 v22947/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove265 v23319/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove279 v31369/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove294 v31724/EN.Certificate.ReplayGluingRows.Block089.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v34796/EN.Certificate.ReplayGluingRows.Bloc\
    k089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v43773/EN.Certificate.ReplayGluingR\
    ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v38491/EN.Certificate.Repla\
    yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v43915/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v38491/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v43\
    915/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e421 v44900/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove438 v44940/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove455;v06294/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove82 v08742/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove141 v12540/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove179 v12634/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191;v18442/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v22526/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v22723/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v26554/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v25841/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v2\
    6721/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve280 v32161/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove295 v32272/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove317 v28456/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove336 v38264/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove359 v31390/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v38812/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v37211/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v38882/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v40959/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v41010/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456;v06378/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v\
    08882/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove141 v12574/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove180 v12718/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove192;v18453/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove201 v22523/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove222 v22741/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v26573/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v25839/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v26719/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v32159/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v32270/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v28462/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove33\
    6 v38257/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove359 v31402/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove377 v38828/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove391 v37206/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove405 v38876/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove422 v40960/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v41014/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456;v18458/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v22524/EN.Certificate.Replay\
    GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v22750/EN.Certificat\
    e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v26574/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v258\
    40/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    267 v26720/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove280 v32160/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove295 v32271/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove317 v28474/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove336 v38258/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove359 v31402/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v38813/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v37207/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v38877/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v40960/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v41013/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456;v0\
    6392/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve82 v08875/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove141 v12560/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove180 v12698/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove191;v18460/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove201 v22530/EN.Certificate.ReplayGluingRows.Block089.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove222 v22745/EN.Certificate.ReplayGluingRows.Block089.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v26575/EN.Certificate.ReplayGluingRows.Bl\
    ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v25842/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v26723/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v32163/EN.Certifi\
    cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v32274/EN\
    .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v\
    28471/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove336 v38265/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove359 v31405/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove377 v38829/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove391 v37212/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove407 v38883/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v40958/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v41009/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456;v06273/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v08728/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v12536/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172 v12629/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;\
    v18444/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move202 v22720/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove223 v22535/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove239 v26555/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove253 v28452/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove268 v31387/EN.Certificate.ReplayGluingRows.Block089.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v38270/EN.Certificate.ReplayGluingRows.Block08\
    9.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v38811/EN.Certificate.ReplayGluingRows\
    .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v25855/EN.Certificate.ReplayGl\
    uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v32178/EN.Certificate.\
    ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v26751/EN.Cert\
    ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v32299\
    /EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    3 v37222/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove408 v40968/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove424 v38908/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove441 v41029/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove457;v06343/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove53 v08833/EN.Certificate.ReplayGluingRows.Block089.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v12529/EN.Certificate.ReplayGluingRows.Block0\
    89.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172 v12622/EN.Certificate.ReplayGluingRow\
    s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v18455/EN.Certificate.ReplayG\
    luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v22734/EN.Certificate\
    .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v22536/EN.Cer\
    tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v2657\
    9/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove2\
    53 v28458/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove268 v31392/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove281 v38271/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove297 v38825/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove318 v25846/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove337 v32176/EN.Certificate.ReplayGluingRows.Block089.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v26736/EN.Certificate.ReplayGluingRows.Bloc\
    k089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v32297/EN.Certificate.ReplayGluingR\
    ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v37214/EN.Certificate.Repla\
    yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v40969/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v38894/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v41\
    033/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e457;v06350/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove53 v08826/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove112 v12522/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove172 v12615/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove187;v18465/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove202 v22735/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v22545/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v26581/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v28464/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v31393/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v38285/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v3\
    8825/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve319 v25860/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove338 v32180/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove360 v26762/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove379 v32301/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove393 v37221/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v40967/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v38907/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v41028/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457"

/-- Consecutive entries of Row016From000Witnesses, part 1. -/
noncomputable def Row016From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v18462/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v22738/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v22541/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 \
    v26580/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move253 v28465/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove268 v31395/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove281 v38278/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove297 v38811/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove319 v25851/EN.Certificate.ReplayGluingRows.Block089.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v32177/EN.Certificate.ReplayGluingRows.Block08\
    9.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v26744/EN.Certificate.ReplayGluingRows\
    .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v32298/EN.Certificate.ReplayGl\
    uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v37219/EN.Certificate.\
    ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v40970/EN.Cert\
    ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v38901\
    /EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove44\
    1 v41032/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove457;v18719/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove203 v22968/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove224 v22979/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove241 v27024/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove254 v28538/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v31414/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v38293/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v38836/EN.Certificate.Replay\
    GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v28566/EN.Certificat\
    e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v38313/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v314\
    36/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    380 v38855/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove394 v40966/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove411 v45137/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove426 v45156/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove443 v45306/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove458"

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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
    ";;;;;;;;;;;;;;;;;v03149 v03395;v09166 v12119 v12913 v13272;v02611 v02907;v08310 v08861 v09899 \
    v10132;v02593 v02886;v08250 v08735 v09878 v10126;v08281 v08777 v09885 v10133;v02572 v02865;v08\
    305 v08854 v09892 v10125;v02755 v02983;v08269 v09850 v08707 v10107;v02742 v03004;v08236 v0982\
    9 v08665 v10086;v02682 v02962;v08262 v09843 v08700 v10100;v08241 v09836 v08672 v10093;v10346 v\
    13551 v13496 v14631"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v03149/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove31 v03395/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove51;v09166/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove68 v12119/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v12913/EN.Certificate.ReplayGluingRows.Block089.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v13272/EN.Certificate.ReplayGluingRows.Bl\
    ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v02611/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove26 v02907/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45;v08310/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v08861/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v098\
    99/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    137 v10132/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove163;v02593/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove25 v02886/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove45;v08250/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove77 v08735/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove108 v09878/EN.Certificate.ReplayGluingRows.Block089.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10126/EN.Certificate.ReplayGluingRows.Block0\
    89.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v08281/EN.Certificate.ReplayGluingRow\
    s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v08777/EN.Certificate.ReplayGl\
    uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v09885/EN.Certificate.\
    ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10133/EN.Cert\
    ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v02572\
    /EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove2\
    5 v02865/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove45;v08305/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove77 v08854/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove108 v09892/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove137 v10125/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove163;v02755/EN.Certificate.ReplayGluingRows.Block089.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove12 v02983/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38;v08269/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v09850/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v08707/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v10107/EN.Certifi\
    cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v02742/EN\
    .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12 v0\
    3004/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve38;v08236/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove80 v09829/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove109 v08665/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove138 v10086/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove164;v02682/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove11 v02962/EN.Certificate.ReplayGluingRows.Block089.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38;v08262/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v09843/EN.Certificate.ReplayGluingRow\
    s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v08700/EN.Certificate.ReplayG\
    luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v10100/EN.Certificate\
    .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v08241/EN.Cer\
    tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v09836\
    /EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10\
    9 v08672/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove138 v10093/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove164;v10346/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove81 v13551/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove110 v13496/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove140 v14631/EN.Certificate.ReplayGluingRows.Block089.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168"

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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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

end EN.Certificate.ReplayGluingRows.Block089.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block089.Rows016From000

open EN.Certificate.ReplayGluingRows.Block089
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v17864 v21589 v22946 v23318 v22946 v23318 v31368 v31723 v34794 v43772 v3848\
    9 v43914 v38489 v43914 v44897 v44937;v06273 v08728 v12536 v12629;v18444 v22535 v22720 v26555 v\
    25855 v26751 v32178 v32299 v28452 v38270 v31387 v38811 v37222 v38908 v40968 v41029;v06343 v088\
    33 v12529 v12622;v18455 v22536 v22734 v26579 v25846 v26736 v32176 v32297 v28458 v38271 v31392 \
    v38825 v37214 v38894 v40969 v41033;v18462 v22541 v22738 v26580 v25851 v26744 v32177 v32298 v28\
    465 v38278 v31395 v38811 v37219 v38901 v40970 v41032;v06350 v08826 v12522 v12615;v18465 v2254\
    5 v22735 v26581 v25860 v26762 v32180 v32301 v28464 v38285 v31393 v38825 v37221 v38907 v40967 v\
    41028;v06294 v08742 v12540 v12634;v18442 v22723 v22526 v26554 v28456 v31390 v38264 v38812 v258\
    41 v32161 v26721 v32272 v37211 v40959 v38882 v41010;v06378 v08882 v12574 v12718;v18453 v22741 \
    v22523 v26573 v28462 v31402 v38257 v38828 v25839 v32159 v26719 v32270 v37206 v40960 v38876 v41\
    014;v06392 v08875 v12560 v12698;v18460 v22745 v22530 v26575 v28471 v31405 v38265 v38829 v2584\
    2 v32163 v26723 v32274 v37212 v40958 v38883 v41009;v18458 v22750 v22524 v26574 v28474 v31402 v\
    38258 v38813 v25840 v32160 v26720 v32271 v37207 v40960 v38877 v41013;v18721 v22971 v22976 v270\
    25 v28542 v31417 v38294 v38837 v28562 v38312 v31433 v38854 v40968 v45138 v45155 v45307"

/-- Consecutive entries of Row018From000Witnesses, part 0. -/
noncomputable def Row018From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v17864/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0001.maskMove199 v21589/EN.Certificate.ReplayGluingRows.Block089.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0001.maskMove219 v22946/EN.Certificate.ReplayGluingRows.Bloc\
      k089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v23318/EN.Certificate.ReplayG\
      luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v22946/EN.Certi\
      ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v\
      23318/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
      .maskMove279 v31368/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0002.maskMove294 v31723/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0002.maskMove316 v34794/EN.Certificate.ReplayGluingRows.Block089\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v43772/EN.Certificate.ReplayGluin\
      gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v38489/EN.Certifica\
      te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v4391\
      4/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mas\
      kMove390 v38489/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0003.maskMove404 v43914/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0003.maskMove421 v44897/EN.Certificate.ReplayGluingRows.Block089.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v44937/EN.Certificate.ReplayGluingRow\
      s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455;v06273/EN.Certificate.R\
      eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v08728/EN.\
      Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
      141 v12536/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0001.maskMove180 v12629/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0001.maskMove192;v18444/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v22535/EN.Certificate.ReplayGluingRows.Blo\
      ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v22720/EN.Certificate.Replay\
      GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v26555/EN.Cert\
      ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 \
      v25855/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      2.maskMove266 v26751/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0002.maskMove280 v32178/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0002.maskMove295 v32299/EN.Certificate.ReplayGluingRows.Block08\
      9.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v28452/EN.Certificate.ReplayGlui\
      ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v38270/EN.Certific\
      ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v313\
      87/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
      skMove378 v38811/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0003.maskMove391 v37222/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0003.maskMove406 v38908/EN.Certificate.ReplayGluingRows.Block089.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v40968/EN.Certificate.ReplayGluingRo\
      ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v41029/EN.Certificate.\
      ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456;v06343/E\
      N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
      ve82 v08833/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0001.maskMove141 v12529/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0001.maskMove180 v12622/EN.Certificate.ReplayGluingRows.Block089.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0001.maskMove192;v18455/EN.Certificate.ReplayGluingRows.Bl\
      ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v22536/EN.Certificate.Repla\
      yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v22734/EN.Cer\
      tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove23\
      8 v26579/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove252 v25846/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
      askMoves.Part0002.maskMove266 v26736/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
      b657caa4c1b7.MaskMoves.Part0002.maskMove280 v32176/EN.Certificate.ReplayGluingRows.Block\
      089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v32297/EN.Certificate.ReplayGl\
      uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v28458/EN.Certif\
      icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v3\
      8271/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
      maskMove359 v31392/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0002.maskMove377 v38825/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0003.maskMove391 v37214/EN.Certificate.ReplayGluingRows.Block089.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v38894/EN.Certificate.ReplayGluing\
      Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v40969/EN.Certificat\
      e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v41033\
      /EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
      Move456;v18462/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0001.maskMove201 v22541/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0001.maskMove222 v22738/EN.Certificate.ReplayGluingRows.Block089.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v26580/EN.Certificate.ReplayGluingRows\
      .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v25851/EN.Certificate.Re\
      playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v26744/EN.\
      Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
      280 v32177/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0002.maskMove295 v32298/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0002.maskMove317 v28465/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v38278/EN.Certificate.ReplayGluingRows.Blo\
      ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v31395/EN.Certificate.Replay\
      GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v38811/EN.Cert\
      ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 \
      v37219/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      3.maskMove405 v38901/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0003.maskMove422 v40970/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0003.maskMove439 v41032/EN.Certificate.ReplayGluingRows.Block08\
      9.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456;v06350/EN.Certificate.ReplayGlui\
      ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v08826/EN.Certifica\
      te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v1252\
      2/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mas\
      kMove180 v12615/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0001.maskMove192;v18465/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0001.maskMove201 v22545/EN.Certificate.ReplayGluingRows.Block089.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v22735/EN.Certificate.ReplayGluingRow\
      s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v26581/EN.Certificate.R\
      eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v25860/EN\
      .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
      e267 v26762/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0002.maskMove280 v32180/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0002.maskMove295 v32301/EN.Certificate.ReplayGluingRows.Block089.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v28464/EN.Certificate.ReplayGluingRows.Bl\
      ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v38285/EN.Certificate.Repla\
      yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v31393/EN.Cer\
      tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove37\
      7 v38825/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      003.maskMove392 v37221/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
      askMoves.Part0003.maskMove406 v38907/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
      b657caa4c1b7.MaskMoves.Part0003.maskMove423 v40967/EN.Certificate.ReplayGluingRows.Block\
      089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v41028/EN.Certificate.ReplayGl\
      uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456;v06294/EN.Certif\
      icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v08\
      742/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
      askMove112 v12540/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0001.maskMove171 v12634/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0001.maskMove186;v18442/EN.Certificate.ReplayGluingRows.Block089.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v22723/EN.Certificate.ReplayGluingR\
      ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v22526/EN.Certificate\
      .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v26554/\
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
      ove253 v28456/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0002.maskMove268 v31390/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0002.maskMove282 v38264/EN.Certificate.ReplayGluingRows.Block089.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v38812/EN.Certificate.ReplayGluingRows.\
      Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v25841/EN.Certificate.Rep\
      layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v32161/EN.C\
      ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove3\
      60 v26721/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0002.maskMove379 v32272/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0003.maskMove393 v37211/EN.Certificate.ReplayGluingRows.Block089.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0003.maskMove410 v40959/EN.Certificate.ReplayGluingRows.Bloc\
      k089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v38882/EN.Certificate.ReplayG\
      luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v41010/EN.Certi\
      ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457;v\
      06378/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove53 v08882/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove112 v12574/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0001.maskMove172 v12718/EN.Certificate.ReplayGluingRows.Block089.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v18453/EN.Certificate.ReplayGluing\
      Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v22741/EN.Certificat\
      e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v22523\
      /EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
      Move240 v26573/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0001.maskMove253 v28462/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0002.maskMove268 v31402/EN.Certificate.ReplayGluingRows.Block089.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v38257/EN.Certificate.ReplayGluingRows\
      .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v38828/EN.Certificate.Re\
      playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v25839/EN.\
      Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
      337 v32159/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0002.maskMove360 v26719/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0002.maskMove379 v32270/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v37206/EN.Certificate.ReplayGluingRows.Blo\
      ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v40960/EN.Certificate.Replay\
      GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v38876/EN.Cert\
      ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 \
      v41014/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      3.maskMove457;v06392/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0000.maskMove53 v08875/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0000.maskMove112 v12560/EN.Certificate.ReplayGluingRows.Block089\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172 v12698/EN.Certificate.ReplayGluin\
      gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186;v18460/EN.Certifica\
      te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v2274\
      5/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mas\
      kMove223 v22530/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0001.maskMove240 v26575/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0001.maskMove253 v28471/EN.Certificate.ReplayGluingRows.Block089.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v31405/EN.Certificate.ReplayGluingRow\
      s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v38265/EN.Certificate.R\
      eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v38829/EN\
      .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
      e318 v25842/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0002.maskMove338 v32163/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0002.maskMove360 v26723/EN.Certificate.ReplayGluingRows.Block089.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v32274/EN.Certificate.ReplayGluingRows.Bl\
      ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v37212/EN.Certificate.Repla\
      yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v40958/EN.Cer\
      tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove42\
      5 v38883/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      003.maskMove441 v41009/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
      askMoves.Part0003.maskMove457"

/-- Consecutive entries of Row018From000Witnesses, part 1. -/
noncomputable def Row018From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v18458/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
      b657caa4c1b7.MaskMoves.Part0001.maskMove202 v22750/EN.Certificate.ReplayGluingRows.Block\
      089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v22524/EN.Certificate.ReplayGl\
      uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v26574/EN.Certif\
      icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v2\
      8474/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
      maskMove268 v31402/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0002.maskMove282 v38258/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0002.maskMove297 v38813/EN.Certificate.ReplayGluingRows.Block089.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v25840/EN.Certificate.ReplayGluing\
      Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v32160/EN.Certificat\
      e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v26720\
      /EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
      Move379 v32271/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0003.maskMove393 v37207/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0003.maskMove410 v40960/EN.Certificate.ReplayGluingRows.Block089.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v38877/EN.Certificate.ReplayGluingRows\
      .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v41013/EN.Certificate.Re\
      playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457;v18721/EN.\
      Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
      203 v22971/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0001.maskMove224 v22976/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0001.maskMove241 v27025/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v28542/EN.Certificate.ReplayGluingRows.Blo\
      ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v31417/EN.Certificate.Replay\
      GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v38294/EN.Cert\
      ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 \
      v38837/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      2.maskMove320 v28562/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0002.maskMove339 v38312/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0002.maskMove361 v31433/EN.Certificate.ReplayGluingRows.Block08\
      9.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v38854/EN.Certificate.ReplayGlui\
      ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v40968/EN.Certific\
      ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v451\
      38/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
      skMove426 v45155/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0003.maskMove444 v45307/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0003.maskMove458"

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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
    ";;;;;;;;;;;;;;;;;;;v01432 v02262;v07081 v08655 v09790 v09964;v01390 v02183;v07028 v08569 v0977\
    2 v09971;v07088 v08595 v09779 v09978;v01353 v02130;v07061 v08642 v09782 v09957;v02534 v02744;v\
    05474 v09570 v06377 v09702;v02549 v02759;v05438 v09550 v06293 v09681;v02547 v02683;v05487 v095\
    63 v06391 v09695;v05462 v09556 v06328 v09688;v07604 v12757 v10382 v13612"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v01432/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove23 v02262/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove43;v07081/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove70 v08655/EN.Certificate.ReplayGluingRows.Block089.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v09790/EN.Certificate.ReplayGluingRows.Block08\
    9.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133 v09964/EN.Certificate.ReplayGluingRows\
    .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v01390/EN.Certificate.ReplayGl\
    uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23 v02183/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43;v07028/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v08569/EN\
    .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v\
    09772/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove131 v09971/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove159;v07088/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove70 v08595/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove101 v09779/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove133 v09978/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v01353/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove24 v02130/EN.Certificate.ReplayGluingRows.Bl\
    ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44;v07061/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v08642/EN.Certificate.Repla\
    yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v09782/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132 v09957/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v02\
    534/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e2 v02744/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove35;v05474/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove72 v09570/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove104 v06377/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove135 v09702/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove160;v02549/EN.Certificate.ReplayGluingRows.Block089.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove2 v02759/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v05438/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v09550/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v06293/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v09681/EN.Certifi\
    cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v02547/EN\
    .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8 v02\
    683/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e36;v05487/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove73 v09563/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove104 v06391/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove135 v09695/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove160;v05462/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove72 v09556/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v06328/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v09688/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v07604/EN.Certificate.Replay\
    GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74 v12757/EN.Certificate\
    .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove105 v10382/EN.Cer\
    tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove136 v1361\
    2/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    61"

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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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

end EN.Certificate.ReplayGluingRows.Block089.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block089.Rows016From000

open EN.Certificate.ReplayGluingRows.Block089
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v17666 v17785 v19046 v19543 v19046 v19543 v21099 v21123 v23494 v32046 v321\
    44 v32184 v32144 v32184 v33324 v33362;v07028 v08569 v09776 v10020;v17656 v17771 v19021 v19510 \
    v19024 v19513 v21093 v21124 v23484 v32048 v32131 v32187 v32132 v32198 v33327 v33365;v17660 v17\
    776 v19028 v19518 v19037 v19528 v21098 v21126 v23495 v32047 v32145 v32185 v32150 v32197 v3332\
    6 v33364;v07061 v08642 v09756 v09887;v17664 v17783 v19045 v19542 v19042 v19539 v21094 v21111 v\
    23490 v32041 v32143 v32183 v32139 v32177 v33318 v33356;v05474 v06377 v09570 v09702;v17990 v221\
    67 v21821 v24234 v27462 v28473 v32154 v32638 v22167 v28273 v24234 v28304 v28473 v37216 v32638 \
    v37241;v05431 v06279 v09562 v09728;v17978 v22148 v21805 v24217 v27447 v28439 v32141 v32603 v22\
    149 v28274 v24220 v28305 v28440 v37218 v32605 v37243;v05430 v06237 v09529 v09662;v17983 v2215\
    5 v21811 v24218 v27457 v28447 v32134 v32594 v22172 v28261 v24230 v28292 v28476 v37210 v32640 v\
    37235;v17988 v22170 v21817 v24233 v27452 v28465 v32147 v32624 v22162 v28275 v24224 v28306 v284\
    55 v37219 v32613 v37244;v18978 v22904 v26086 v27002 v27758 v29113 v33312 v33392 v23656 v38254 \
    v32622 v38349 v33316 v40969 v41134 v41225"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v17666/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove204 v17785/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove225 v19046/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove242 v19543/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v19046/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v19543/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v21099/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v21123/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v23494/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v3\
    2046/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve362 v32144/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove382 v32184/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove395 v32144/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove413 v32184/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove427 v33324/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v33362/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove460;v07028/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v08569/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove142 v09776/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182 v10020/EN.Certifi\
    cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193;v17656/EN\
    .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v\
    17771/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove225 v19021/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove242 v19510/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove255 v19024/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove270 v19513/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove284 v21093/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v21124/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v23484/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v32048/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v32131/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v32187/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v32132/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove41\
    2 v32198/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove427 v33327/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove445 v33365/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove459;v17660/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove205 v17776/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove226 v19028/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v19518/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v19037/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v19528/EN.Certificate.Replay\
    GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v21098/EN.Certificat\
    e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v21126/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v234\
    95/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    341 v32047/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove363 v32145/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove382 v32185/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove395 v32150/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove413 v32197/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove427 v33326/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v33364/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove459;v07061/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08642/EN.Certificate.Repla\
    yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove143 v09756/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182 v09887/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193;v17\
    664/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e206 v17783/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove227 v19045/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove242 v19542/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove255 v19042/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove270 v19539/EN.Certificate.ReplayGluingRows.Block089.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove284 v21094/EN.Certificate.ReplayGluingRows.Block089.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v21111/EN.Certificate.ReplayGluingRows.Bl\
    ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v23490/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v32041/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v32143/EN.Certifi\
    cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v32183/EN\
    .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v\
    32139/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove413 v32177/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove427 v33318/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove446 v33356/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove460;v05474/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove54 v06377/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v09570/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175 v09702/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v17990/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v22167/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v21821/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v24234/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 \
    v27462/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move272 v28473/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove285 v32154/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove305 v32638/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove324 v22167/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove343 v28273/EN.Certificate.ReplayGluingRows.Block089.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v24234/EN.Certificate.ReplayGluingRows.Block08\
    9.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v28304/EN.Certificate.ReplayGluingRows\
    .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v28473/EN.Certificate.ReplayGl\
    uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v37216/EN.Certificate.\
    ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v32638/EN.Cert\
    ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v37241\
    /EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove46\
    3;v05431/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove54 v06279/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove113 v09562/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove174 v09728/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove188;v17978/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove207 v22148/EN.Certificate.ReplayGluingRows.Block089.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v21805/EN.Certificate.ReplayGluingRows.Block0\
    89.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v24217/EN.Certificate.ReplayGluingRow\
    s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v27447/EN.Certificate.ReplayG\
    luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v28439/EN.Certificate\
    .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v32141/EN.Cer\
    tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v3260\
    3/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove3\
    24 v22149/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove343 v28274/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove366 v24220/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove383 v28305/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0003.maskMove397 v28440/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0003.maskMove414 v37218/EN.Certificate.ReplayGluingRows.Block089.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v32605/EN.Certificate.ReplayGluingRows.Bloc\
    k089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v37243/EN.Certificate.ReplayGluingR\
    ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461;v05430/EN.Certificate.Repla\
    yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v06237/EN.Certificat\
    e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v09529/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174 v096\
    62/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    188;v17983/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove207 v22155/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove228 v21811/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove243 v24218/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove257 v27457/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove271 v28447/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v32134/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v32594/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v22172/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v28261/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v24230/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v2\
    8292/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve396 v28476/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove414 v37210/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove429 v32640/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove447 v37235/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove462;v17988/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v22170/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v21817/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v24233/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v27452/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v28465/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v32147/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 \
    v32624/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move324 v22162/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove343 v28275/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove366 v24224/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove384 v28306/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove397 v28455/EN.Certificate.ReplayGluingRows.Block089.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v37219/EN.Certificate.ReplayGluingRows.Block08\
    9.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v32613/EN.Certificate.ReplayGluingRows\
    .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v37244/EN.Certificate.ReplayGl\
    uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463;v18978/EN.Certificate.\
    ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v22904/EN.Cert\
    ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v26086\
    /EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove24\
    6 v27002/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove260 v27758/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove274 v29113/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove288 v33312/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove310 v33392/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove327 v23656/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v38254/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v32622/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v38349/EN.Certificate.Replay\
    GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v33316/EN.Certificat\
    e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v40969/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v411\
    34/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    450 v41225/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove467"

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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
    ";;;;;;;;;;;;;;;;;;;;;v01374 v02151;v07014 v08543 v09760 v10034;v07034 v08549 v09787 v1004\
      1;v01311 v02067;v07021 v08562 v09766 v09999;v02549 v02759;v05431 v09562 v06279 v09728;v0\
      2525 v02778;v05412 v09536 v06258 v09709;v02536 v02704;v05445 v09569 v06286 v09722;v0542\
      4 v09543 v06265 v09716;v07584 v12771 v10335 v13593"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v01374/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove23 v02151/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove43;v07014/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove70 v08543/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v09760/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v10034/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v07034/EN.Certificate.Replay\
    GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v08549/EN.Certificate\
    .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v09787/EN.Cer\
    tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v1004\
    1/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    59;v01311/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove24 v02067/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove44;v07021/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove71 v08562/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove102 v09766/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove132 v09999/EN.Certificate.ReplayGluingRows.Block089.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v02549/EN.Certificate.ReplayGluingRows.Block08\
    9.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove3 v02759/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36;v05431/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v09562/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v06279/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v09728/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v0\
    2525/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve4 v02778/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove35;v05412/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove72 v09536/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove103 v06258/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove135 v09709/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove160;v02536/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6 v02704/EN.Certificate.ReplayGluingRows.Block08\
    9.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36;v05445/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v09569/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v06286/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v09722/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v05424/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v\
    09543/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove103 v06265/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove135 v09716/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove160;v07584/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove76 v12771/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove106 v10335/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove136 v13593/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161"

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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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

end EN.Certificate.ReplayGluingRows.Block089.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block089.Rows016From000

open EN.Certificate.ReplayGluingRows.Block089
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v17653 v17767 v19017 v19505 v19017 v19505 v21090 v21127 v23482 v32054 v3\
    2128 v32207 v32128 v32207 v33333 v33371;v17654 v17768 v19018 v19506 v19019 v19507 v21091 v2112\
    8 v23485 v32052 v32133 v32202 v32136 v32205 v33331 v33369;v07021 v08562 v09749 v09894;v17655 v\
    17770 v19023 v19512 v19020 v19509 v21092 v21112 v23483 v32043 v32130 v32193 v32129 v32180 v333\
    21 v33359;v05438 v06293 v09550 v09681;v17978 v22149 v21805 v24220 v27447 v28440 v32141 v32605 \
    v22148 v28274 v24217 v28305 v28439 v37218 v32603 v37243;v05412 v06258 v09536 v09709;v17975 v22\
    145 v21801 v24212 v27444 v28433 v32137 v32597 v22145 v28277 v24212 v28308 v28433 v37223 v3259\
    7 v37248;v05418 v06216 v09515 v09641;v17976 v22146 v21802 v24213 v27446 v28434 v32129 v32588 v\
    22150 v28262 v24215 v28293 v28441 v37213 v32604 v37238;v17977 v22152 v21803 v24219 v27445 v284\
    37 v32138 v32600 v22147 v28278 v24214 v28309 v28435 v37221 v32598 v37246;v18965 v22888 v26065 \
    v26990 v27760 v29085 v33309 v33389 v23651 v38243 v32592 v38331 v33309 v40965 v41131 v41226"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v17653/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove204 v17767/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove225 v19017/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v19505/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v19017/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v19505/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v21090/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v21127/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v23482/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 \
    v32054/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move362 v32128/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove381 v32207/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove395 v32128/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove412 v32207/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove427 v33333/EN.Certificate.ReplayGluingRows.Block089.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v33371/EN.Certificate.ReplayGluingRows.Block08\
    9.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove460;v17654/EN.Certificate.ReplayGluingRows\
    .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v17768/EN.Certificate.ReplayGl\
    uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v19018/EN.Certificate.\
    ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v19506/EN.Cert\
    ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v19019\
    /EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    0 v19507/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove284 v21091/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove300 v21128/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove323 v23485/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove341 v32052/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove363 v32133/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v32202/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v32136/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v32205/EN.Certificate.Replay\
    GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v33331/EN.Certificat\
    e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v33369/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove460;v070\
    21/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    84 v08562/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove143 v09749/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove182 v09894/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove193;v17655/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove206 v17770/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove227 v19023/EN.Certificate.ReplayGluingRows.Block089.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v19512/EN.Certificate.ReplayGluingRows.Bloc\
    k089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v19020/EN.Certificate.ReplayGluingR\
    ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v19509/EN.Certificate.Repla\
    yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v21092/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v21112/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v23\
    483/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e342 v32043/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove364 v32130/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove381 v32193/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove395 v32129/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove412 v32180/EN.Certificate.ReplayGluingRows.Block089.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove427 v33321/EN.Certificate.ReplayGluingRows.Block089.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v33359/EN.Certificate.ReplayGluingRows.Bl\
    ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove460;v05438/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v06293/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v09550/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174 v09681/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v1\
    7978/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve208 v22149/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove228 v21805/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove244 v24220/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove256 v27447/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove272 v28440/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v32141/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v32605/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v22148/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v28274/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v24217/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v28305/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 \
    v28439/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move414 v37218/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove431 v32603/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove447 v37243/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove464;v05412/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove54 v06258/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v09536/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174 v09709/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v17975/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v22145/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v21801/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v24212/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove25\
    6 v27444/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove272 v28433/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove285 v32137/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove305 v32597/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove324 v22145/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove343 v28277/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v24212/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v28308/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v28433/EN.Certificate.Replay\
    GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v37223/EN.Certificat\
    e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v32597/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v372\
    48/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    461;v05418/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove55 v06216/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove113 v09515/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove174 v09641/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove188;v17976/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove207 v22146/EN.Certificate.ReplayGluingRows.Block089.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v21802/EN.Certificate.ReplayGluingRows.Bloc\
    k089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v24213/EN.Certificate.ReplayGluingR\
    ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v27446/EN.Certificate.Repla\
    yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v28434/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v32129/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v32\
    588/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e324 v22150/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove343 v28262/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove365 v24215/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove383 v28293/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove396 v28441/EN.Certificate.ReplayGluingRows.Block089.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove414 v37213/EN.Certificate.ReplayGluingRows.Block089.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v32604/EN.Certificate.ReplayGluingRows.Bl\
    ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v37238/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462;v17977/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v22152/EN.Certifi\
    cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v21803/EN\
    .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v\
    24219/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove256 v27445/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove272 v28437/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove285 v32138/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove305 v32600/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove324 v22147/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v28278/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v24214/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v28309/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v28435/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v37221/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v32598/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove44\
    7 v37246/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove464;v18965/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove213 v22888/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove233 v26065/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove246 v26990/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove260 v27760/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v29085/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v33309/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v33389/EN.Certificate.Replay\
    GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v23651/EN.Certificat\
    e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v38243/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v325\
    92/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    386 v38331/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove399 v33309/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove417 v40965/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove433 v41131/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove450 v41226/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove467"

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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
    ";;;;;;;;;;;;;;;;;;;;;;;v17658 v17773 v19026 v19515 v19026 v19515 v21096 v21130 v23498 v32051 v\
    32152 v32201 v32152 v32201 v33330 v33368;v07068 v08588 v09755 v09901;v17659 v17775 v19036 v195\
    27 v19027 v19517 v21094 v21114 v23491 v32042 v32147 v32192 v32140 v32178 v33320 v33358;v05462 \
    v06328 v09556 v09688;v17988 v22162 v21817 v24224 v27452 v28455 v32147 v32613 v22170 v28275 v24\
    233 v28306 v28465 v37219 v32624 v37244;v05424 v06265 v09543 v09716;v17977 v22147 v21803 v2421\
    4 v27445 v28435 v32138 v32598 v22152 v28278 v24219 v28309 v28437 v37221 v32600 v37246;v05423 v\
    06223 v09522 v09648;v17980 v22154 v21807 v24214 v27450 v28443 v32130 v32589 v22177 v28263 v242\
    29 v28294 v28467 v37214 v32625 v37239;v17986 v22165 v21814 v24224 v27453 v28452 v32143 v32608 \
    v22165 v28280 v24224 v28311 v28452 v37222 v32608 v37247;v18974 v22899 v26080 v26996 v27761 v29\
    102 v33310 v33390 v23660 v38248 v32631 v38337 v33319 v40966 v41132 v41227"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v17658/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove204 v17773/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove225 v19026/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v19515/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v19026/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v19515/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v21096/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v21130/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v23498/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    0 v32051/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove362 v32152/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove382 v32201/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove395 v32152/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove413 v32201/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove427 v33330/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v33368/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove460;v07068/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08588/EN.Certificate.ReplayG\
    luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove143 v09755/EN.Certificate\
    .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183 v09901/EN.Cer\
    tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193;v1765\
    9/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove2\
    06 v17775/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove227 v19036/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove242 v19527/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove255 v19027/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove270 v19517/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove284 v21094/EN.Certificate.ReplayGluingRows.Block089.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v21114/EN.Certificate.ReplayGluingRows.Bloc\
    k089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v23491/EN.Certificate.ReplayGluingR\
    ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v32042/EN.Certificate.Repla\
    yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v32147/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v32192/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v32\
    140/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e413 v32178/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove427 v33320/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove446 v33358/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove460;v05462/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove54 v06328/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove113 v09556/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175 v09688/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v17988/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v22162/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v21817/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v24224/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v2\
    7452/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve271 v28455/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove285 v32147/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove304 v32613/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove324 v22170/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove343 v28275/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v24233/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v28306/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v28465/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v37219/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v32624/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v37244/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464;\
    v05424/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move54 v06265/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove113 v09543/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove174 v09716/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove188;v17977/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove207 v22147/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v21803/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v24214/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v27445/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v28435/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v32138/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v32598/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    4 v22152/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove343 v28278/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove365 v24219/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove383 v28309/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove396 v28437/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove414 v37221/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v32600/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v37246/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461;v05423/EN.Certificate.Replay\
    GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v06223/EN.Certificate\
    .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v09522/EN.Cer\
    tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174 v0964\
    8/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    88;v17980/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove207 v22154/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove228 v21807/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove243 v24214/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove257 v27450/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove271 v28443/EN.Certificate.ReplayGluingRows.Block089.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v32130/EN.Certificate.ReplayGluingRows.Bloc\
    k089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v32589/EN.Certificate.ReplayGluingR\
    ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v22177/EN.Certificate.Repla\
    yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v28263/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v24229/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v28\
    294/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e396 v28467/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove414 v37214/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove429 v32625/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove447 v37239/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove462;v17986/EN.Certificate.ReplayGluingRows.Block089.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove208 v22165/EN.Certificate.ReplayGluingRows.Block089.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v21814/EN.Certificate.ReplayGluingRows.Bl\
    ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v24224/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v27453/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v28452/EN.Certifi\
    cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v32143/EN\
    .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v\
    32608/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove324 v22165/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove343 v28280/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove366 v24224/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove383 v28311/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove397 v28452/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v37222/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v32608/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v37247/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463;v18974/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v22899/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v26080/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove24\
    6 v26996/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove261 v27761/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove274 v29102/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove288 v33310/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove310 v33390/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove327 v23660/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v38248/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v32631/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v38337/EN.Certificate.Replay\
    GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v33319/EN.Certificat\
    e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v40966/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v411\
    32/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    450 v41227/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove467"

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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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

end EN.Certificate.ReplayGluingRows.Block089.Rows016From000
end
