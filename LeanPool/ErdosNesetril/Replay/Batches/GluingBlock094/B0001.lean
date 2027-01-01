/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block089.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0000



public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P059

public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P073

public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block094.Rows008From000

open EN.Certificate.ReplayGluingRows.Block094
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v17240 v17263 v17395 v17429 v17395 v17429 v17626 v17643 v25433 v25462 v25494 v2555\
    2 v25494 v25552 v25590 v25609;v17243 v17266 v17397 v17431 v17407 v17441 v17628 v17645 v25432 v\
    25461 v25493 v25551 v25502 v25560 v25591 v25610;v22331 v22409 v22370 v22457 v25436 v25465 v254\
    97 v25555 v23780 v23848 v23814 v23890 v32858 v32974 v32916 v33043;v22334 v22412 v22373 v22460 \
    v25437 v25466 v25498 v25556 v23783 v23851 v23817 v23893 v32862 v32978 v32920 v33047;v22333 v22\
    411 v22372 v22459 v25434 v25463 v25495 v25553 v23782 v23850 v23816 v23892 v32860 v32976 v3291\
    8 v33045;v22332 v22410 v22371 v22458 v25433 v25462 v25494 v25552 v23781 v23849 v23815 v23891 v\
    32859 v32975 v32917 v33044;v22330 v22408 v22369 v22456 v25432 v25461 v25493 v25551 v23779 v238\
    47 v23813 v23889 v32856 v32972 v32914 v33041;v19112 v19167 v19272 v19314 v20481 v20529 v20701 \
    v20738 v27942 v27991 v27984 v28051 v30004 v30047 v30096 v30187;v19113 v19168 v19273 v19315 v20\
    493 v20541 v20702 v20739 v27943 v27994 v27985 v28052 v30007 v30050 v30099 v30190;v19114 v1916\
    9 v19274 v19316 v20494 v20542 v20703 v20740 v27939 v27992 v27981 v28048 v30005 v30048 v30097 v\
    30188;v19110 v19165 v19270 v19312 v20467 v20515 v20699 v20736 v27941 v27990 v27983 v28050 v300\
    02 v30045 v30094 v30185;v19111 v19166 v19271 v19313 v20474 v20522 v20700 v20737 v27938 v27989 \
    v27980 v28047 v29994 v30037 v30093 v30184;v19104 v19264 v19159 v19306 v27940 v27993 v27982 v28\
    049 v20480 v20694 v20528 v20731 v29995 v30086 v30038 v30177;v19105 v19265 v19160 v19307 v2794\
    3 v27994 v27985 v28052 v20489 v20695 v20537 v20732 v29998 v30089 v30041 v30180;v19102 v19263 v\
    19157 v19305 v27939 v27992 v27981 v28048 v20466 v20693 v20514 v20730 v29993 v30084 v30036 v301\
    75;v19106 v19265 v19161 v19307 v27941 v27990 v27983 v28050 v20490 v20695 v20538 v20732 v29996 \
    v30087 v30039 v30178;v19103 v19263 v19158 v19305 v27938 v27989 v27980 v28047 v20473 v20693 v20\
    521 v20730 v29992 v30083 v30035 v30174;v26290 v26342 v26335 v26402 v30003 v30046 v30095 v3018\
    6 v29997 v30088 v30040 v30179 v36258 v36305 v36299 v36361;v26288 v26344 v26333 v26400 v30006 v\
    30049 v30098 v30189 v29994 v30085 v30037 v30176 v36256 v36307 v36297 v36359;v26291 v26345 v263\
    36 v26403 v30007 v30050 v30099 v30190 v29998 v30089 v30041 v30180 v36259 v36308 v36300 v36362;\
    v26287 v26343 v26332 v26399 v30005 v30048 v30097 v30188 v29993 v30084 v30036 v30175 v36255 v36\
    306 v36296 v36358;v26289 v26341 v26334 v26401 v30002 v30045 v30094 v30185 v29996 v30087 v3003\
    9 v30178 v36257 v36304 v36298 v36360"

/-- Consecutive entries of Row012From000Witnesses, part 0. -/
noncomputable def Row012From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;v17240/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.P\
    art0001.maskMove195 v17263/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove234 v17395/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove266 v17429/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove299 v17395/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v17429/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v17626/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v17643/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v25433/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove511 v25462/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v2\
    5494/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve581 v25552/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove607 v25494/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove635 v25552/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove669 v25590/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove693 v25609/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove737;v17243/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195 v17266/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v17397/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v17431/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v17407/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v17441/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 \
    v17628/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move401 v17645/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove464 v25432/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove511 v25461/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove548 v25493/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove581 v25551/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove607 v25502/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove635 v25560/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove669 v25591/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove694 v25610/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove738;v22331/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v22409\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove23\
    6 v22370/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove270 v22457/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove303 v25436/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove333 v25465/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove376 v25497/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove404 v25555/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v23780/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v23848/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v23814/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v23890/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove609 v32858/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove637 v329\
    74/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    671 v32916/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove696 v33043/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove740;v22334/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove197 v22412/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove236 v22373/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove270 v22460/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v25437/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v25466/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v25498/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v25556/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v23783/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v2\
    3851/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve550 v23817/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove583 v23893/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove609 v32862/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove637 v32978/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove671 v32920/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove696 v33047/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove740;v22333/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v22411/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v22372/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v22459/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v25434/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 \
    v25463/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move376 v25495/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove404 v25553/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove467 v23782/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove513 v23850/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove550 v23816/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v23892/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove609 v32860/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove637 v32976/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove671 v32918/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove696 v33045/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove740;v22332\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove19\
    7 v22410/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove236 v22371/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove270 v22458/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove303 v25433/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove333 v25462/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove376 v25494/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v25552/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v23781/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v23849/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v23815/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v23891/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove609 v328\
    59/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    637 v32975/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove671 v32917/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove696 v33044/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove740;v22330/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove197 v22408/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove236 v22369/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v22456/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v25432/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v25461/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v25493/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v25551/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v2\
    3779/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve513 v23847/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove550 v23813/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove583 v23889/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove609 v32856/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove637 v32972/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove671 v32914/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove696 v33041/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove740;v19112/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v19167/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v19272/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v19314/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 \
    v20481/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move336 v20529/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove379 v20701/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove412 v20738/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove475 v27942/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove520 v27991/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v27984/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v28051/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove614 v30004/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove641 v30047/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove675 v30096/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove703 v30187\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove74\
    7;v19113/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove202 v19168/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove241 v19273/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove273 v19315/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove306 v20493/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove336 v20541/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v20702/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v20739/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v27943/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v27994/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v27985/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v280\
    52/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    614 v30007/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove641 v30050/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove675 v30099/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove703 v30190/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove747;v19114/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove202 v19169/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v19274/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v19316/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v20494/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v20542/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v20703/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v2\
    0740/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve475 v27939/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove520 v27992/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove557 v27981/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove588 v28048/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove614 v30005/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove641 v30048/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove675 v30097/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove703 v30188/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove747"

/-- Consecutive entries of Row012From000Witnesses, part 1. -/
noncomputable def Row012From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v19110/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v19165/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v19270/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 \
    v19312/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move306 v20467/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove336 v20515/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove379 v20699/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove412 v20736/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove475 v27941/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v27990/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v27983/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v28050/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove614 v30002/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove641 v30045/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove675 v30094\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove70\
    3 v30185/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove747;v19111/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove202 v19166/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove241 v19271/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove273 v19313/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove306 v20474/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v20522/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v20700/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v20737/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v27938/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v27989/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v279\
    80/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    588 v28047/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove614 v29994/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove640 v30037/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove674 v30093/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove703 v30184/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove747;v19104/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v19264/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v19159/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v19306/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v27940/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v27993/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v2\
    7982/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve418 v28049/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove482 v20480/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove524 v20694/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove559 v20528/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove590 v20731/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove617 v29995/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove644 v30086/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove677 v30038/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove705 v30177/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove749;v19105/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v19265/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 \
    v19160/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move277 v19307/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove310 v27943/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove340 v27994/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove382 v27985/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove418 v28052/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove482 v20489/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v20695/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove559 v20537/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v20732/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove617 v29998/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove644 v30089\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove67\
    7 v30041/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove705 v30180/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove749;v19102/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove204 v19263/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove243 v19157/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove277 v19305/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v27939/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v27992/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v27981/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v28048/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove482 v20466/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v206\
    93/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    559 v20514/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove590 v20730/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove617 v29993/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove644 v30084/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove677 v30036/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove705 v30175/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove749;v19106/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v19265/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v19161/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v19307/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v27941/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v2\
    7990/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve382 v27983/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove418 v28050/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove482 v20490/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove524 v20695/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove560 v20538/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v20732/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove618 v29996/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove644 v30087/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove677 v30039/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove705 v30178/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove749;v19103/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 \
    v19263/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move244 v19158/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove277 v19305/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove311 v27938/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove340 v27989/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove382 v27980/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v28047/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove482 v20473/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v20693/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove560 v20521/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v20730/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove618 v29992\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove64\
    4 v30083/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove677 v30035/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove705 v30174/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove749;v26290/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove207 v26342/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove247 v26335/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v26402/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v30003/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v30046/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v30095/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v30186/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v299\
    97/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    528 v30088/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove565 v30040/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove594 v30179/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove623 v36258/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove649 v36305/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove679 v36299/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove708 v36361/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove752;v26288/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v26344/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v26333/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v26400/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v3\
    0006/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve344 v30049/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove385 v30098/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove420 v30189/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove484 v29994/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove528 v30085/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v30037/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove594 v30176/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623 v36256/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove649 v36307/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove679 v36297/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove708 v36359/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove752;\
    v26291/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move207 v26345/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove247 v26336/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove279 v26403/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove315 v30007/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove344 v30050/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v30099/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v30190/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v29998/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove528 v30089/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v30041/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove594 v30180\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove62\
    3 v36259/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove649 v36308/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove679 v36300/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove708 v36362/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove752"

/-- Consecutive entries of Row012From000Witnesses, part 2. -/
noncomputable def Row012From000WitnessesChunk2 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v26287/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove207 v26343/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v26332/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v26399/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v30005/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v30048/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v30097/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v301\
    88/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    484 v29993/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove528 v30084/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove565 v30036/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove594 v30175/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove623 v36255/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove649 v36306/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove679 v36296/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove708 v36358/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove752;v26289/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v26341/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v26334/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v2\
    6401/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve315 v30002/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove344 v30045/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove385 v30094/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove420 v30185/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove484 v29996/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove528 v30087/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v30039/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove594 v30178/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623 v36257/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove649 v36304/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove679 v36298/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove708 \
    v36360/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move752"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
    ";;;;;;;;;;;;;v17251 v17274 v17408 v17442 v17408 v17442 v17633 v17650 v25440 v25469 v2550\
      1 v25559 v25501 v25559 v25592 v25611;v22343 v22421 v22382 v22469 v25446 v25475 v25510 v2\
      5568 v23788 v23856 v23822 v23898 v32867 v32983 v32925 v33052;v22345 v22423 v22384 v2247\
      1 v25447 v25476 v25511 v25569 v23790 v23858 v23824 v23900 v32870 v32986 v32928 v33055;v2\
      2344 v22422 v22383 v22470 v25435 v25464 v25508 v25566 v23789 v23857 v23823 v23899 v3286\
      8 v32984 v32926 v33053;v22344 v22422 v22383 v22470 v25435 v25464 v25508 v25566 v23789 v2\
      3857 v23823 v23899 v32868 v32984 v32926 v33053;v22342 v22420 v22381 v22468 v25441 v2547\
      0 v25507 v25565 v23786 v23854 v23820 v23896 v32865 v32981 v32923 v33050;v19125 v19180 v1\
      9282 v19324 v20483 v20531 v20708 v20745 v27948 v27999 v28008 v28057 v30011 v30054 v3010\
      5 v30196;v19126 v19181 v19283 v19325 v20497 v20545 v20709 v20746 v27951 v28002 v28009 v2\
      8060 v30014 v30057 v30108 v30199;v19127 v19182 v19283 v19325 v20498 v20546 v20709 v2074\
      6 v27949 v28000 v28005 v28058 v30012 v30055 v30106 v30197;v19123 v19178 v19281 v19323 v2\
      0468 v20516 v20706 v20743 v27947 v27998 v28007 v28056 v30010 v30053 v30103 v30194;v1912\
      4 v19179 v19281 v19323 v20475 v20523 v20706 v20743 v27946 v27997 v28004 v28055 v29993 v3\
      0036 v30102 v30193;v19125 v19282 v19180 v19324 v27948 v28008 v27999 v28057 v20483 v2070\
      8 v20531 v20745 v30011 v30105 v30054 v30196;v19126 v19283 v19181 v19325 v27951 v28009 v2\
      8002 v28060 v20497 v20709 v20545 v20746 v30014 v30108 v30057 v30199;v19123 v19281 v1917\
      8 v19323 v27947 v28007 v27998 v28056 v20468 v20706 v20516 v20743 v30010 v30103 v30053 v3\
      0194;v19127 v19283 v19182 v19325 v27949 v28005 v28000 v28058 v20498 v20709 v20546 v2074\
      6 v30012 v30106 v30055 v30197;v19124 v19281 v19179 v19323 v27946 v28004 v27997 v28055 v2\
      0475 v20706 v20523 v20743 v29993 v30102 v30036 v30193;v26301 v26357 v26359 v26413 v3000\
      4 v30047 v30112 v30203 v30018 v30115 v30061 v30206 v36265 v36314 v36317 v36368;v26301 v2\
      6359 v26357 v26413 v30018 v30061 v30115 v30206 v30004 v30112 v30047 v30203 v36265 v3631\
      7 v36314 v36368;v26302 v26360 v26360 v26414 v30019 v30062 v30116 v30207 v30019 v30116 v3\
      0062 v30207 v36266 v36318 v36318 v36369;v26300 v26358 v26356 v26412 v30017 v30060 v3011\
      4 v30205 v30011 v30111 v30054 v30202 v36263 v36315 v36312 v36366;v26300 v26356 v26358 v2\
      6412 v30011 v30054 v30111 v30202 v30017 v30114 v30060 v30205 v36263 v36312 v36315 v36366"

/-- Consecutive entries of Row013From000Witnesses, part 0. -/
noncomputable def Row013From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;v17251/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMo\
    ves.\
    Part0001.maskMove194 v17274/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove233 v17408/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove267 v17442/EN.Certificate.ReplayGluingRows.Block094.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove300 v17408/EN.Certificate.ReplayGluingRows.Block094.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v17442/EN.Certificate.ReplayGluingRows.Bl\
    ock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v17633/EN.Certificate.ReplayGluin\
    gRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v17650/EN.Certificate.Rep\
    layGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465 v25440/EN.Certifi\
    cate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v25469/EN\
    .Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v\
    25501/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskM\
    ove580 v25559/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    04.maskMove606 v25501/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0004.maskMove634 v25559/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0005.maskMove668 v25592/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0005.maskMove692 v25611/EN.Certificate.ReplayGluingRows.Block094.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0005.maskMove736;v22343/EN.Certificate.ReplayGluingRows.Block094\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v22421/EN.Certificate.ReplayGluingRows.\
    Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v22382/EN.Certificate.ReplayGlu\
    ingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v22469/EN.Certificate.R\
    eplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v25446/EN.Certi\
    ficate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v25475/\
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove37\
    5 v25510/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove403 v25568/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove466 v23788/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove514 v23856/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove551 v23822/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove584 v23898/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove610 v32867/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove636 v32983/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove670 v32925/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove695 v33052/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove739;v22345/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v224\
    23/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    235 v22384/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove269 v22471/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove302 v25447/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove332 v25476/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove375 v25511/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove403 v25569/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v23790/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 v23858/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove551 v23824/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584 v23900/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove610 v32870/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove636 v3\
    2986/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve670 v32928/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove695 v33055/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove739;v22344/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove196 v22422/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove235 v22383/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v22470/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v25435/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v25464/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v25508/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v25566/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v23789/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 \
    v23857/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move551 v23823/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove584 v23899/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove610 v32868/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove636 v32984/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove670 v32926/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove695 v33053/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove739;v22344/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v22422/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v22383/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v22470/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v25435\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove33\
    1 v25464/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove374 v25508/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove404 v25566/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove467 v23789/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove515 v23857/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove552 v23823/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove585 v23899/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove611 v32868/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove637 v32984/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove671 v32926/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove696 v33053/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove740;v223\
    42/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    196 v22420/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove235 v22381/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove269 v22468/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove302 v25441/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove330 v25470/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove373 v25507/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v25565/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v23786/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 v23854/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove551 v23820/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584 v23896/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove610 v3\
    2865/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve636 v32981/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove670 v32923/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove695 v33050/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove739;v19125/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove202 v19180/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v19282/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v19324/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v20483/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v20531/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v20708/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v20745/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove477 \
    v27948/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move521 v27999/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove557 v28008/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove588 v28057/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove615 v30011/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove641 v30054/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove675 v30105/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove703 v30196/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove747;v19126/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v19181/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v19283/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v19325\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    6 v20497/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove337 v20545/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove380 v20709/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove414 v20746/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove477 v27951/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove521 v28002/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v28009/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v28060/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove615 v30014/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove641 v30057/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove675 v30108/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove703 v301\
    99/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    747;v19127/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove202 v19182/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove241 v19283/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove274 v19325/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove307 v20498/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove337 v20546/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v20709/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v20746/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v27949/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v28000/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v28005/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v2\
    8058/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve615 v30012/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove641 v30055/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove675 v30106/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove703 v30197/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove747;v19123/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v19178/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v19281/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v19323/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v20468/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v20516/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v20706/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 \
    v20743/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move477 v27947/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove521 v27998/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove557 v28007/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove588 v28056/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove615 v30010/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove641 v30053/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove675 v30103/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove703 v30194/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove747"

/-- Consecutive entries of Row013From000Witnesses, part 1. -/
noncomputable def Row013From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v19124/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v19179/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v19281\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    4 v19323/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove307 v20475/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove337 v20523/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove380 v20706/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove415 v20743/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove478 v27946/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v27997/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v28004/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v28055/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove615 v29993/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove640 v30036/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove674 v301\
    02/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    703 v30193/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove747;v19125/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove204 v19282/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove243 v19180/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove277 v19324/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove310 v27948/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v28008/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v27999/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v28057/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove482 v20483/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v20708/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove561 v2\
    0531/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve590 v20745/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove619 v30011/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove644 v30105/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove677 v30054/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove705 v30196/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove749;v19126/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v19283/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v19181/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v19325/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v27951/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v28009/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 \
    v28002/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move418 v28060/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove482 v20497/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove525 v20709/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove561 v20545/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove591 v20746/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove619 v30014/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove644 v30108/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove677 v30057/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove705 v30199/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove749;v19123/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v19281\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove24\
    3 v19178/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove277 v19323/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove310 v27947/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove340 v28007/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove382 v27998/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove418 v28056/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove482 v20468/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v20706/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove561 v20516/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove591 v20743/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove619 v30010/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove644 v301\
    03/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    677 v30053/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove705 v30194/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove749;v19127/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove204 v19283/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove244 v19182/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove277 v19325/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v27949/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v28005/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v28000/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v28058/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove482 v20498/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v2\
    0709/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve562 v20546/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove591 v20746/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove620 v30012/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove644 v30106/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove677 v30055/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove705 v30197/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove749;v19124/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v19281/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v19179/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v19323/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v27946/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 \
    v28004/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move382 v27997/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove418 v28055/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove482 v20475/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove525 v20706/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove562 v20523/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove591 v20743/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove620 v29993/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove645 v30102/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove677 v30036/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove706 v30193/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove749;v26301\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove20\
    6 v26357/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove247 v26359/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove279 v26413/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove314 v30004/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove343 v30047/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove384 v30112/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v30203/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v30018/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove528 v30115/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v30061/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove594 v30206/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623 v362\
    65/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    650 v36314/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove680 v36317/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove709 v36368/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove753;v26301/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove207 v26359/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove247 v26357/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v26413/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v30018/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v30061/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v30115/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v30206/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v3\
    0004/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve527 v30112/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove565 v30047/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove593 v30203/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove623 v36265/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove651 v36317/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove680 v36314/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove709 v36368/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove754;v26302/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v26360/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v26360/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v26414/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 \
    v30019/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move344 v30062/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove385 v30116/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove420 v30207/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove484 v30019/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove528 v30116/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v30062/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove594 v30207/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623 v36266/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove650 v36318/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove680 v36318/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove709 v36369\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove75\
    3;v26300/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove207 v26358/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove247 v26356/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove279 v26412/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove315 v30017/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove344 v30060/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v30114/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v30205/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v30011/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v30111/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v30054/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove593 v302\
    02/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    623 v36263/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove651 v36315/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove680 v36312/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove709 v36366/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove754"

/-- Consecutive entries of Row013From000Witnesses, part 2. -/
noncomputable def Row013From000WitnessesChunk2 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v26300/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove206 v26356/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v26358/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v26412/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v30011/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v30054/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v30111/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v3\
    0202/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve484 v30017/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove528 v30114/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove565 v30060/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove594 v30205/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove623 v36263/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove650 v36312/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove680 v36315/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove709 v36366/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove753"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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

end EN.Certificate.ReplayGluingRows.Block094.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block094.Rows008From000

open EN.Certificate.ReplayGluingRows.Block094
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v31293 v31628 v32355 v32451 v32355 v32451 v35471 v35495 v38246 v43849 v38472 v43\
    892 v38472 v43892 v40356 v44165;v31298 v31634 v32362 v32458 v32358 v32454 v35472 v35496 v3824\
    7 v43853 v38482 v43907 v38473 v43896 v40357 v44168;v31294 v31630 v32360 v32456 v32335 v32431 v\
    35461 v35485 v38248 v43851 v38484 v43906 v38474 v43894 v40358 v44167;v31294 v31630 v32360 v324\
    56 v32335 v32431 v35461 v35485 v38248 v43851 v38484 v43906 v38474 v43894 v40358 v44167;v31295 \
    v31631 v32361 v32457 v32349 v32445 v35468 v35492 v38241 v43843 v38466 v43885 v38471 v43891 v40\
    351 v44159;v28448 v28679 v34951 v34993 v28558 v28811 v35264 v35315 v33324 v33551 v39147 v3930\
    3 v33362 v33629 v39225 v39394;v28466 v28697 v34959 v35001 v28576 v28829 v35290 v35341 v33325 v\
    33571 v39173 v39329 v33363 v33649 v39251 v39420;v28470 v28701 v34959 v35001 v28580 v28833 v352\
    90 v35341 v33327 v33572 v39172 v39328 v33365 v33650 v39250 v39419;v28440 v28671 v34956 v34998 \
    v28550 v28803 v35273 v35324 v33310 v33534 v39138 v39294 v33348 v33612 v39216 v39385;v28455 v28\
    686 v34956 v34998 v28565 v28818 v35273 v35324 v33318 v33543 v39128 v39284 v33356 v33621 v3920\
    6 v39375;v28448 v34951 v28679 v34993 v33324 v39147 v33551 v39303 v28558 v35264 v28811 v35315 v\
    33362 v39225 v33629 v39394;v28466 v34959 v28697 v35001 v33325 v39173 v33571 v39329 v28576 v352\
    90 v28829 v35341 v33363 v39251 v33649 v39420;v28440 v34956 v28671 v34998 v33310 v39138 v33534 \
    v39294 v28550 v35273 v28803 v35324 v33348 v39216 v33612 v39385;v28470 v34959 v28701 v35001 v33\
    327 v39172 v33572 v39328 v28580 v35290 v28833 v35341 v33365 v39250 v33650 v39419;v28455 v3495\
    6 v28686 v34998 v33318 v39128 v33543 v39284 v28565 v35273 v28818 v35324 v33356 v39206 v33621 v\
    39375;v37207 v37290 v37296 v37424 v40960 v41014 v41557 v41606 v40991 v41583 v41068 v41632 v451\
    23 v45222 v45243 v45392;v37207 v37296 v37290 v37424 v40991 v41068 v41583 v41632 v40960 v41557 \
    v41014 v41606 v45123 v45243 v45222 v45392;v37217 v37305 v37305 v37432 v40988 v41066 v41587 v41\
    636 v40988 v41587 v41066 v41636 v45124 v45255 v45255 v45402;v37218 v37304 v37303 v37431 v4098\
    4 v41063 v41585 v41634 v40975 v41581 v41041 v41630 v45119 v45237 v45213 v45385;v37218 v37303 v\
    37304 v37431 v40975 v41041 v41581 v41630 v40984 v41585 v41063 v41634 v45119 v45213 v45237 v453\
    85"

/-- Consecutive entries of Row014From000Witnesses, part 0. -/
noncomputable def Row014From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;v31293/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves\
    .Part0001.maskMove198 v31628/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove237 v32355/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove271 v32451/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v32355/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v32451/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v35471/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v35495/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v38246/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v43849/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove554 \
    v38472/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move586 v43892/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove612 v38472/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove638 v43892/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove672 v40356/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove697 v44165/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove741;v31298/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v31634/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v32362/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v32458/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v32358/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v32454\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove37\
    7 v35472/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove405 v35496/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove468 v38247/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove517 v43853/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove554 v38482/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove586 v43907/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove612 v38473/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove638 v43896/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove672 v40357/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove697 v44168/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove741;v31294/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v316\
    30/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    238 v32360/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove271 v32456/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove304 v32335/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove334 v32431/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove377 v35461/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove407 v35485/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove470 v38248/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v43851/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove554 v38484/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove586 v43906/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove612 v38474/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove638 v4\
    3894/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve672 v40358/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove698 v44167/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove742;v31294/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove201 v31630/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove240 v32360/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v32456/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v32335/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v32431/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v35461/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v35485/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 v38248/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove519 \
    v43851/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move556 v38484/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove587 v43906/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove613 v38474/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove639 v43894/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove673 v40358/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove701 v44167/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove745;v31295/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v31631/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v32361/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v32457/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v32349\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove33\
    4 v32445/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove377 v35468/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove408 v35492/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove471 v38241/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove516 v43843/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove553 v38466/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove586 v43885/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove612 v38471/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove638 v43891/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove672 v40351/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove699 v44159/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove743;v284\
    48/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    203 v28679/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove242 v34951/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove275 v34993/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove308 v28558/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove338 v28811/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove381 v35264/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v35315/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v33324/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v33551/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v39147/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39303/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v3\
    3362/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve642 v33629/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove676 v39225/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove704 v39394/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove748;v28466/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove203 v28697/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v34959/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v35001/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v28576/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v28829/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v35290/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v35341/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 \
    v33325/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move522 v33571/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove558 v39173/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove589 v39329/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove616 v33363/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove642 v33649/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove676 v39251/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove704 v39420/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove748;v28470/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v28701/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v34959/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v35001\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    9 v28580/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove338 v28833/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove381 v35290/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove417 v35341/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove480 v33327/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove522 v33572/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v39172/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39328/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v33365/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove642 v33650/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove676 v39250/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove704 v394\
    19/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    748;v28440/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove203 v28671/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove242 v34956/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove275 v34998/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove308 v28550/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove338 v28803/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v35273/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v35324/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v33310/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v33534/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v39138/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v3\
    9294/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve616 v33348/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove643 v33612/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove676 v39216/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove704 v39385/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove748;v28455/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v28686/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v34956/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v34998/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v28565/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v28818/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v35273/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 \
    v35324/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move480 v33318/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove523 v33543/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove558 v39128/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove589 v39284/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove616 v33356/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove643 v33621/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove676 v39206/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove704 v39375/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove748"

/-- Consecutive entries of Row014From000Witnesses, part 1. -/
noncomputable def Row014From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28448/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v34951/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28679\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    8 v34993/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove312 v33324/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove341 v39147/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove383 v33551/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove419 v39303/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove483 v28558/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v35264/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v28811/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v35315/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove621 v33362/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove646 v39225/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove678 v336\
    29/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    707 v39394/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove750;v28466/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove205 v34959/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove245 v28697/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove278 v35001/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove312 v33325/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v39173/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v33571/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v39329/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v28576/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v35290/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v2\
    8829/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve592 v35341/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove621 v33363/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove646 v39251/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove678 v33649/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove707 v39420/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove750;v28440/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v34956/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28671/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v34998/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v33310/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v39138/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 \
    v33534/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move419 v39294/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove483 v28550/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove526 v35273/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove563 v28803/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove592 v35324/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove621 v33348/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove647 v39216/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove678 v33612/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove707 v39385/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove750;v28470/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v34959\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove24\
    6 v28701/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove278 v35001/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove313 v33327/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove341 v39172/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove383 v33572/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove419 v39328/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v28580/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v35290/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v28833/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v35341/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove622 v33365/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove646 v392\
    50/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    678 v33650/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove707 v39419/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove750;v28455/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove205 v34956/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove246 v28686/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove278 v34998/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v33318/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v39128/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v33543/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v39284/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v28565/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v3\
    5273/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve564 v28818/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove592 v35324/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove622 v33356/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove647 v39206/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove678 v33621/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove707 v39375/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove750;v37207/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v37290/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v37296/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v37424/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v40960/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 \
    v41014/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move386 v41557/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove422 v41606/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove486 v40991/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove530 v41583/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove566 v41068/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove595 v41632/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v45123/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove652 v45222/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove681 v45243/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove710 v45392/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove755;v37207\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove20\
    9 v37296/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove248 v37290/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove280 v37424/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove317 v40991/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove346 v41068/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove386 v41583/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v41632/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v40960/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove529 v41557/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove567 v41014/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove595 v41606/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove625 v451\
    23/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    654 v45243/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove681 v45222/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove710 v45392/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove756;v37217/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove208 v37305/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove248 v37305/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v37432/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v40988/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v41066/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v41587/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v41636/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v4\
    0988/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve529 v41587/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove566 v41066/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove595 v41636/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove624 v45124/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove652 v45255/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove681 v45255/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove710 v45402/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove755;v37218/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v37304/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v37303/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v37431/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 \
    v40984/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move345 v41063/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove386 v41585/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove422 v41634/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove486 v40975/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove529 v41581/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove567 v41041/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove595 v41630/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove625 v45119/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove656 v45237/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove681 v45213/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove710 v45385\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove75\
    6;v37218/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove209 v37303/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove248 v37304/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove280 v37431/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove316 v40975/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove345 v41041/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v41581/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v41630/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v40984/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove529 v41585/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove567 v41063/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove595 v416\
    34/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    625 v45119/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove653 v45213/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove681 v45237/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove710 v45385/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove755"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
    ";;;;;;;;;;;;;;;v31309 v31649 v32369 v32465 v32369 v32465 v35473 v35497 v38250 v43862 v38485 v4\
    3920 v38485 v43920 v40359 v44177;v31305 v31645 v32366 v32462 v32340 v32436 v35462 v35486 v3825\
    1 v43861 v38487 v43919 v38486 v43916 v40360 v44176;v31305 v31645 v32366 v32462 v32340 v32436 v\
    35462 v35486 v38251 v43861 v38487 v43919 v38486 v43916 v40360 v44176;v31308 v31648 v32368 v324\
    64 v32353 v32449 v35469 v35493 v38242 v43847 v38467 v43889 v38478 v43902 v40352 v44163;v28445 \
    v28676 v34950 v34992 v28555 v28808 v35263 v35314 v33326 v33553 v39152 v39308 v33364 v33631 v39\
    230 v39399;v28463 v28694 v34957 v34999 v28573 v28826 v35288 v35339 v33329 v33578 v39188 v3934\
    4 v33367 v33656 v39266 v39435;v28464 v28695 v34958 v35000 v28574 v28827 v35289 v35340 v33331 v\
    33579 v39187 v39343 v33369 v33657 v39265 v39434;v28437 v28668 v34954 v34996 v28547 v28800 v352\
    71 v35322 v33312 v33536 v39143 v39299 v33350 v33614 v39221 v39390;v28452 v28683 v34955 v34997 \
    v28562 v28815 v35272 v35323 v33320 v33545 v39133 v39289 v33358 v33623 v39211 v39380;v28445 v34\
    950 v28676 v34992 v33326 v39152 v33553 v39308 v28555 v35263 v28808 v35314 v33364 v39230 v3363\
    1 v39399;v28463 v34957 v28694 v34999 v33329 v39188 v33578 v39344 v28573 v35288 v28826 v35339 v\
    33367 v39266 v33656 v39435;v28437 v34954 v28668 v34996 v33312 v39143 v33536 v39299 v28547 v352\
    71 v28800 v35322 v33350 v39221 v33614 v39390;v28464 v34958 v28695 v35000 v33331 v39187 v33579 \
    v39343 v28574 v35289 v28827 v35340 v33369 v39265 v33657 v39434;v28452 v34955 v28683 v34997 v33\
    320 v39133 v33545 v39289 v28562 v35272 v28815 v35323 v33358 v39211 v33623 v39380;v37211 v3729\
    4 v37300 v37428 v40959 v41012 v41555 v41604 v40989 v41585 v41065 v41634 v45125 v45225 v45246 v\
    45395;v37211 v37300 v37294 v37428 v40989 v41065 v41585 v41634 v40959 v41555 v41012 v41604 v451\
    25 v45246 v45225 v45395;v37220 v37315 v37315 v37439 v40986 v41064 v41586 v41635 v40986 v41586 \
    v41064 v41635 v45126 v45261 v45261 v45406;v37221 v37314 v37312 v37438 v40981 v41061 v41583 v41\
    632 v40974 v41579 v41039 v41628 v45121 v45240 v45216 v45388;v37221 v37312 v37314 v37438 v4097\
    4 v41039 v41579 v41628 v40981 v41583 v41061 v41632 v45121 v45216 v45240 v45388"

/-- Consecutive entries of Row015From000Witnesses, part 0. -/
noncomputable def Row015From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;v31309/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mask\
    Move\
    s.Part0001.maskMove198 v31649/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove237 v32369/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove271 v32465/EN.Certificate.ReplayGluingRows.Block094.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v32369/EN.Certificate.ReplayGluingRows.Block094\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v32465/EN.Certificate.ReplayGluingRows.\
    Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v35473/EN.Certificate.ReplayGlu\
    ingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v35497/EN.Certificate.R\
    eplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v38250/EN.Certi\
    ficate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v43862/\
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove55\
    4 v38485/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove586 v43920/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove612 v38485/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove638 v43920/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove672 v40359/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove697 v44177/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove741;v31305/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v31645/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v32366/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v32462/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v32340/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v324\
    36/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    377 v35462/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove407 v35486/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove470 v38251/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove517 v43861/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove554 v38487/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove586 v43919/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove612 v38486/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove638 v43916/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove672 v40360/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove698 v44176/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove742;v31305/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v3\
    1645/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve240 v32366/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove272 v32462/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove305 v32340/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove335 v32436/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove378 v35462/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v35486/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 v38251/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove519 v43861/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove556 v38487/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove587 v43919/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove613 v38486/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove639 \
    v43916/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move673 v40360/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove701 v44176/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove745;v31308/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove199 v31648/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove238 v32368/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v32464/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v32353/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v32449/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v35469/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v35493/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471 v38242\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove51\
    6 v43847/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove553 v38467/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove586 v43889/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove612 v38478/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove638 v43902/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove672 v40352/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove699 v44163/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove743;v28445/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v28676/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v34950/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v34992/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v285\
    55/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    338 v28808/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove381 v35263/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove416 v35314/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove479 v33326/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove523 v33553/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove558 v39152/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39308/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v33364/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove643 v33631/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove676 v39230/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove704 v39399/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove748;v2\
    8463/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve203 v28694/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove242 v34957/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove275 v34999/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove308 v28573/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove338 v28826/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v35288/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v35339/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v33329/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v33578/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v39188/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39344/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 \
    v33367/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move642 v33656/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove676 v39266/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove704 v39435/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove748;v28464/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove203 v28695/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v34958/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v35000/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v28574/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v28827/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v35289/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v35340\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove47\
    9 v33331/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove522 v33579/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove558 v39187/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove589 v39343/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove616 v33369/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove642 v33657/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove676 v39265/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove704 v39434/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove748;v28437/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v28668/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v34954/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v349\
    96/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    308 v28547/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove338 v28800/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove381 v35271/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove416 v35322/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove479 v33312/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove523 v33536/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v39143/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39299/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v33350/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove643 v33614/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove676 v39221/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove704 v3\
    9390/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve748;v28452/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove203 v28683/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove242 v34955/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove276 v34997/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove309 v28562/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v28815/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v35272/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v35323/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v33320/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v33545/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v39133/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 \
    v39289/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move616 v33358/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove643 v33623/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove676 v39211/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove704 v39380/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove748;v28445/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v34950/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28676/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v34992/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v33326/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v39152/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v33553\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove41\
    9 v39308/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove483 v28555/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove526 v35263/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove563 v28808/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove592 v35314/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove621 v33364/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove647 v39230/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove678 v33631/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove707 v39399/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove750"

/-- Consecutive entries of Row015From000Witnesses, part 1. -/
noncomputable def Row015From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28463/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v34957/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v286\
    94/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    278 v34999/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove312 v33329/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove341 v39188/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove383 v33578/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove419 v39344/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove483 v28573/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v35288/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v28826/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v35339/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove621 v33367/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove646 v39266/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove678 v3\
    3656/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve707 v39435/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove750;v28437/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove205 v34954/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove245 v28668/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove278 v34996/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v33312/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v39143/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v33536/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v39299/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v28547/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v35271/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 \
    v28800/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move592 v35322/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove621 v33350/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove647 v39221/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove678 v33614/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove707 v39390/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove750;v28464/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v34958/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28695/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v35000/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v33331/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v39187\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove38\
    3 v33579/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove419 v39343/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove483 v28574/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove526 v35289/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove563 v28827/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove592 v35340/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove621 v33369/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove646 v39265/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove678 v33657/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove707 v39434/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove750;v28452/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v349\
    55/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    246 v28683/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove278 v34997/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove313 v33320/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove342 v39133/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove383 v33545/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove419 v39289/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v28562/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v35272/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v28815/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v35323/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove622 v33358/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove647 v3\
    9211/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve678 v33623/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove707 v39380/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove750;v37211/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove208 v37294/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove248 v37300/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v37428/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v40959/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v41012/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v41555/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v41604/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v40989/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove529 \
    v41585/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move566 v41065/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove595 v41634/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove624 v45125/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove653 v45225/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove681 v45246/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove710 v45395/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove755;v37211/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v37300/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v37294/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v37428/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v40989\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    5 v41065/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove386 v41585/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove421 v41634/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove485 v40959/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove529 v41555/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove567 v41012/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove595 v41604/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove625 v45125/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove656 v45246/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove681 v45225/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove710 v45395/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove756;v372\
    20/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    208 v37315/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove248 v37315/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove280 v37439/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove316 v40986/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove345 v41064/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove386 v41586/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v41635/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v40986/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove529 v41586/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove567 v41064/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove595 v41635/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove625 v4\
    5126/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve652 v45261/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove681 v45261/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove710 v45406/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove755;v37221/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove208 v37314/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v37312/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v37438/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v40981/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v41061/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v41583/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v41632/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 \
    v40974/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move529 v41579/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove567 v41039/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove595 v41628/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove625 v45121/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove656 v45240/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove681 v45216/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove710 v45388/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove756;v37221/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v37312/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v37314/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v37438\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    6 v40974/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove345 v41039/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove386 v41579/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove422 v41628/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove486 v40981/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove529 v41583/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove567 v41061/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove595 v41632/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove625 v45121/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove653 v45216/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove681 v45240/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove710 v453\
    88/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    755"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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

end EN.Certificate.ReplayGluingRows.Block094.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block094.Rows016From000

open EN.Certificate.ReplayGluingRows.Block094
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v31302 v31642 v32337 v32433 v32337 v32433 v35458 v35482 v38253 v43859 v38489 v\
    43914 v38489 v43914 v40362 v44174;v31303 v31643 v32338 v32434 v32338 v32434 v35459 v35483 v382\
    55 v43860 v38491 v43915 v38491 v43915 v40364 v44175;v31304 v31644 v32339 v32435 v32351 v32447 \
    v35460 v35484 v38243 v43845 v38468 v43887 v38480 v43901 v40354 v44162;v28444 v28675 v34930 v34\
    972 v28554 v28807 v35260 v35311 v33325 v33552 v39148 v39304 v33363 v33630 v39226 v39395;v2845\
    8 v28689 v34932 v34974 v28568 v28821 v35277 v35328 v33330 v33575 v39178 v39334 v33368 v33653 v\
    39256 v39425;v28459 v28690 v34932 v34974 v28569 v28822 v35277 v35328 v33331 v33576 v39177 v393\
    33 v33369 v33654 v39255 v39424;v28436 v28667 v34931 v34973 v28546 v28799 v35267 v35318 v33311 \
    v33535 v39139 v39295 v33349 v33613 v39217 v39386;v28451 v28682 v34931 v34973 v28561 v28814 v35\
    267 v35318 v33319 v33544 v39129 v39285 v33357 v33622 v39207 v39376;v28449 v34942 v28680 v3498\
    4 v33328 v39150 v33555 v39306 v28559 v35262 v28812 v35313 v33366 v39228 v33633 v39397;v28467 v\
    34945 v28698 v34987 v33332 v39185 v33580 v39341 v28577 v35285 v28830 v35336 v33370 v39263 v336\
    58 v39432;v28441 v34943 v28672 v34985 v33314 v39141 v33538 v39297 v28551 v35269 v28804 v35320 \
    v33352 v39219 v33616 v39388;v28471 v34946 v28702 v34988 v33334 v39184 v33582 v39340 v28581 v35\
    286 v28834 v35337 v33372 v39262 v33660 v39431;v28456 v34944 v28687 v34986 v33322 v39131 v3354\
    7 v39287 v28566 v35270 v28819 v35321 v33360 v39209 v33625 v39378;v37208 v37264 v37274 v37409 v\
    40957 v41008 v41550 v41599 v40988 v41572 v41058 v41621 v45124 v45223 v45245 v45393;v37209 v372\
    65 v37273 v37410 v40979 v41047 v41554 v41603 v40959 v41553 v41010 v41602 v45125 v45244 v45224 \
    v45394;v37214 v37270 v37279 v37415 v40978 v41046 v41557 v41606 v40987 v41575 v41057 v41624 v45\
    127 v45258 v45260 v45405;v37213 v37269 v37277 v37414 v40977 v41045 v41556 v41605 v40974 v4157\
    0 v41037 v41619 v45121 v45238 v45215 v45387;v37212 v37268 v37278 v37413 v40972 v41035 v41552 v\
    41601 v40983 v41574 v41056 v41623 v45120 v45214 v45239 v45386"

/-- Consecutive entries of Row016From000Witnesses, part 0. -/
noncomputable def Row016From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;v31302/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMov\
    es.Part0001.maskMove198 v31642/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove237 v32337/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove271 v32433/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v32337/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v32433/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v35458/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v35482/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v38253/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v43859\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove55\
    4 v38489/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove586 v43914/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove612 v38489/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove638 v43914/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove672 v40362/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove697 v44174/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove741;v31303/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v31643/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v32338/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v32434/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v32338/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v324\
    34/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    378 v35459/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove405 v35483/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove468 v38255/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove519 v43860/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove556 v38491/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove586 v43915/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove612 v38491/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove639 v43915/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove673 v40364/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove697 v44175/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove741;v31304/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v3\
    1644/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve237 v32339/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove271 v32435/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove304 v32351/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove334 v32447/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove377 v35460/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v35484/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v38243/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove516 v43845/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v38468/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove586 v43887/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove612 v38480/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove638 \
    v43901/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move672 v40354/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove699 v44162/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove743;v28444/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove203 v28675/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove242 v34930/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v34972/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v28554/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v28807/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v35260/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v35311/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v33325\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove52\
    3 v33552/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove558 v39148/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove589 v39304/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove616 v33363/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove643 v33630/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove676 v39226/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove704 v39395/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove748;v28458/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v28689/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v34932/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v34974/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v285\
    68/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    338 v28821/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove381 v35277/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove416 v35328/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove479 v33330/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove523 v33575/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove558 v39178/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39334/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v33368/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove642 v33653/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove676 v39256/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove704 v39425/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove748;v2\
    8459/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve203 v28690/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove242 v34932/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove276 v34974/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove309 v28569/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove338 v28822/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v35277/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v35328/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v33331/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v33576/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v39177/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39333/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 \
    v33369/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move643 v33654/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove676 v39255/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove704 v39424/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove748;v28436/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove203 v28667/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v34931/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v34973/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v28546/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v28799/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v35267/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v35318\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove47\
    9 v33311/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove523 v33535/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove558 v39139/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove589 v39295/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove616 v33349/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove643 v33613/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove676 v39217/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove704 v39386/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove748;v28451/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v28682/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v34931/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v349\
    73/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    309 v28561/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove338 v28814/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove381 v35267/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove417 v35318/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove480 v33319/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove523 v33544/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v39129/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39285/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v33357/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove643 v33622/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove676 v39207/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove704 v3\
    9376/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve748;v28449/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove205 v34942/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove245 v28680/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove278 v34984/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove312 v33328/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v39150/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v33555/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v39306/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v28559/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v35262/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v28812/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 \
    v35313/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move621 v33366/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove647 v39228/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove678 v33633/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove707 v39397/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove750;v28467/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v34945/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28698/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v34987/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v33332/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v39185/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v33580\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove41\
    9 v39341/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove483 v28577/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove526 v35285/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove563 v28830/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove592 v35336/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove621 v33370/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove646 v39263/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove678 v33658/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove707 v39432/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove750"

/-- Consecutive entries of Row016From000Witnesses, part 1. -/
noncomputable def Row016From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28441/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v34943/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v286\
    72/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    278 v34985/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove312 v33314/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove342 v39141/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove383 v33538/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove419 v39297/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove483 v28551/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v35269/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v28804/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v35320/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove621 v33352/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove647 v39219/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove678 v3\
    3616/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve707 v39388/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove750;v28471/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove205 v34946/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove245 v28702/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove278 v34988/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v33334/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v39184/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v33582/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v39340/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v28581/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v35286/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 \
    v28834/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move592 v35337/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove621 v33372/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove646 v39262/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove678 v33660/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove707 v39431/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove750;v28456/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v34944/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28687/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v34986/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v33322/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v39131\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove38\
    3 v33547/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove419 v39287/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove483 v28566/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove526 v35270/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove564 v28819/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove592 v35321/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove622 v33360/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove647 v39209/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove678 v33625/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove707 v39378/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove750;v37208/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v372\
    64/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    248 v37274/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove280 v37409/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove316 v40957/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove346 v41008/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove386 v41550/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove421 v41599/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v40988/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove530 v41572/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v41058/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove595 v41621/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v45124/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove653 v4\
    5223/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve681 v45245/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove710 v45393/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove755;v37209/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove210 v37265/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove248 v37273/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v37410/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v40979/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v41047/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v41554/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v41603/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v40959/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove530 \
    v41553/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move567 v41010/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove595 v41602/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove625 v45125/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove657 v45244/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove681 v45224/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove710 v45394/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove756;v37214/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v37270/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v37279/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v37415/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v40978\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    5 v41046/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove386 v41557/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove421 v41606/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove485 v40987/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove530 v41575/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove566 v41057/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove595 v41624/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v45127/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove652 v45258/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove681 v45260/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove710 v45405/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove755;v372\
    13/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    210 v37269/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove248 v37277/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove280 v37414/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove316 v40977/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove345 v41045/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove386 v41556/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v41605/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v40974/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove530 v41570/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v41037/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove595 v41619/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v4\
    5121/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve657 v45238/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove681 v45215/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove710 v45387/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove756;v37212/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove210 v37268/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v37278/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v37413/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v40972/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v41035/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v41552/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v41601/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 \
    v40983/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move529 v41574/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove566 v41056/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove595 v41623/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove624 v45120/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove653 v45214/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove681 v45239/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove710 v45386/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove755"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
    243 v43845 v38468 v43887 v38480 v43901 v40354 v44162;v28449 v28680 v34942 v34984 v28559 v2881\
    2 v35262 v35313 v33328 v33555 v39150 v39306 v33366 v33633 v39228 v39397;v28467 v28698 v34945 v\
    34987 v28577 v28830 v35285 v35336 v33332 v33580 v39185 v39341 v33370 v33658 v39263 v39432;v284\
    71 v28702 v34946 v34988 v28581 v28834 v35286 v35337 v33334 v33582 v39184 v39340 v33372 v33660 \
    v39262 v39431;v28441 v28672 v34943 v34985 v28551 v28804 v35269 v35320 v33314 v33538 v39141 v39\
    297 v33352 v33616 v39219 v39388;v28456 v28687 v34944 v34986 v28566 v28819 v35270 v35321 v3332\
    2 v33547 v39131 v39287 v33360 v33625 v39209 v39378;v28444 v34930 v28675 v34972 v33325 v39148 v\
    33552 v39304 v28554 v35260 v28807 v35311 v33363 v39226 v33630 v39395;v28458 v34932 v28689 v349\
    74 v33330 v39178 v33575 v39334 v28568 v35277 v28821 v35328 v33368 v39256 v33653 v39425;v28436 \
    v34931 v28667 v34973 v33311 v39139 v33535 v39295 v28546 v35267 v28799 v35318 v33349 v39217 v33\
    613 v39386;v28459 v34932 v28690 v34974 v33331 v39177 v33576 v39333 v28569 v35277 v28822 v3532\
    8 v33369 v39255 v33654 v39424;v28451 v34931 v28682 v34973 v33319 v39129 v33544 v39285 v28561 v\
    35267 v28814 v35318 v33357 v39207 v33622 v39376;v37209 v37273 v37265 v37410 v40959 v41010 v415\
    53 v41602 v40979 v41554 v41047 v41603 v45125 v45224 v45244 v45394;v37208 v37274 v37264 v37409 \
    v40988 v41058 v41572 v41621 v40957 v41550 v41008 v41599 v45124 v45245 v45223 v45393;v37214 v37\
    279 v37270 v37415 v40987 v41057 v41575 v41624 v40978 v41557 v41046 v41606 v45127 v45260 v4525\
    8 v45405;v37212 v37278 v37268 v37413 v40983 v41056 v41574 v41623 v40972 v41552 v41035 v41601 v\
    45120 v45239 v45214 v45386;v37213 v37277 v37269 v37414 v40974 v41037 v41570 v41619 v40977 v415\
    56 v41045 v41605 v45121 v45215 v45238 v45387"

/-- Consecutive entries of Row017From000Witnesses, part 0. -/
noncomputable def Row017From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;v31302/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Ma\
    skMo\
    ves.Part0001.maskMove200 v31642/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove239 v32337/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0002.maskMove272 v32433/EN.Certificate.ReplayGluingRows.Block094.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v32337/EN.Certificate.ReplayGluingRows.Block0\
    94.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v32433/EN.Certificate.ReplayGluingRow\
    s.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v35458/EN.Certificate.ReplayG\
    luingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v35482/EN.Certificate\
    .ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v38253/EN.Cer\
    tificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove519 v4385\
    9/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove5\
    56 v38489/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.m\
    askMove587 v43914/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0004.maskMove613 v38489/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0004.maskMove639 v43914/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0005.maskMove673 v40362/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0005.maskMove700 v44174/EN.Certificate.ReplayGluingRows.Block094.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0005.maskMove744;v31304/EN.Certificate.ReplayGluingRows.Bloc\
    k094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v31644/EN.Certificate.ReplayGluingR\
    ows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v32339/EN.Certificate.Repla\
    yGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v32435/EN.Certifica\
    te.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v32351/EN.C\
    ertificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v32\
    447/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e378 v35460/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove410 v35484/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove473 v38243/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0004.maskMove518 v43845/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0004.maskMove555 v38468/EN.Certificate.ReplayGluingRows.Block094.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0004.maskMove587 v43887/EN.Certificate.ReplayGluingRows.Block094.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove613 v38480/EN.Certificate.ReplayGluingRows.Bl\
    ock094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove639 v43901/EN.Certificate.ReplayGluin\
    gRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove673 v40354/EN.Certificate.Rep\
    layGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove702 v44162/EN.Certifi\
    cate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove746;v28449/EN\
    .Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v\
    28680/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove242 v34942/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove275 v34984/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove308 v28559/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove338 v28812/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove381 v35262/EN.Certificate.ReplayGluingRows.Block094.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v35313/EN.Certificate.ReplayGluingRows.Block094\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v33328/EN.Certificate.ReplayGluingRows.\
    Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v33555/EN.Certificate.ReplayGlu\
    ingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v39150/EN.Certificate.R\
    eplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39306/EN.Certi\
    ficate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v33366/\
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove64\
    3 v33633/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove676 v39228/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove704 v39397/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove748;v28467/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove203 v28698/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove242 v34945/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v34987/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v28577/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v28830/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v35285/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v35336/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v333\
    32/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    522 v33580/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove558 v39185/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove589 v39341/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove616 v33370/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove642 v33658/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove676 v39263/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove704 v39432/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove748;v28471/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v28702/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v34946/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v34988/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v2\
    8581/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve338 v28834/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove381 v35286/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove416 v35337/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove479 v33334/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove523 v33582/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v39184/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39340/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v33372/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove642 v33660/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove676 v39262/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove704 v39431/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove748;\
    v28441/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move203 v28672/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove242 v34943/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove275 v34985/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove308 v28551/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove338 v28804/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v35269/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v35320/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v33314/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v33538/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v39141/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39297\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove61\
    6 v33352/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove643 v33616/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove676 v39219/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove704 v39388/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove748;v28456/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove203 v28687/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v34944/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v34986/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v28566/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v28819/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v35270/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v353\
    21/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    480 v33322/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove523 v33547/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove558 v39131/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove589 v39287/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove616 v33360/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove643 v33625/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove676 v39209/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove704 v39378/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove748;v28444/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v34930/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28675/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v3\
    4972/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve312 v33325/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove342 v39148/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove383 v33552/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove419 v39304/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove483 v28554/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v35260/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v28807/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v35311/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove621 v33363/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove647 v39226/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove678 v33630/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove707 \
    v39395/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move750;v28458/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove205 v34932/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove245 v28689/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove278 v34974/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove312 v33330/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v39178/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v33575/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v39334/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v28568/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v35277/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v28821\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove59\
    2 v35328/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove621 v33368/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove646 v39256/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove678 v33653/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove707 v39425/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove750;v28436/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v34931/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28667/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v34973/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v33311/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v39139/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v335\
    35/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    419 v39295/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove483 v28546/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove526 v35267/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove563 v28799/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove592 v35318/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove621 v33349/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove647 v39217/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove678 v33613/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove707 v39386/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove750"

/-- Consecutive entries of Row017From000Witnesses, part 1. -/
noncomputable def Row017From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28459/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v34932/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v2\
    8690/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve278 v34974/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove313 v33331/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove342 v39177/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove383 v33576/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove419 v39333/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v28569/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v35277/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v28822/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v35328/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove622 v33369/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove647 v39255/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove678 \
    v33654/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move707 v39424/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove750;v28451/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove205 v34931/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove246 v28682/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove278 v34973/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v33319/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v39129/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v33544/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v39285/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v28561/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v35267\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove56\
    4 v28814/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove592 v35318/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove622 v33357/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove647 v39207/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove678 v33622/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove707 v39376/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove750;v37209/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v37273/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v37265/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v37410/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v40959/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v410\
    10/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    386 v41553/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove422 v41602/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove486 v40979/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove530 v41554/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove566 v41047/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove595 v41603/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v45125/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove655 v45224/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove681 v45244/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove710 v45394/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove755;v37208/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v3\
    7274/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve248 v37264/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove280 v37409/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove317 v40988/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove346 v41058/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove386 v41572/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v41621/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v40957/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove530 v41550/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v41008/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove595 v41599/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v45124/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove656 \
    v45245/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move681 v45223/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove710 v45393/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove756;v37214/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove211 v37279/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove248 v37270/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v37415/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v40987/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v41057/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v41575/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v41624/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v40978\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove52\
    9 v41557/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove566 v41046/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove595 v41606/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove624 v45127/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove654 v45260/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove681 v45258/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove710 v45405/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove756;v37212/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v37278/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v37268/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v37413/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v409\
    83/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    345 v41056/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove386 v41574/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove421 v41623/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove485 v40972/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove530 v41552/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove566 v41035/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove595 v41601/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v45120/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove656 v45239/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove681 v45214/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove710 v45386/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove756;v3\
    7213/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve211 v37277/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove248 v37269/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove280 v37414/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove317 v40974/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove346 v41037/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v41570/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v41619/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v40977/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove529 v41556/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v41045/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove595 v41605/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 \
    v45121/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move655 v45215/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove681 v45238/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove710 v45387/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove755"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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

end EN.Certificate.ReplayGluingRows.Block094.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block094.Rows016From000

open EN.Certificate.ReplayGluingRows.Block094
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v31307 v31647 v32352 v32448 v32352 v32448 v35466 v35490 v38240 v43842 v3846\
    5 v43884 v38465 v43884 v40350 v44158;v28447 v28678 v34936 v34978 v28557 v28810 v35261 v35312 v\
    33310 v33549 v39145 v39301 v33348 v33627 v39223 v39392;v28465 v28696 v34938 v34980 v28575 v288\
    28 v35281 v35332 v33311 v33560 v39160 v39316 v33349 v33638 v39238 v39407;v28469 v28700 v34938 \
    v34980 v28579 v28832 v35281 v35332 v33313 v33561 v39159 v39315 v33351 v33639 v39237 v39406;v28\
    439 v28670 v34937 v34979 v28549 v28802 v35268 v35319 v33308 v33532 v39136 v39292 v33346 v3361\
    0 v39214 v39383;v28454 v28685 v34937 v34979 v28564 v28817 v35268 v35319 v33309 v33541 v39126 v\
    39282 v33347 v33619 v39204 v39373;v28447 v34936 v28678 v34978 v33310 v39145 v33549 v39301 v285\
    57 v35261 v28810 v35312 v33348 v39223 v33627 v39392;v28465 v34938 v28696 v34980 v33311 v39160 \
    v33560 v39316 v28575 v35281 v28828 v35332 v33349 v39238 v33638 v39407;v28439 v34937 v28670 v34\
    979 v33308 v39136 v33532 v39292 v28549 v35268 v28802 v35319 v33346 v39214 v33610 v39383;v2846\
    9 v34938 v28700 v34980 v33313 v39159 v33561 v39315 v28579 v35281 v28832 v35332 v33351 v39237 v\
    33639 v39406;v28454 v34937 v28685 v34979 v33309 v39126 v33541 v39282 v28564 v35268 v28817 v353\
    19 v33347 v39204 v33619 v39373;v37210 v37281 v37282 v37417 v40958 v41009 v41552 v41601 v40984 \
    v41578 v41053 v41627 v45119 v45221 v45242 v45391;v37210 v37282 v37281 v37417 v40984 v41053 v41\
    578 v41627 v40958 v41552 v41009 v41601 v45119 v45242 v45221 v45391;v37219 v37287 v37287 v3742\
    1 v40983 v41052 v41581 v41630 v40983 v41581 v41052 v41630 v45120 v45251 v45251 v45399;v37218 v\
    37286 v37285 v37420 v40982 v41051 v41580 v41629 v40973 v41577 v41036 v41626 v45118 v45236 v452\
    12 v45384;v37218 v37285 v37286 v37420 v40973 v41036 v41577 v41626 v40982 v41580 v41051 v41629 \
    v45118 v45212 v45236 v45384"

/-- Consecutive entries of Row018From000Witnesses, part 0. -/
noncomputable def Row018From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v31307/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askM\
    oves.Part0001.maskMove198 v31647/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove237 v32352/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove271 v32448/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v32352/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v32448/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v35466/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v35490/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v38240/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v438\
    42/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    554 v38465/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove586 v43884/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove612 v38465/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove638 v43884/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove672 v40350/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove697 v44158/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove741;v28447/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v28678/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v34936/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v34978/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v28557/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v2\
    8810/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve381 v35261/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove416 v35312/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove479 v33310/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove522 v33549/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove558 v39145/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39301/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v33348/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove642 v33627/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove676 v39223/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove704 v39392/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove748;v28465/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 \
    v28696/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move242 v34938/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove275 v34980/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove308 v28575/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove338 v28828/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove381 v35281/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v35332/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v33311/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v33560/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v39160/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39316/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v33349\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove64\
    2 v33638/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove676 v39238/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove704 v39407/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove748;v28469/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove203 v28700/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove242 v34938/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v34980/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v28579/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v28832/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v35281/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v35332/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v333\
    13/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    522 v33561/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove558 v39159/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove589 v39315/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove616 v33351/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove642 v33639/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove676 v39237/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove704 v39406/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove748;v28439/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v28670/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v34937/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v34979/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v2\
    8549/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve338 v28802/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove381 v35268/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove416 v35319/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove479 v33308/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove523 v33532/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v39136/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39292/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v33346/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove642 v33610/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove676 v39214/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove704 v39383/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove748;\
    v28454/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move203 v28685/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove242 v34937/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove276 v34979/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove309 v28564/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove338 v28817/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v35268/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v35319/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v33309/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v33541/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v39126/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39282\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove61\
    6 v33347/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove642 v33619/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove676 v39204/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove704 v39373/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove748;v28447/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove205 v34936/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28678/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v34978/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v33310/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v39145/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v33549/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v393\
    01/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    483 v28557/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove526 v35261/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove563 v28810/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove592 v35312/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove621 v33348/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove646 v39223/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove678 v33627/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove707 v39392/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove750;v28465/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v34938/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28696/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v3\
    4980/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve312 v33311/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove341 v39160/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove383 v33560/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove419 v39316/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove483 v28575/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v35281/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v28828/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v35332/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove621 v33349/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove646 v39238/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove678 v33638/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove707 \
    v39407/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move750;v28439/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove205 v34937/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove245 v28670/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove278 v34979/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove312 v33308/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v39136/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v33532/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v39292/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v28549/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v35268/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v28802\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove59\
    2 v35319/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove621 v33346/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove646 v39214/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove678 v33610/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove707 v39383/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove750;v28469/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v34938/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v28700/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v34980/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v33313/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v39159/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v335\
    61/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    419 v39315/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove483 v28579/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove526 v35281/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove564 v28832/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove592 v35332/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove622 v33351/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove646 v39237/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove678 v33639/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove707 v39406/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove750"

/-- Consecutive entries of Row018From000Witnesses, part 1. -/
noncomputable def Row018From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28454/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v34937/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v2\
    8685/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve278 v34979/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove313 v33309/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove341 v39126/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove383 v33541/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove419 v39282/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v28564/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v35268/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v28817/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v35319/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove622 v33347/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove646 v39204/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove678 \
    v33619/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move707 v39373/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove750;v37210/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove208 v37281/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove248 v37282/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove280 v37417/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v40958/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v41009/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v41552/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v41601/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v40984/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove530 v41578\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove56\
    6 v41053/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove595 v41627/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove624 v45119/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove652 v45221/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove681 v45242/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove710 v45391/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove755;v37210/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v37282/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v37281/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v37417/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v40984/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v410\
    53/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    386 v41578/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove421 v41627/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove485 v40958/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove530 v41552/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove567 v41009/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove595 v41601/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove625 v45119/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove654 v45242/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove681 v45221/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove710 v45391/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove756;v37219/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v3\
    7287/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve248 v37287/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove280 v37421/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove316 v40983/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove346 v41052/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove386 v41581/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v41630/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v40983/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove530 v41581/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v41052/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove595 v41630/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v45120/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove652 \
    v45251/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move681 v45251/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove710 v45399/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove755;v37218/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove211 v37286/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove248 v37285/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v37420/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v40982/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v41051/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v41580/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v41629/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v40973\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove53\
    0 v41577/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove566 v41036/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove595 v41626/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove624 v45118/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove654 v45236/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove681 v45212/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove710 v45384/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove756;v37218/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v37285/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v37286/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v37420/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v409\
    73/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    346 v41036/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove386 v41577/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove421 v41626/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove486 v40982/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove530 v41580/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove566 v41051/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove595 v41629/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v45118/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove652 v45212/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove681 v45236/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove710 v45384/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove755"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
    ";;;;;;;;;;;;;;;;;;;v21099 v21123 v21178 v21213 v21178 v21213 v21395 v21412 v33324 v33362 v3355\
    1 v33629 v33551 v33629 v34411 v34449;v21093 v21124 v21175 v21214 v21184 v21223 v21396 v21413 v\
    33327 v33365 v33554 v33632 v33572 v33650 v34413 v34451;v21097 v21125 v21175 v21214 v21186 v212\
    24 v21396 v21413 v33325 v33363 v33552 v33630 v33571 v33649 v34412 v34450;v21094 v21111 v21177 \
    v21212 v21172 v21201 v21391 v21408 v33318 v33356 v33550 v33628 v33543 v33621 v34406 v34444;v21\
    098 v21118 v21177 v21212 v21176 v21208 v21391 v21408 v33310 v33348 v33549 v33627 v33534 v3361\
    2 v34398 v34436;v27774 v27950 v27805 v28006 v35675 v35698 v35765 v35797 v27950 v30016 v28006 v\
    30059 v35698 v37633 v35797 v37684;v27775 v27947 v27806 v28007 v35674 v35697 v35764 v35796 v279\
    59 v30017 v28022 v30060 v35724 v37637 v35823 v37688;v27762 v27946 v27793 v28004 v35673 v35696 \
    v35763 v35795 v27940 v29995 v27982 v30038 v35707 v37627 v35806 v37678;v27777 v27951 v27808 v28\
    009 v35674 v35695 v35764 v35794 v27962 v30019 v28023 v30062 v35724 v37635 v35823 v37686;v2776\
    9 v27949 v27800 v28005 v35673 v35694 v35763 v35793 v27948 v30011 v27999 v30054 v35707 v37619 v\
    35806 v37670;v33312 v33392 v33536 v33692 v36145 v36184 v36396 v36434 v41134 v41225 v41165 v413\
    16 v42118 v42181 v42368 v42433;v33314 v33394 v33538 v33694 v36158 v36202 v36400 v36438 v41129 \
    v41223 v41160 v41314 v42128 v42205 v42371 v42436;v33309 v33389 v33533 v33689 v36157 v36201 v36\
    399 v36437 v41131 v41226 v41162 v41317 v42129 v42207 v42373 v42438;v33308 v33388 v33532 v3368\
    8 v36156 v36200 v36398 v36436 v41127 v41221 v41158 v41312 v42127 v42203 v42369 v42434;v33313 v\
    33393 v33537 v33693 v36150 v36191 v36397 v36435 v41133 v41224 v41164 v41315 v42111 v42172 v423\
    61 v42426"

/-- Consecutive entries of Row019From000Witnesses, part 0. -/
noncomputable def Row019From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v21099/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.\
    Mask\
    Moves.Part0001.maskMove214 v21123/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove249 v21178/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove281 v21213/EN.Certificate.ReplayGluingRows.Block094.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v21178/EN.Certificate.ReplayGluingRows.Bloc\
    k094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v21213/EN.Certificate.ReplayGluingR\
    ows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v21395/EN.Certificate.Repla\
    yGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v21412/EN.Certifica\
    te.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove487 v33324/EN.C\
    ertificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v33\
    362/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMov\
    e568 v33551/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004\
    .maskMove596 v33629/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0004.maskMove626 v33551/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0005.maskMove658 v33629/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0005.maskMove682 v34411/EN.Certificate.ReplayGluingRows.Block094.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0005.maskMove711 v34449/EN.Certificate.ReplayGluingRows.Block094.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove757;v21093/EN.Certificate.ReplayGluingRows.Bl\
    ock094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v21124/EN.Certificate.ReplayGluin\
    gRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v21175/EN.Certificate.Rep\
    layGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v21214/EN.Certifi\
    cate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v21184/EN\
    .Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v\
    21223/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove387 v21396/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove423 v21413/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove487 v33327/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0004.maskMove531 v33365/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0004.maskMove568 v33554/EN.Certificate.ReplayGluingRows.Block094.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v33632/EN.Certificate.ReplayGluingRows.Block094\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove626 v33572/EN.Certificate.ReplayGluingRows.\
    Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove658 v33650/EN.Certificate.ReplayGlu\
    ingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove682 v34413/EN.Certificate.R\
    eplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove711 v34451/EN.Certi\
    ficate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove757;v21097/\
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove21\
    4 v21125/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove249 v21175/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove282 v21214/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove319 v21186/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove349 v21224/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove387 v21396/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v21413/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove490 v33325/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v33363/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove568 v33552/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v33630/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove626 v335\
    71/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    658 v33649/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove682 v34412/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove712 v34450/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove758;v21094/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove217 v21111/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove250 v21177/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v21212/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v21172/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v21201/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v21391/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v21408/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove489 v3\
    3318/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve532 v33356/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove569 v33550/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove596 v33628/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove626 v33543/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove658 v33621/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove682 v34406/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove713 v34444/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove759;v21098/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v21118/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v21177/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v21212/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 \
    v21176/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move349 v21208/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove387 v21391/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove427 v21408/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove491 v33310/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove532 v33348/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v33549/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v33627/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove626 v33534/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove658 v33612/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove682 v34398/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove714 v34436\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove76\
    0;v27774/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove218 v27950/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove251 v27805/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove285 v28006/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove320 v35675/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove355 v35698/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v35765/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v35797/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v27950/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove533 v30016/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v28006/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597 v300\
    59/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    627 v35698/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove659 v37633/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove683 v35797/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove715 v37684/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove761;v27775/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove218 v27947/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v27806/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v28007/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v35674/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v35697/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v35764/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v3\
    5796/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve495 v27959/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove533 v30017/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove570 v28022/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove597 v30060/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove627 v35724/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove659 v37637/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove683 v35823/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove715 v37688/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove761;v27762/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219 v27946/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v27793/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 \
    v28004/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move320 v35673/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove351 v35696/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove389 v35763/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove431 v35795/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove495 v27940/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v29995/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v27982/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597 v30038/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove628 v35707/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove659 v37627/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove684 v35806\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove71\
    5 v37678/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove762;v27777/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove218 v27951/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove251 v27808/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove285 v28009/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove320 v35674/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v35695/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v35764/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v35794/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v27962/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v30019/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v280\
    23/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    597 v30062/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove627 v35724/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove660 v37635/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove683 v35823/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove716 v37686/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove761;v27769/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219 v27949/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v27800/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v28005/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v35673/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v35694/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v3\
    5763/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve433 v35793/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove495 v27948/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove534 v30011/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove571 v27999/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove597 v30054/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove628 v35707/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove660 v37619/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove684 v35806/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove716 v37670/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove762"

/-- Consecutive entries of Row019From000Witnesses, part 1. -/
noncomputable def Row019From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v33312/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v33392/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 \
    v33536/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move291 v33692/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove322 v36145/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove363 v36184/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove392 v36396/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove447 v36434/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v41134/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 v41225/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 v41165/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove600 v41316/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove630 v42118/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove664 v42181\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove68\
    6 v42368/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove725 v42433/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove767;v33314/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove227 v33394/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove255 v33538/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove291 v33694/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v36158/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v36202/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v36400/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v36438/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v41129/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 v412\
    23/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    574 v41160/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove600 v41314/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove630 v42128/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove664 v42205/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove686 v42371/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove725 v42436/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove767;v33309/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v33389/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v33533/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v33689/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v36157/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v3\
    6201/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve392 v36399/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove447 v36437/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove501 v41131/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove537 v41226/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove574 v41162/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove600 v41317/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove630 v42129/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove663 v42207/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove686 v42373/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove725 v42438/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove767;v33308/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 \
    v33388/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move255 v33532/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove291 v33688/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove322 v36156/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove365 v36200/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove392 v36398/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v36436/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v41127/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 v41221/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 v41158/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove600 v41312/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove630 v42127\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove66\
    4 v42203/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove686 v42369/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove725 v42434/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove767;v33313/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove227 v33393/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove255 v33537/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v33693/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v36150/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v36191/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v36397/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v36435/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v411\
    33/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    538 v41224/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove574 v41164/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove600 v41315/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove630 v42111/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove664 v42172/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove686 v42361/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove726 v42426/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.maskMove768"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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

end EN.Certificate.ReplayGluingRows.Block094.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block094.Rows016From000

open EN.Certificate.ReplayGluingRows.Block094
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v21090 v21127 v21179 v21225 v21179 v21225 v21397 v21414 v33333 v33371 v335\
    81 v33659 v33581 v33659 v34419 v34457;v21091 v21128 v21180 v21226 v21181 v21227 v21398 v21415 \
    v33331 v33369 v33576 v33654 v33579 v33657 v34417 v34455;v21092 v21112 v21182 v21219 v21170 v21\
    202 v21392 v21409 v33321 v33359 v33567 v33645 v33546 v33624 v34408 v34446;v21094 v21119 v2118\
    3 v21220 v21177 v21209 v21393 v21410 v33313 v33351 v33561 v33639 v33537 v33615 v34401 v34439;v\
    27775 v27959 v27806 v28022 v35674 v35724 v35764 v35823 v27947 v30017 v28007 v30060 v35697 v376\
    37 v35796 v37688;v27778 v27956 v27809 v28025 v35681 v35722 v35771 v35821 v27956 v30020 v28025 \
    v30063 v35722 v37644 v35821 v37695;v27763 v27953 v27794 v28013 v35679 v35720 v35769 v35819 v27\
    941 v29996 v27983 v30039 v35705 v37631 v35804 v37682;v27779 v27960 v27810 v28027 v35682 v3571\
    6 v35772 v35815 v27957 v30021 v28026 v30064 v35723 v37643 v35822 v37694;v27770 v27958 v27801 v\
    28018 v35680 v35711 v35770 v35810 v27949 v30012 v28000 v30055 v35706 v37623 v35805 v37674;v333\
    19 v33422 v33566 v33722 v36144 v36187 v36399 v36437 v41132 v41259 v41183 v41350 v42122 v42186 \
    v42373 v42438;v33322 v33424 v33568 v33724 v36163 v36214 v36414 v36452 v41127 v41252 v41176 v41\
    343 v42127 v42219 v42385 v42450;v33315 v33419 v33563 v33719 v36159 v36212 v36412 v36450 v4112\
    5 v41261 v41180 v41352 v42126 v42222 v42388 v42453;v33306 v33413 v33557 v33713 v36155 v36210 v\
    36410 v36448 v41129 v41241 v41170 v41332 v42128 v42212 v42378 v42443;v33321 v33423 v33567 v337\
    23 v36151 v36195 v36406 v36444 v41126 v41256 v41182 v41347 v42115 v42177 v42366 v42431"

/-- Consecutive entries of Row020From000Witnesses, part 0. -/
noncomputable def Row020From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v21090/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .Mas\
    kMoves.Part0001.maskMove212 v21127/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove249 v21179/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove281 v21225/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v21179/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v21225/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v21397/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v21414/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove487 v33333/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v3\
    3371/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve568 v33581/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove596 v33659/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove626 v33581/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove658 v33659/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove682 v34419/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove711 v34457/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove757;v21091/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v21128/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v21180/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v21226/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v21181/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 \
    v21227/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move387 v21398/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove424 v21415/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove488 v33331/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove531 v33369/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove568 v33576/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v33654/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove626 v33579/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove658 v33657/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove682 v34417/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove712 v34455/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove758;v21092\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove21\
    5 v21112/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove250 v21182/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove281 v21219/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove318 v21170/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove347 v21202/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove387 v21392/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v21409/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove489 v33321/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v33359/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v33567/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v33645/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove626 v335\
    46/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    658 v33624/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove682 v34408/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove713 v34446/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove759;v21094/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove213 v21119/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove250 v21183/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v21220/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v21177/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v21209/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v21393/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v21410/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v3\
    3313/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve532 v33351/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove569 v33561/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove596 v33639/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove626 v33537/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove658 v33615/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove682 v34401/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove714 v34439/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove760;v27775/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219 v27959/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v27806/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v28022/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 \
    v35674/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move355 v35724/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove389 v35764/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove435 v35823/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove495 v27947/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove533 v30017/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v28007/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597 v30060/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove628 v35697/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove659 v37637/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove684 v35796/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove715 v37688\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove76\
    2;v27778/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove218 v27956/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove251 v27809/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove285 v28025/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove320 v35681/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove355 v35722/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v35771/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v35821/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v27956/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove533 v30020/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v28025/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597 v300\
    63/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    627 v35722/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove659 v37644/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove683 v35821/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove715 v37695/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove761;v27763/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove219 v27953/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v27794/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v28013/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v35679/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v35720/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v35769/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v3\
    5819/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve495 v27941/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove534 v29996/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove571 v27983/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove597 v30039/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove628 v35705/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove659 v37631/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove684 v35804/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove715 v37682/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove762;v27779/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219 v27960/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v27810/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 \
    v28027/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move320 v35682/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove355 v35716/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove389 v35772/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove435 v35815/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove495 v27957/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove533 v30021/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v28026/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597 v30064/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove628 v35723/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove659 v37643/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove683 v35822\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove71\
    5 v37694/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove761;v27770/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove219 v27958/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove251 v27801/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove286 v28018/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove320 v35680/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v35711/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v35770/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v35810/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v27949/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v30012/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v280\
    00/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    597 v30055/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove628 v35706/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove660 v37623/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove684 v35805/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove716 v37674/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove762;v33319/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v33422/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v33566/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v33722/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v36144/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 v36187/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v3\
    6399/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve448 v36437/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove502 v41132/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove537 v41259/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove574 v41183/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove600 v41350/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove630 v42122/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove664 v42186/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove686 v42373/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove726 v42438/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.maskMove768"

/-- Consecutive entries of Row020From000Witnesses, part 1. -/
noncomputable def Row020From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v33322/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v33424/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 \
    v33568/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move291 v33724/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove322 v36163/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove363 v36214/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove392 v36414/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove447 v36452/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v41127/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove537 v41252/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 v41176/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove600 v41343/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove630 v42127/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove663 v42219\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove68\
    6 v42385/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove725 v42450/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove767;v33315/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove226 v33419/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove255 v33563/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove291 v33719/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v36159/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 v36212/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v36412/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v36450/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v41125/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove537 v412\
    61/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    574 v41180/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove600 v41352/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove630 v42126/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove663 v42222/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove686 v42388/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove725 v42453/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove767;v33306/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v33413/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v33557/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v33713/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v36155/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 v3\
    6210/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve392 v36410/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove447 v36448/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove501 v41129/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove537 v41241/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove574 v41170/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove600 v41332/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove630 v42128/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove663 v42212/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove686 v42378/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove725 v42443/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove767;v33321/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 \
    v33423/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move255 v33567/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove291 v33723/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove322 v36151/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove363 v36195/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove392 v36406/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v36444/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v41126/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove537 v41256/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 v41182/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove600 v41347/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove630 v42115\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove66\
    4 v42177/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove686 v42366/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove726 v42431/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0006.maskMove768"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
    ";;;;;;;;;;;;;;;;;;;;;v21096 v21130 v21181 v21227 v21181 v21227 v21398 v21415 v33330 v33368 v33\
    575 v33653 v33575 v33653 v34416 v34454;v21093 v21113 v21184 v21221 v21171 v21203 v21393 v2141\
    0 v33319 v33357 v33566 v33644 v33544 v33622 v34407 v34445;v21098 v21120 v21184 v21221 v21177 v\
    21209 v21393 v21410 v33311 v33349 v33560 v33638 v33535 v33613 v34400 v34438;v27777 v27962 v278\
    08 v28023 v35674 v35724 v35764 v35823 v27951 v30019 v28009 v30062 v35695 v37635 v35794 v37686;\
    v27779 v27957 v27810 v28026 v35682 v35723 v35772 v35822 v27960 v30021 v28027 v30064 v35716 v37\
    643 v35815 v37694;v27765 v27954 v27796 v28014 v35679 v35720 v35769 v35819 v27943 v29998 v2798\
    5 v30041 v35702 v37629 v35801 v37680;v27781 v27963 v27812 v28029 v35683 v35717 v35773 v35816 v\
    27963 v30023 v28029 v30066 v35717 v37642 v35816 v37693;v27772 v27959 v27803 v28019 v35680 v357\
    11 v35770 v35810 v27951 v30014 v28002 v30057 v35703 v37621 v35802 v37672;v33325 v33427 v33571 \
    v33727 v36144 v36187 v36399 v36437 v41142 v41260 v41185 v41351 v42121 v42185 v42372 v42437;v33\
    328 v33429 v33573 v33729 v36163 v36214 v36414 v36452 v41140 v41253 v41177 v41344 v42119 v4221\
    8 v42384 v42449;v33316 v33420 v33564 v33720 v36160 v36213 v36413 v36451 v41134 v41262 v41181 v\
    41353 v42118 v42221 v42387 v42452;v33307 v33414 v33558 v33714 v36155 v36210 v36410 v36448 v411\
    39 v41242 v41171 v41333 v42120 v42211 v42377 v42442;v33327 v33428 v33572 v33728 v36152 v36196 \
    v36407 v36445 v41132 v41257 v41183 v41348 v42114 v42176 v42365 v42430"

/-- Consecutive entries of Row021From000Witnesses, part 0. -/
noncomputable def Row021From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v21096/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.Ma\
    skMoves.Part0001.maskMove212 v21130/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove249 v21181/EN.Certificate.ReplayGluingRows.Block094.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove282 v21227/EN.Certificate.ReplayGluingRows.Block094.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v21181/EN.Certificate.ReplayGluingRows.Bl\
    ock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v21227/EN.Certificate.ReplayGluin\
    gRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v21398/EN.Certificate.Rep\
    layGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v21415/EN.Certifi\
    cate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v33330/EN\
    .Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v\
    33368/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskM\
    ove568 v33575/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    04.maskMove596 v33653/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0004.maskMove626 v33575/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0005.maskMove658 v33653/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0005.maskMove682 v34416/EN.Certificate.ReplayGluingRows.Block094.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0005.maskMove711 v34454/EN.Certificate.ReplayGluingRows.Block094\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove757;v21093/EN.Certificate.ReplayGluingRows.\
    Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v21113/EN.Certificate.ReplayGlu\
    ingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v21184/EN.Certificate.R\
    eplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v21221/EN.Certi\
    ficate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v21171/\
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    7 v21203/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove387 v21393/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove425 v21410/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove489 v33319/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove532 v33357/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove569 v33566/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v33644/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove626 v33544/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove658 v33622/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove682 v34407/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove713 v34445/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove759;v210\
    98/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    213 v21120/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove250 v21184/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove284 v21221/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove319 v21177/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove350 v21209/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove388 v21393/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v21410/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v33311/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v33349/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v33560/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v33638/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove626 v3\
    3535/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve658 v33613/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove682 v34400/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove714 v34438/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove760;v27777/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove219 v27962/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v27808/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v28023/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v35674/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v35724/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v35764/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v35823/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 \
    v27951/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move533 v30019/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove571 v28009/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove597 v30062/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove628 v35695/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove659 v37635/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove684 v35794/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove715 v37686/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove762;v27779/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v27957/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v27810/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v28026\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    0 v35682/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove351 v35723/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove389 v35772/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove431 v35822/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove495 v27960/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove533 v30021/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v28027/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597 v30064/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove627 v35716/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove659 v37643/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove684 v35815/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove715 v376\
    94/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    762;v27765/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove219 v27954/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove251 v27796/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove286 v28014/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove320 v35679/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove356 v35720/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v35769/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v35819/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v27943/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v29998/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v27985/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597 v3\
    0041/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve628 v35702/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove659 v37629/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove684 v35801/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove715 v37680/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove762;v27781/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v27963/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v27812/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v28029/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v35683/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v35717/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v35773/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 \
    v35816/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move495 v27963/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove533 v30023/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove570 v28029/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove597 v30066/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove627 v35717/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove659 v37642/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove683 v35816/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove715 v37693/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove761;v27772/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219 v27959/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v27803\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    6 v28019/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove320 v35680/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove358 v35711/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove390 v35770/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove438 v35810/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove496 v27951/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v30014/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v28002/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597 v30057/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove628 v35703/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove660 v37621/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove684 v358\
    02/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    716 v37672/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove762;v33325/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove226 v33427/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove255 v33571/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove291 v33727/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove322 v36144/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v36187/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v36399/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450 v36437/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove504 v41142/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove537 v41260/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 v4\
    1185/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve600 v41351/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove630 v42121/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove663 v42185/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove686 v42372/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove726 v42437/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0006.maskMove768;v33328/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v33429/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v33573/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v33729/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v36163/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v36214/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 \
    v36414/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move449 v36452/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove503 v41140/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove537 v41253/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove574 v41177/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove600 v41344/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove630 v42119/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove663 v42218/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove686 v42384/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove725 v42449/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove767"

/-- Consecutive entries of Row021From000Witnesses, part 1. -/
noncomputable def Row021From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v33316/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v33420\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove25\
    5 v33564/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove291 v33720/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove322 v36160/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove363 v36213/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove392 v36413/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove447 v36451/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v41134/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove537 v41262/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 v41181/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove600 v41353/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove630 v42118/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove663 v422\
    21/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    686 v42387/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove725 v42452/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove767;v33307/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove226 v33414/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove255 v33558/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove291 v33714/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v36155/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v36210/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v36410/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v36448/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v41139/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 v4\
    1242/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve574 v41171/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove600 v41333/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove630 v42120/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove663 v42211/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove686 v42377/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove725 v42442/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove767;v33327/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v33428/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v33572/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v33728/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v36152/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 \
    v36196/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move392 v36407/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove448 v36445/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove502 v41132/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove538 v41257/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove574 v41183/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove601 v41348/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove630 v42114/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove664 v42176/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove686 v42365/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove726 v42430/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.maskMove768"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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

end EN.Certificate.ReplayGluingRows.Block094.Rows016From000
end
