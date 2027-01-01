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
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P071

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block074.Rows024From000

open EN.Certificate.ReplayGluingRows.Block074
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v18201 v18613 v19018 v19506 v19018 v19506 v20807 v20932 v25621 v25839 \
    v25983 v26719 v25983 v26719 v30303 v30749;v18203 v18616 v19031 v19521 v19021 v19510 v20811 v20\
    937 v25623 v25843 v25998 v26735 v25988 v26724 v30307 v30754;v18204 v18617 v19030 v19520 v1902\
    2 v19511 v20810 v20936 v25627 v25842 v25994 v26734 v25989 v26723 v30306 v30753;v18226 v18644 v\
    19116 v19625 v19064 v19562 v20832 v20963 v25671 v25877 v26181 v26861 v26030 v26786 v30334 v307\
    87;v18217 v18634 v19100 v19607 v19054 v19551 v20824 v20954 v25669 v25866 v26172 v26841 v26028 \
    v26774 v30325 v30777;v18225 v18643 v19108 v19616 v19063 v19561 v20831 v20962 v25670 v25876 v26\
    163 v26851 v26029 v26785 v30333 v30786;v18227 v18646 v19121 v19631 v19066 v19565 v20835 v2096\
    7 v25674 v25880 v26187 v26867 v26034 v26790 v30337 v30791;v18228 v18647 v19120 v19630 v19067 v\
    19566 v20834 v20966 v25676 v25879 v26185 v26866 v26035 v26789 v30336 v30790;v22154 v22719 v228\
    93 v23250 v25748 v26553 v30426 v30901 v26063 v30493 v26985 v30984 v28143 v34895 v36781 v37883;\
    v22146 v22710 v22886 v23242 v25739 v26543 v30418 v30892 v26062 v30486 v26984 v30976 v28142 v34\
    880 v36780 v37874"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v18201/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove232 v18613/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove255 v19018/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v19506/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v19018/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v19506/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v20807/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v20932/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v25621\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove42\
    6 v25839/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove454 v25983/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove477 v26719/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove495 v25983/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove516 v26719/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove533 v30303/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v30749/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590;v18203/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v18616/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v19031/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v19521/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v190\
    21/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    316 v19510/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove333 v20811/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove358 v20937/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove392 v25623/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove426 v25843/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove455 v25998/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove477 v26735/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v25988/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove516 v26724/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove533 v30307/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove560 v30754/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592;v1\
    8204/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve233 v18617/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove256 v19030/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove275 v19520/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove292 v19022/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove316 v19511/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v20810/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v20936/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v25627/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v25842/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v25994/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove477 v26734/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 \
    v25989/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move516 v26723/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove533 v30306/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove560 v30753/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove592;v18226/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove235 v18644/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v19116/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v19625/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v19064/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v19562/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v20832/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v20963\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    8 v25671/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove429 v25877/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove457 v26181/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove479 v26861/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove498 v26030/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove518 v26786/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v30334/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v30787/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596;v18217/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v18634/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v19100/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v196\
    07/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    294 v19054/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove319 v19551/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove336 v20824/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove364 v20954/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove398 v25669/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove430 v25866/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457 v26172/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v26841/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v26028/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v26774/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v30325/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v3\
    0777/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve596;v18225/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove235 v18643/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove259 v19108/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove277 v19616/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove294 v19063/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v19561/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v20831/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v20962/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v25670/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v25876/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457 v26163/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 \
    v26851/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move498 v26029/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove518 v26785/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove535 v30333/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove564 v30786/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove596;v18227/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v18646/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v19121/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v19631/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v19066/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v19565/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v20835\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove36\
    4 v20967/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove398 v25674/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove429 v25880/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove457 v26187/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove479 v26867/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove498 v26034/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v26790/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v30337/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v30791/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596;v18228/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v18647/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v191\
    20/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    277 v19630/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove294 v19067/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove319 v19566/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove336 v20834/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove364 v20966/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove398 v25676/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v25879/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457 v26185/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v26866/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v26035/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v26789/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v3\
    0336/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve564 v30790/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove596;v22154/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove240 v22719/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove263 v22893/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove280 v23250/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v25748/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v26553/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v30426/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v30901/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v26063/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v30493/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461 \
    v26985/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move482 v30984/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove501 v28143/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove523 v34895/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove539 v36781/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove574 v37883/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove606;v22146/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v22710/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v22886/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v23242/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v25739/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v26543\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove33\
    9 v30418/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove372 v30892/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove406 v26062/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove434 v30486/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove461 v26984/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove483 v30976/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v28142/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v34880/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 v36780/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 v37874/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove606"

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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;v18212 v18629 v19046 v19543 v19046 v19543 v20822 v20952 v25633 v2586\
    2 v26023 v26765 v26023 v26765 v30321 v30773;v18213 v18630 v19045 v19542 v19049 v19546 v20820 v\
    20950 v25635 v25859 v26014 v26764 v26025 v26761 v30318 v30770;v18240 v18661 v19124 v19635 v190\
    82 v19583 v20843 v20976 v25685 v25897 v26190 v26873 v26047 v26809 v30346 v30801;v18222 v18640 \
    v19103 v19611 v19061 v19559 v20829 v20960 v25675 v25873 v26175 v26846 v26036 v26782 v30330 v30\
    783;v18235 v18655 v19111 v19620 v19076 v19576 v20838 v20970 v25681 v25890 v26166 v26856 v2604\
    2 v26801 v30340 v30794;v18244 v18670 v19136 v19653 v19091 v19598 v20852 v20990 v25693 v25912 v\
    26205 v26897 v26056 v26831 v30357 v30818;v18247 v18673 v19135 v19652 v19094 v19601 v20849 v209\
    87 v25689 v25908 v26203 v26896 v26059 v26827 v30353 v30814;v22161 v22728 v22899 v23258 v25757 \
    v26566 v30435 v30912 v26080 v30500 v26996 v30993 v28182 v34903 v36795 v37896;v22148 v22713 v22\
    888 v23245 v25742 v26549 v30422 v30897 v26073 v30489 v26990 v30980 v28181 v34882 v36789 v37881"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v18212/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove232 v18629/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove255 v19046/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v19543/EN.Certificate.ReplayGluingRows.Block0\
    74.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v19046/EN.Certificate.ReplayGluingRow\
    s.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v19543/EN.Certificate.ReplayG\
    luingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v20822/EN.Certificate\
    .ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v20952/EN.Cer\
    tificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v2563\
    3/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove4\
    26 v25862/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.m\
    askMove454 v26023/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0003.maskMove477 v26765/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0003.maskMove495 v26023/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0004.maskMove516 v26765/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0004.maskMove533 v30321/EN.Certificate.ReplayGluingRows.Block074.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v30773/EN.Certificate.ReplayGluingRows.Bloc\
    k074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590;v18213/EN.Certificate.ReplayGluingR\
    ows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v18630/EN.Certificate.Repla\
    yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v19045/EN.Certifica\
    te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v19542/EN.C\
    ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v19\
    049/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e316 v19546/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove333 v20820/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove359 v20950/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove393 v25635/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove425 v25859/EN.Certificate.ReplayGluingRows.Block074.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove455 v26014/EN.Certificate.ReplayGluingRows.Block074.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove477 v26764/EN.Certificate.ReplayGluingRows.Bl\
    ock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v26025/EN.Certificate.ReplayGluin\
    gRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove516 v26761/EN.Certificate.Rep\
    layGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove533 v30318/EN.Certifi\
    cate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove561 v30770/EN\
    .Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove593;v\
    18240/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove235 v18661/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove259 v19124/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove277 v19635/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove294 v19082/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove319 v19583/EN.Certificate.ReplayGluingRows.Block074.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v20843/EN.Certificate.ReplayGluingRows.Block074\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v20976/EN.Certificate.ReplayGluingRows.\
    Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v25685/EN.Certificate.ReplayGlu\
    ingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v25897/EN.Certificate.R\
    eplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457 v26190/EN.Certi\
    ficate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v26873/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove49\
    8 v26047/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove518 v26809/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove535 v30346/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove564 v30801/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove596;v18222/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove235 v18640/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v19103/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v19611/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v19061/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v19559/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v20829/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v209\
    60/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    398 v25675/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove430 v25873/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove457 v26175/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove479 v26846/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove498 v26036/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove519 v26782/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v30330/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v30783/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596;v18235/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v18655/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v19111/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v1\
    9620/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve294 v19076/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove319 v19576/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove336 v20838/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove365 v20970/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove399 v25681/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v25890/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457 v26166/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v26856/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v26042/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v26801/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v30340/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 \
    v30794/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move597;v18244/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove235 v18670/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove259 v19136/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove277 v19653/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove294 v19091/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v19598/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v20852/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v20990/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v25693/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v25912/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457 v26205\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove47\
    9 v26897/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove498 v26056/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove519 v26831/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove535 v30357/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove564 v30818/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove596;v18247/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v18673/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v19135/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v19652/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v19094/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v19601/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v208\
    49/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    365 v20987/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove399 v25689/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove430 v25908/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove457 v26203/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove479 v26896/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove498 v26059/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove519 v26827/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v30353/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v30814/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597;v22161/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v22728/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v2\
    2899/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve280 v23258/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove297 v25757/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove322 v26566/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove339 v30435/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove372 v30912/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v26080/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v30500/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461 v26996/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v30993/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v28182/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v34903/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 \
    v36795/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move574 v37896/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove606;v22148/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove240 v22713/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove263 v22888/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove280 v23245/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v25742/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v26549/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v30422/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v30897/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v26073/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v30489\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove46\
    1 v26990/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove483 v30980/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove501 v28181/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove523 v34882/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove539 v36789/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove575 v37881/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove606"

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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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

end EN.Certificate.ReplayGluingRows.Block074.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block074.Rows024From000

open EN.Certificate.ReplayGluingRows.Block074
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v18215 v18632 v19048 v19545 v19048 v19545 v20819 v20949 v25640 v2585\
    8 v26015 v26760 v26015 v26760 v30317 v30769;v18241 v18662 v19125 v19636 v19081 v19582 v20842 v\
    20975 v25684 v25896 v26191 v26872 v26045 v26808 v30345 v30800;v18223 v18641 v19104 v19612 v190\
    60 v19558 v20828 v20959 v25674 v25872 v26176 v26845 v26034 v26781 v30329 v30782;v18236 v18656 \
    v19112 v19621 v19075 v19575 v20837 v20969 v25680 v25889 v26167 v26855 v26040 v26800 v30339 v30\
    793;v18245 v18671 v19139 v19656 v19090 v19597 v20851 v20989 v25692 v25911 v26209 v26893 v2605\
    4 v26830 v30356 v30817;v18248 v18674 v19138 v19655 v19093 v19600 v20848 v20986 v25688 v25907 v\
    26207 v26892 v26055 v26826 v30352 v30813;v22162 v22729 v22900 v23259 v25761 v26568 v30436 v309\
    13 v26084 v30501 v26997 v30994 v28167 v34900 v36794 v37895;v22149 v22714 v22889 v23246 v25746 \
    v26551 v30423 v30898 v26077 v30490 v26991 v30981 v28166 v34881 v36788 v37880"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v18215/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove232 v18632/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove255 v19048/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v19545/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v19048/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v19545/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v20819/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v20949/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v256\
    40/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    426 v25858/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove454 v26015/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove477 v26760/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove495 v26015/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove516 v26760/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove533 v30317/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v30769/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590;v18241/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v18662/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v19125/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v19636/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v1\
    9081/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve319 v19582/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove336 v20842/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove364 v20975/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove398 v25684/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove429 v25896/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove457 v26191/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v26872/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v26045/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v26808/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v30345/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v30800/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596;\
    v18223/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move235 v18641/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove259 v19104/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove277 v19612/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove294 v19060/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove319 v19558/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v20828/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v20959/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v25674/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v25872/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457 v26176/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v26845\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove49\
    8 v26034/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove519 v26781/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove535 v30329/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove564 v30782/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove596;v18236/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove235 v18656/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v19112/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v19621/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v19075/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v19575/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v20837/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v209\
    69/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    399 v25680/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove429 v25889/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove457 v26167/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove479 v26855/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove498 v26040/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove518 v26800/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v30339/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v30793/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597;v18245/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v18671/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v19139/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v1\
    9656/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve294 v19090/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove319 v19597/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove336 v20851/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove364 v20989/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove398 v25692/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v25911/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457 v26209/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v26893/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v26054/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v26830/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v30356/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 \
    v30817/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move596;v18248/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove235 v18674/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove259 v19138/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove277 v19655/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove294 v19093/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v19600/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v20848/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v20986/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v25688/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v25907/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457 v26207\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove47\
    9 v26892/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove498 v26055/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove518 v26826/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove535 v30352/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove565 v30813/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove597;v22162/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v22729/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v22900/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v23259/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v25761/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v26568/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v304\
    36/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    372 v30913/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove406 v26084/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove434 v30501/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove461 v26997/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove483 v30994/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove501 v28167/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v34900/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 v36794/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 v37895/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove606;v22149/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v22714/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v2\
    2889/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve280 v23246/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove297 v25746/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove322 v26551/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove339 v30423/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove372 v30898/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v26077/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v30490/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461 v26991/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v30981/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v28166/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v34881/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 \
    v36788/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move575 v37880/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove606"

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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v18268 v18696 v19177 v19698 v19177 v19698 v20871 v21011 v25713 v259\
    40 v26254 v26947 v26254 v26947 v30382 v30845;v18256 v18682 v19156 v19674 v19147 v19664 v20860 \
    v20998 v25699 v25924 v26239 v26920 v26220 v26909 v30369 v30830;v18263 v18690 v19164 v19683 v19\
    171 v19691 v20867 v21006 v25707 v25933 v26230 v26930 v26247 v26939 v30377 v30839;v18269 v1869\
    8 v19182 v19704 v19179 v19701 v20873 v21014 v25715 v25943 v26260 v26953 v26256 v26951 v30384 v\
    30848;v18270 v18699 v19181 v19703 v19180 v19702 v20872 v21013 v25714 v25942 v26258 v26952 v262\
    57 v26950 v30383 v30847;v22205 v22781 v22937 v23304 v25892 v26803 v30470 v30955 v26298 v30549 \
    v27082 v31050 v30549 v36836 v36882 v37945;v22192 v22766 v22926 v23291 v25868 v26776 v30459 v30\
    942 v26293 v30532 v27065 v31031 v30532 v36819 v36866 v37927"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v18268/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0001.maskMove236 v18696/EN.Certificate.ReplayGluingRows.Block074.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v19177/EN.Certificate.ReplayGluing\
      Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v19698/EN.Certificat\
      e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v19177\
      /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
      Move320 v19698/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0002.maskMove337 v20871/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0002.maskMove366 v21011/EN.Certificate.ReplayGluingRows.Block074.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v25713/EN.Certificate.ReplayGluingRows\
      .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v25940/EN.Certificate.Re\
      playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v26254/EN.\
      Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
      480 v26947/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0003.maskMove499 v26254/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0004.maskMove520 v26947/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v30382/EN.Certificate.ReplayGluingRows.Blo\
      ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v30845/EN.Certificate.Replay\
      GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598;v18256/EN.Cert\
      ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 \
      v18682/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      2.maskMove261 v19156/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0002.maskMove278 v19674/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0002.maskMove295 v19147/EN.Certificate.ReplayGluingRows.Block07\
      4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v19664/EN.Certificate.ReplayGlui\
      ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v20860/EN.Certific\
      ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v209\
      98/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
      skMove402 v25699/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0003.maskMove432 v25924/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0003.maskMove459 v26239/EN.Certificate.ReplayGluingRows.Block074.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v26920/EN.Certificate.ReplayGluingRo\
      ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v26220/EN.Certificate.\
      ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v26909/E\
      N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
      ve536 v30369/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0004.maskMove568 v30830/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0004.maskMove600;v18263/EN.Certificate.ReplayGluingRows.Block074.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v18690/EN.Certificate.ReplayGluingRows.B\
      lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v19164/EN.Certificate.Repl\
      ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v19683/EN.Ce\
      rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
      5 v19171/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      002.maskMove320 v19691/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
      askMoves.Part0002.maskMove337 v20867/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
      b657caa4c1b7.MaskMoves.Part0002.maskMove367 v21006/EN.Certificate.ReplayGluingRows.Block\
      074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v25707/EN.Certificate.ReplayGl\
      uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v25933/EN.Certif\
      icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v2\
      6230/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
      maskMove480 v26930/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0003.maskMove499 v26247/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0004.maskMove520 v26939/EN.Certificate.ReplayGluingRows.Block074.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v30377/EN.Certificate.ReplayGluing\
      Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove567 v30839/EN.Certificat\
      e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove599;v18269\
      /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
      Move237 v18698/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0002.maskMove261 v19182/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0002.maskMove278 v19704/EN.Certificate.ReplayGluingRows.Block074.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v19179/EN.Certificate.ReplayGluingRows\
      .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v19701/EN.Certificate.Re\
      playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v20873/EN.\
      Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
      368 v21014/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0003.maskMove402 v25715/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0003.maskMove432 v25943/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0003.maskMove459 v26260/EN.Certificate.ReplayGluingRows.Blo\
      ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v26953/EN.Certificate.Replay\
      GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v26256/EN.Cert\
      ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 \
      v26951/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      4.maskMove536 v30384/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0004.maskMove568 v30848/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0004.maskMove600;v18270/EN.Certificate.ReplayGluingRows.Block07\
      4.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v18699/EN.Certificate.ReplayGlui\
      ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v19181/EN.Certific\
      ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v197\
      03/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
      skMove295 v19180/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0002.maskMove320 v19702/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0002.maskMove337 v20872/EN.Certificate.ReplayGluingRows.Block074.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v21013/EN.Certificate.ReplayGluingRo\
      ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v25714/EN.Certificate.\
      ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v25942/E\
      N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
      ve459 v26258/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0003.maskMove480 v26952/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0003.maskMove499 v26257/EN.Certificate.ReplayGluingRows.Block074.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v26950/EN.Certificate.ReplayGluingRows.B\
      lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v30383/EN.Certificate.Repl\
      ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v30847/EN.Ce\
      rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove60\
      1;v22205/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove241 v22781/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
      askMoves.Part0002.maskMove264 v22937/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
      b657caa4c1b7.MaskMoves.Part0002.maskMove281 v23304/EN.Certificate.ReplayGluingRows.Block\
      074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v25892/EN.Certificate.ReplayGl\
      uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v26803/EN.Certif\
      icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v3\
      0470/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
      maskMove373 v30955/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0003.maskMove407 v26298/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0003.maskMove435 v30549/EN.Certificate.ReplayGluingRows.Block074.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v27082/EN.Certificate.ReplayGluing\
      Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v31050/EN.Certificat\
      e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v30549\
      /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
      Move524 v36836/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0004.maskMove541 v36882/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0004.maskMove576 v37945/EN.Certificate.ReplayGluingRows.Block074.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove607;v22192/EN.Certificate.ReplayGluingRows\
      .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v22766/EN.Certificate.Re\
      playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v22926/EN.\
      Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
      281 v23291/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0002.maskMove298 v25868/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0002.maskMove323 v26776/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v30459/EN.Certificate.ReplayGluingRows.Blo\
      ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v30942/EN.Certificate.Replay\
      GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v26293/EN.Cert\
      ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 \
      v30532/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      3.maskMove462 v27065/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0003.maskMove484 v31031/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0003.maskMove502 v30532/EN.Certificate.ReplayGluingRows.Block07\
      4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v36819/EN.Certificate.ReplayGlui\
      ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v36866/EN.Certific\
      ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove577 v379\
      27/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
      skMove608"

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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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

end EN.Certificate.ReplayGluingRows.Block074.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block074.Rows024From000

open EN.Certificate.ReplayGluingRows.Block074
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v18253 v18679 v19144 v19661 v19144 v19661 v20858 v20996 v25696 v25\
    921 v26218 v26906 v26218 v26906 v30367 v30828;v18254 v18680 v19145 v19662 v19155 v19673 v2085\
    9 v20997 v25697 v25922 v26217 v26907 v26238 v26919 v30368 v30829;v18259 v18686 v19152 v19670 v\
    19158 v19677 v20864 v21003 v25703 v25929 v26226 v26915 v26241 v26924 v30373 v30835;v18260 v186\
    87 v19151 v19669 v19159 v19678 v20863 v21002 v25702 v25928 v26224 v26914 v26242 v26923 v30372 \
    v30834;v22184 v22757 v22919 v23283 v25877 v26786 v30459 v30942 v26285 v30522 v27055 v31020 v30\
    541 v36827 v36866 v37927;v22182 v22755 v22917 v23281 v25866 v26774 v30457 v30940 v26284 v3052\
    0 v27053 v31018 v30531 v36818 v36864 v37925"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v18253/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove236 v18679/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove260 v19144/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v19661/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v19144/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v19661/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v20858/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v20996/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v2\
    5696/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve431 v25921/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove458 v26218/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove480 v26906/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove499 v26218/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove520 v26906/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v30367/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v30828/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598;v18254/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v18680/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v19145/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v19662/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 \
    v19155/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move320 v19673/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove337 v20859/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove367 v20997/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove401 v25697/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove431 v25922/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v26217/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v26907/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v26238/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v26919/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v30368/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove567 v30829\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove59\
    9;v18259/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove236 v18686/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove260 v19152/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove278 v19670/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove295 v19158/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove320 v19677/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v20864/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v21003/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v25703/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v25929/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v26226/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v269\
    15/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    499 v26241/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove520 v26924/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove536 v30373/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove566 v30835/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove598;v18260/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove236 v18687/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v19151/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v19669/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v19159/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v19678/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v20863/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v2\
    1002/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve401 v25702/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove431 v25928/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove458 v26224/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove480 v26914/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove499 v26242/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v26923/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v30372/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove567 v30834/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove599;v22184/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v22757/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v22919/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 \
    v23283/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move298 v25877/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove323 v26786/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove340 v30459/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove373 v30942/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove407 v26285/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v30522/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v27055/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v31020/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v30541/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v36827/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v36866\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove57\
    6 v37927/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove607;v22182/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove241 v22755/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove264 v22917/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove281 v23281/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove298 v25866/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v26774/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v30457/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v30940/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v26284/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v30520/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v270\
    53/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    484 v31018/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove502 v30531/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove524 v36818/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove541 v36864/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove576 v37925/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove607"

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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18262 v18689 v19163 v19682 v19163 v19682 v20866 v21005 v25706 v2\
    5932 v26229 v26929 v26229 v26929 v30376 v30838;v18264 v18692 v19176 v19697 v19166 v19686 v2087\
    0 v21010 v25709 v25936 v26253 v26945 v26232 v26934 v30380 v30843;v18265 v18693 v19175 v19696 v\
    19167 v19687 v20869 v21009 v25708 v25935 v26251 v26944 v26233 v26933 v30379 v30842;v22199 v227\
    74 v22932 v23298 v25885 v26795 v30466 v30950 v26285 v30541 v27074 v31041 v30522 v36827 v36876 \
    v37938;v22191 v22765 v22925 v23290 v25867 v26775 v30458 v30941 v26284 v30531 v27064 v31030 v30\
    520 v36818 v36865 v37926"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18262/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove236 v18689/EN.Certificate.ReplayGluingRows.Block074.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove260 v19163/EN.Certificate.ReplayGluingRows.Block074.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v19682/EN.Certificate.ReplayGluingRows.Bl\
    ock074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v19163/EN.Certificate.ReplayGluin\
    gRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v19682/EN.Certificate.Rep\
    layGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v20866/EN.Certifi\
    cate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v21005/EN\
    .Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v\
    25706/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove431 v25932/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove458 v26229/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove480 v26929/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove499 v26229/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0004.maskMove520 v26929/EN.Certificate.ReplayGluingRows.Block074.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v30376/EN.Certificate.ReplayGluingRows.Block074\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v30838/EN.Certificate.ReplayGluingRows.\
    Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598;v18264/EN.Certificate.ReplayGlu\
    ingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v18692/EN.Certificate.R\
    eplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v19176/EN.Certi\
    ficate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v19697/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    5 v19166/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove320 v19686/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove337 v20870/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove368 v21010/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove402 v25709/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove432 v25936/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove459 v26253/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v26945/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v26232/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v26934/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v30380/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove568 v308\
    43/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    600;v18265/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove237 v18693/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove261 v19175/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove278 v19696/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove295 v19167/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove320 v19687/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v20869/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v21009/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v25708/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v25935/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove459 v26251/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v2\
    6944/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve499 v26233/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove520 v26933/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove536 v30379/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove568 v30842/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove600;v22199/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v22774/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v22932/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v23298/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v25885/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v26795/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v30466/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 \
    v30950/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move407 v26285/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove435 v30541/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove462 v27074/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove484 v31041/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove502 v30522/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v36827/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v36876/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove576 v37938/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove607;v22191/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v22765/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v22925\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    1 v23290/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove298 v25867/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove323 v26775/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove340 v30458/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove374 v30941/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove408 v26284/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v30531/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v27064/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v31030/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v30520/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v36818/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v368\
    65/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    577 v37926/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove608"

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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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

end EN.Certificate.ReplayGluingRows.Block074.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block074.Rows024From000

open EN.Certificate.ReplayGluingRows.Block074
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18273 v18705 v19191 v19719 v19191 v19719 v20881 v21025 v25723 v\
    25955 v26271 v26975 v26271 v26975 v30394 v30862;v18274 v18706 v19190 v19718 v19194 v19722 v208\
    79 v21023 v25720 v25952 v26269 v26974 v26275 v26971 v30391 v30859;v22206 v22783 v22938 v23306 \
    v25896 v26808 v30471 v30957 v26300 v30551 v27087 v31053 v30555 v36840 v36887 v37949;v22193 v22\
    768 v22927 v23293 v25872 v26781 v30462 v30946 v26295 v30534 v27070 v31034 v30538 v36823 v3687\
    4 v37934"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18273/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove236 v18705/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v19191/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v19719/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v19191/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v19719/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v20881/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v21025/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 \
    v25723/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move431 v25955/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove458 v26271/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove480 v26975/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove499 v26271/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove520 v26975/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v30394/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v30862/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598;v18274/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v18706/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v19190/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v19718\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    5 v19194/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove320 v19722/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove337 v20879/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove369 v21023/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove403 v25720/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove432 v25952/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove459 v26269/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v26974/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v26275/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v26971/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v30391/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v308\
    59/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    601;v22206/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove241 v22783/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove264 v22938/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove281 v23306/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove298 v25896/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove323 v26808/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v30471/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v30957/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v26300/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v30551/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v27087/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v3\
    1053/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve502 v30555/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove524 v36840/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove541 v36887/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove576 v37949/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove607;v22193/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v22768/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v22927/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v23293/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v25872/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v26781/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v30462/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 \
    v30946/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move408 v26295/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove435 v30534/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove462 v27070/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove484 v31034/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove502 v30538/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v36823/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v36874/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove577 v37934/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove608"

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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18276 v18708 v19193 v19721 v19193 v19721 v20878 v21022 v25719 \
    v25951 v26273 v26970 v26273 v26970 v30390 v30858;v22207 v22784 v22939 v23307 v25898 v26810 v30\
    472 v30958 v26302 v30552 v27088 v31054 v30552 v36839 v36886 v37948;v22194 v22769 v22928 v2329\
    4 v25874 v26783 v30463 v30947 v26297 v30535 v27071 v31035 v30535 v36822 v36873 v37933"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v18276/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove236 v18708/EN.Certificate.ReplayGluingRows.Block074.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v19193/EN.Certificate.ReplayGluingRows.Block074\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v19721/EN.Certificate.ReplayGluingRows.\
    Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v19193/EN.Certificate.ReplayGlu\
    ingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v19721/EN.Certificate.R\
    eplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v20878/EN.Certi\
    ficate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v21022/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove40\
    0 v25719/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove431 v25951/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove458 v26273/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove480 v26970/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove499 v26273/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove520 v26970/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v30390/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v30858/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598;v22207/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v22784/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v22939/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v233\
    07/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    298 v25898/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove323 v26810/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove340 v30472/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove373 v30958/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove407 v26302/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove435 v30552/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v27088/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 v31054/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v30552/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v36839/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v36886/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove576 v3\
    7948/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve607;v22194/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove241 v22769/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove264 v22928/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove281 v23294/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove298 v25874/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v26783/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v30463/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v30947/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v26297/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v30535/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v27071/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove484 \
    v31035/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move502 v30535/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove524 v36822/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove541 v36873/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove577 v37933/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove608"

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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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

end EN.Certificate.ReplayGluingRows.Block074.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block074.Rows032From000

open EN.Certificate.ReplayGluingRows.Block074
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24221 v26438 v26616 v28253 v26616 v28253 v35162 v35193 v2699\
    3 v36790 v30990 v37890 v30990 v37890 v38016 v43665;v24214 v26430 v26608 v28251 v26599 v28209 v\
    35151 v35182 v26985 v36781 v30984 v37883 v30977 v37875 v38012 v43660"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24221/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove242 v26438/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v26616/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v28253/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v26616/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v28253/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v35162/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v35193\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove40\
    9 v26993/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove437 v36790/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove463 v30990/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove485 v37890/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove503 v30990/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove525 v37890/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v38016/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove578 v43665/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove609;v24214/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v26430/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v26608/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v282\
    51/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    299 v26599/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove324 v28209/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove341 v35151/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove376 v35182/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove410 v26985/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove437 v36781/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464 v30984/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v37883/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v30977/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v37875/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v38012/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove579 v4\
    3660/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve610"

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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24213 v26429 v26598 v28208 v26598 v28208 v35148 v35179 v2698\
    4 v36780 v30976 v37874 v30976 v37874 v38011 v43659"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24213/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove242 v26429/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v26598/EN.Certificate.ReplayGluingRows.Block0\
    74.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v28208/EN.Certificate.ReplayGluingRow\
    s.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v26598/EN.Certificate.ReplayG\
    luingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v28208/EN.Certificate\
    .ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v35148/EN.Cer\
    tificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v3517\
    9/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove4\
    09 v26984/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.m\
    askMove437 v36780/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0003.maskMove463 v30976/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0003.maskMove485 v37874/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0003.maskMove503 v30976/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0004.maskMove525 v37874/EN.Certificate.ReplayGluingRows.Block074.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v38011/EN.Certificate.ReplayGluingRows.Bloc\
    k074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove578 v43659/EN.Certificate.ReplayGluingR\
    ows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove609"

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
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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

end EN.Certificate.ReplayGluingRows.Block074.Rows032From000
end
