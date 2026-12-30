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
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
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
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P062

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block093.Rows008From000

open EN.Certificate.ReplayGluingRows.Block093
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v18276 v18708 v19193 v19721 v19193 v19721 v20878 v21022 v25719 v25951 v26273 v2697\
    0 v26273 v26970 v30390 v30858;v09597 v09690 v10346 v10599;v18618 v18653 v20145 v20184 v18721 v\
    18766 v20481 v20529 v27293 v27319 v29103 v29169 v27313 v27355 v29379 v29457;v09557 v09697 v103\
    98 v10683;v18630 v18671 v20146 v20185 v18733 v18784 v20494 v20542 v27299 v27328 v29120 v29186 \
    v27328 v27364 v29396 v29474;v09590 v09683 v10332 v10557;v18616 v18646 v20144 v20183 v18719 v18\
    759 v20474 v20522 v27292 v27312 v29095 v29161 v27312 v27349 v29371 v29449;v18622 v18659 v2014\
    5 v20184 v18725 v18772 v20481 v20529 v27293 v27313 v29086 v29152 v27319 v27355 v29362 v29440;v\
    27413 v27493 v27431 v27593 v28476 v28707 v32640 v32772 v28452 v29722 v28507 v29788 v37046 v371\
    10 v37074 v37164;v27406 v27490 v27432 v27590 v28471 v28702 v32630 v32762 v28465 v29723 v28520 \
    v29789 v37050 v37114 v37078 v37168;v27414 v27494 v27434 v27594 v28456 v28687 v32612 v32744 v28\
    466 v29725 v28521 v29791 v37048 v37112 v37076 v37166;v27412 v27492 v27430 v27592 v28449 v2868\
    0 v32595 v32727 v28445 v29720 v28500 v29786 v37041 v37103 v37065 v37162;v28264 v28321 v31339 v\
    31688 v28542 v28785 v32861 v32977 v37211 v37276 v38891 v38983 v37267 v37412 v39465 v39647;v282\
    80 v28365 v31341 v31690 v28586 v28839 v32898 v33014 v37222 v37309 v38908 v39025 v37309 v37435 \
    v39507 v39689;v28275 v28360 v31321 v31663 v28581 v28834 v32891 v33007 v37219 v37302 v38901 v39\
    013 v37302 v37430 v39495 v39677;v28276 v28345 v31340 v31689 v28566 v28819 v32876 v32992 v3721\
    7 v37284 v38898 v38992 v37284 v37419 v39474 v39656;v28271 v28338 v31339 v31688 v28559 v28812 v\
    32861 v32977 v37211 v37267 v38882 v38973 v37276 v37412 v39444 v39626;v09730 v10269 v10571 v108\
    64;v18648 v18694 v20425 v20452 v18761 v18814 v20577 v20635 v27315 v27358 v29235 v29313 v27350 \
    v27385 v29535 v29626;v09689 v10268 v10697 v10916;v18673 v18706 v20426 v20453 v18786 v18826 v20\
    590 v20648 v27330 v27368 v29252 v29330 v27368 v27391 v29552 v29643;v09664 v10246 v10466 v10786"

/-- Consecutive entries of Row012From000Witnesses, part 0. -/
noncomputable def Row012From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;v18276/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.P\
    art0001.maskMove215 v18708/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove239 v19193/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove259 v19721/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove281 v19193/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v19721/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v20878/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v21022/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v25719/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v25951/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v2\
    6273/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve471 v26970/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove491 v26273/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove510 v26970/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove534 v30390/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove559 v30858/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove593;v09597/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38 v09690/EN.Certificate.ReplayGluingRows.Bl\
    ock093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v10346/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v10599/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202;v18618/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v18653/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v2\
    0145/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve260 v20184/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove282 v18721/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove303 v18766/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove324 v20481/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove347 v20529/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v27293/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v27319/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v29103/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v29169/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v27313/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove511 v27355/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 \
    v29379/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move562 v29457/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove596;v09557/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove37 v09697/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove52 v10398/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove123 v10683/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove202;v18630/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v18671/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v20146/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v20185/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v18733/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v18784/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 \
    v20494/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move347 v20542/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove384 v27299/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove423 v27328/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove451 v29120/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove472 v29186/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v27328/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v27364/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v29396/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v29474/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596;v09590/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38 v09683/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 \
    v10332/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move123 v10557/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove202;v18616/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove218 v18646/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove241 v20144/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove260 v20183/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v18719/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v18759/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v20474/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v20522/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v27292/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v27312\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove45\
    1 v29095/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove472 v29161/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove492 v27312/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove512 v27349/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove536 v29371/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove562 v29449/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596;v18622/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v18659/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v20145/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v20184/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v18725/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v187\
    72/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    324 v20481/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove348 v20529/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove385 v27293/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove424 v27313/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove450 v29086/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove472 v29152/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v27319/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v27355/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v29362/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v29440/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596;v27413/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v2\
    7493/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve242 v27431/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove263 v27593/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove284 v28476/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove305 v28707/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove325 v32640/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v32772/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v28452/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v29722/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v28507/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473 v29788/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v37046/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove516 \
    v37110/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move538 v37074/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove564 v37164/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove597;v27406/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove219 v27490/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove242 v27432/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v27590/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v28471/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v28702/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v32630/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v32762/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v28465\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove42\
    6 v29723/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove452 v28520/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove473 v29789/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove493 v37050/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove516 v37114/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove538 v37078/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v37168/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597;v27414/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v27494/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v27434/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v27594/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v284\
    56/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    305 v28687/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove325 v32612/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove349 v32744/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove386 v28466/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove426 v29725/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove452 v28521/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473 v29791/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v37048/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove516 v37112/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove538 v37076/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v37166/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597;v2\
    7412/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve220 v27492/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove242 v27430/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove263 v27592/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove284 v28449/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove305 v28680/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v32595/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v32727/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v28445/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v29720/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v28500/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473 v29786/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 \
    v37041/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move515 v37103/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove537 v37065/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove563 v37162/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove597;v28264/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove221 v28321/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v31339/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v31688/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v28542/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v28785/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v32861/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v32977\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove38\
    7 v37211/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove428 v37276/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove453 v38891/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove475 v38983/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove494 v37267/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove517 v37412/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 v39465/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v39647/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598"

/-- Consecutive entries of Row012From000Witnesses, part 1. -/
noncomputable def Row012From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28280/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v28365/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v31341/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v316\
    90/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    285 v28586/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove306 v28839/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove326 v32898/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove350 v33014/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove387 v37222/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove427 v37309/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v38908/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 v39025/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v37309/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v37435/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v39507/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v3\
    9689/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve598;v28275/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove222 v28360/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove243 v31321/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove264 v31663/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove285 v28581/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v28834/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v32891/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v33007/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v37219/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v37302/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v38901/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 \
    v39013/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move494 v37302/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove517 v37430/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove540 v39495/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove565 v39677/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove598;v28276/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v28345/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v31340/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v31689/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v28566/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v28819/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v32876\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove35\
    0 v32992/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove387 v37217/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove428 v37284/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove453 v38898/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove475 v38992/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove494 v37284/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v37419/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v39474/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v39656/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598;v28271/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v28338/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v313\
    39/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    265 v31688/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove286 v28559/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove306 v28812/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove326 v32861/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove351 v32977/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove388 v37211/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v37267/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v38882/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v38973/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v37276/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v37412/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v3\
    9444/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve565 v39626/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove598;v09730/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove40 v10269/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove56 v10571/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove124 v10864/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove203;v18648/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v18694/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v20425/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v20452/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v18761/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v18814/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v2\
    0577/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve352 v20635/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove389 v27315/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove431 v27358/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove454 v29235/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove476 v29313/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v27350/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove519 v27385/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v29535/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v29626/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove599;v09689/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39 v10268/EN\
    .Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v1\
    0697/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve124 v10916/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove204;v18673/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove223 v18706/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove245 v20426/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove266 v20453/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v18786/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v18826/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v20590/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v20648/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v27330/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v27368/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 \
    v29252/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move476 v29330/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove495 v27368/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove519 v27391/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove544 v29552/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove566 v29643/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove599;v09664/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40 v10246/EN.Certificate.ReplayGluingRows.\
    Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v10466/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v10786/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
    ";;;;;;;;;;;;;v01436 v02270;v05041 v05336 v07456 v07546;v01396 v02194;v05058 v05399 v07468 v075\
    58;v01359 v02141;v05010 v05259 v07430 v07520;v05059 v05364 v07461 v07551;v05473 v08330 v06379 \
    v08885;v05461 v08289 v06330 v08787;v05437 v08263 v06295 v08745;v05487 v08323 v06393 v08878;v06\
    349 v08827 v09163 v12118;v06370 v08897 v09150 v12130;v06321 v08792 v09138 v12077;v06244 v0870\
    1 v09120 v12053;v06391 v08876 v09175 v12123;v02714 v03018;v05578 v05777 v07806 v08006;v02763 v\
    03087;v05676 v05819 v07859 v08059;v02769 v02998"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;v01436/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove11 v02270/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove27;v05041/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove81 v05336/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove111 v07456/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v07546/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v01396/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v02194/EN.Certificate.ReplayG\
    luingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v05058/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v05399/EN.Certi\
    ficate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v07468/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove15\
    0 v07558/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove183;v01359/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove12 v02141/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove28;v05010/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove80 v05259/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove111 v07430/EN.Certificate.ReplayGluingRows.Block093.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v07520/EN.Certificate.ReplayGluingRows.Block093\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v05059/EN.Certificate.ReplayGluingRows.\
    Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v05364/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v07461/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153 v07551/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186;v05473/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v\
    08330/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove113 v06379/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove154 v08885/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove187;v05461/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove82 v08289/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove113 v06330/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove154 v08787/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v05437/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v08263/EN.Certificate.ReplayGluin\
    gRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v06295/EN.Certificate.Rep\
    layGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154 v08745/EN.Certifi\
    cate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v05487/EN\
    .Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v0\
    8323/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve112 v06393/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove154 v08878/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove187;v06349/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove84 v08827/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove114 v09163/EN.Certificate.ReplayGluingRows.Block093.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove156 v12118/EN.Certificate.ReplayGluingRows.Block093.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189;v06370/EN.Certificate.ReplayGluingRows.Bl\
    ock093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08897/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v09150/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155 v12130/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v06321/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08\
    792/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e114 v09138/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove155 v12077/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove188;v06244/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove84 v08701/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove114 v09120/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove156 v12053/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189;v06391/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08876/EN.Certificate.ReplayGluingR\
    ows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v09175/EN.Certificate.Repla\
    yGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158 v12123/EN.Certifica\
    te.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191;v02714/EN.C\
    ertificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v030\
    18/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    31;v05578/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove92 v05777/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove119 v07806/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove165 v08006/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove198;v02763/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove15 v03087/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v05676/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v05819/EN.Certificate.ReplayGluingRows.\
    Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v07859/EN.Certificate.ReplayGlu\
    ingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165 v08059/EN.Certificate.R\
    eplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198;v02769/EN.Certi\
    ficate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v02998/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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

end EN.Certificate.ReplayGluingRows.Block093.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block093.Rows008From000

open EN.Certificate.ReplayGluingRows.Block093
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v16868 v16889 v17066 v17097 v17066 v17097 v17523 v17538 v24642 v24669 v24783 v24\
    838 v24783 v24838 v25327 v25356;v05034 v05329 v07467 v07557;v16870 v16891 v17068 v17099 v1707\
    8 v17109 v17525 v17540 v24643 v24670 v24784 v24839 v24796 v24851 v25328 v25357;v05028 v05322 v\
    07431 v07521;v16863 v16884 v17065 v17096 v17060 v17091 v17519 v17534 v24632 v24659 v24781 v248\
    36 v24762 v24817 v25315 v25344;v16869 v16890 v17067 v17098 v17071 v17102 v17524 v17539 v24638 \
    v24665 v24782 v24837 v24777 v24832 v25323 v25352;v17984 v18103 v18039 v18184 v24640 v24667 v24\
    779 v24834 v18980 v20049 v19460 v20088 v26095 v28165 v26644 v28231;v17982 v18101 v18037 v1818\
    2 v24639 v24666 v24778 v24833 v18976 v20052 v19452 v20091 v26084 v28167 v26622 v28233;v17981 v\
    18100 v18036 v18181 v24631 v24658 v24775 v24830 v18972 v20051 v19447 v20090 v26077 v28166 v266\
    14 v28232;v17983 v18102 v18038 v18183 v24637 v24664 v24776 v24831 v18983 v20048 v19463 v20087 \
    v26099 v28163 v26640 v28229;v21810 v21879 v21939 v22009 v24769 v24824 v25321 v25350 v26101 v28\
    161 v26648 v28227 v30505 v34887 v35154 v35185;v21812 v21881 v21941 v22011 v24794 v24849 v2532\
    5 v25354 v26088 v28157 v26634 v28223 v30511 v34898 v35156 v35187;v21809 v21878 v21938 v22008 v\
    24793 v24848 v25324 v25353 v26082 v28160 v26621 v28226 v30501 v34900 v35158 v35189;v21808 v218\
    77 v21937 v22007 v24761 v24816 v25314 v25343 v26075 v28159 v26613 v28225 v30490 v34881 v35149 \
    v35180;v21811 v21880 v21940 v22010 v24776 v24831 v25322 v25351 v26097 v28156 v26639 v28222 v30\
    517 v34875 v35143 v35174;v06289 v06541 v07807 v08007;v16951 v16996 v17333 v17372 v17183 v1722\
    2 v17582 v17613 v24913 v24968 v25387 v25423 v25006 v25044 v25509 v25567;v06296 v06548 v07860 v\
    08060;v16965 v17010 v17335 v17374 v17195 v17234 v17590 v17621 v24926 v24981 v25389 v25425 v250\
    14 v25052 v25523 v25581;v06282 v06534 v07774 v07974"

/-- Consecutive entries of Row014From000Witnesses, part 0. -/
noncomputable def Row014From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;v16868/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves\
    .Part0001.maskMove224 v16889/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove246 v17066/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove268 v17097/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v17066/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v17097/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v17523/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v17538/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v24642/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v24669/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 \
    v24783/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move477 v24838/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove496 v24783/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove520 v24838/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove545 v25327/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove567 v25356/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove600;v05034/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42 v05329/EN.Certificate.ReplayGluingRows.\
    Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v07467/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v07557/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205;v16870/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v16891/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 \
    v17068/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move268 v17099/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove289 v17078/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove308 v17109/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove329 v17525/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove353 v17540/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v24643/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v24670/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v24784/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove477 v24839/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v24796/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v24851\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove54\
    5 v25328/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove567 v25357/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove600;v05028/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove41 v05322/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove57 v07431/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove126 v07521/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove206;v16863/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v16884/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v17065/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v17096/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v17060/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v17091\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    9 v17519/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove355 v17534/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove392 v24632/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove434 v24659/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove457 v24781/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove477 v24836/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v24762/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v24817/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove545 v25315/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v25344/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602;v16869/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v168\
    90/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    246 v17067/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove268 v17098/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove289 v17071/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove308 v17102/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove329 v17524/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove354 v17539/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v24638/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v24665/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457 v24782/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove477 v24837/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v24777/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v2\
    4832/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve545 v25323/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove570 v25352/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove603;v17984/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove227 v18103/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove248 v18039/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v18184/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v24640/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v24667/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v24779/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v24834/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v18980/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 \
    v20049/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move458 v19460/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove478 v20088/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove497 v26095/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove521 v28165/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove546 v26644/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v28231/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604;v17982/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v18101/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v18037/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v18182/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v24639\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    1 v24666/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove332 v24778/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove359 v24833/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove396 v18976/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove435 v20052/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove458 v19452/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v20091/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v26084/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v28167/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v26622/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v28233/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604;v179\
    81/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    227 v18100/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove248 v18036/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove270 v18181/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove291 v24631/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove310 v24658/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove331 v24775/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v24830/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v18972/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v20051/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v19447/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v20090/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v2\
    6077/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve521 v28166/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove546 v26614/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove571 v28232/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove604;v17983/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove227 v18102/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v18038/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v18183/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v24637/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v24664/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v24776/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v24831/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 \
    v18983/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move435 v20048/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove458 v19463/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove478 v20087/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove497 v26099/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove521 v28163/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v26640/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v28229/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604;v21810/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v21879/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v21939/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v22009\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    3 v24769/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove313 v24824/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove334 v25321/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove364 v25350/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove401 v26101/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove439 v28161/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v26648/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v28227/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v30505/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v34887/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v35154/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove576 v351\
    85/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    609;v21812/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove231 v21881/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove251 v21941/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove272 v22011/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove293 v24794/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove313 v24849/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v25325/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v25354/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v26088/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v28157/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v26634/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v2\
    8223/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve500 v30511/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove523 v34898/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove548 v35156/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove576 v35187/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove609"

/-- Consecutive entries of Row014From000Witnesses, part 1. -/
noncomputable def Row014From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v21809/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v21878/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v21938/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v22008/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v24793/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v24848/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v25324/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 \
    v25353/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move401 v26082/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove439 v28160/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove462 v26621/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove481 v28226/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove500 v30501/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v34900/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v35158/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove576 v35189/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove609;v21808/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v21877/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v21937\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    2 v22007/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove293 v24761/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove313 v24816/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove334 v25314/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove365 v25343/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove402 v26075/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v28159/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v26613/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v28225/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v30490/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v34881/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v351\
    49/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    577 v35180/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove610;v21811/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove231 v21880/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove251 v21940/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove272 v22010/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove293 v24776/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v24831/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v25322/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v25351/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v26097/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v28156/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v2\
    6639/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve481 v28222/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove500 v30517/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove523 v34875/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove548 v35143/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove577 v35174/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove610;v06289/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v06541/EN.Certificate.ReplayGluingRows.Bl\
    ock093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v07807/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v08007/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207;v16951/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v16996/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v1\
    7333/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve276 v17372/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove297 v17183/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove316 v17222/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove337 v17582/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove374 v17613/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v24913/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v24968/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v25387/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v25423/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v25006/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove530 v25044/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove555 \
    v25509/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move588 v25567/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove621;v06296/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove43 v06548/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove58 v07860/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove127 v08060/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove207;v16965/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v17010/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v17335/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v17374/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v17195/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v17234/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 \
    v17590/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move374 v17621/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove411 v24926/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove444 v24981/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove467 v25389/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove486 v25425/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v25014/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove530 v25052/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove555 v25523/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v25581/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove621;v06282/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v06534/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 \
    v07774/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move127 v07974/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove207"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
    ";;;;;;;;;;;;;;;v01378 v02159;v05047 v05392 v07473 v07563;v01317 v02078;v05004 v05252 v07436 v0\
    7526;v05053 v05357 v07467 v07557;v05456 v08294 v06316 v08801;v05451 v08277 v06302 v08766;v0542\
    3 v08242 v06267 v08724;v05462 v08287 v06323 v08794;v06307 v08771 v09137 v12076;v06314 v08799 v\
    09132 v12082;v06300 v08764 v09127 v12065;v06223 v08673 v09101 v12033;v06328 v08785 v09137 v120\
    76;v02693 v02997;v05571 v05770 v07820 v08020;v02729 v03073;v05669 v05813 v07865 v08065;v02747 \
    v03019"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v01378/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove11 v02159/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove27;v05047/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove80 v05392/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove111 v07473/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v07563/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v01317/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12 v02078/EN.Certificate.Repla\
    yGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v05004/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v05252/EN.Cer\
    tificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v0743\
    6/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    51 v07526/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove184;v05053/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove80 v05357/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove111 v07467/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove153 v07557/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove186;v05456/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v08294/EN.Certificate.ReplayGluingRows.Block0\
    93.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v06316/EN.Certificate.ReplayGluingRow\
    s.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154 v08801/EN.Certificate.ReplayG\
    luingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v05451/EN.Certificate\
    .ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v08277/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v06302\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove15\
    4 v08766/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove187;v05423/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove82 v08242/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove112 v06267/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove154 v08724/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove187;v05462/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v08287/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v06323/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154 v08794/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v06307/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08771/EN.Certi\
    ficate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v09137/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove15\
    6 v12076/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove189;v06314/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove84 v08799/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove114 v09132/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove156 v12082/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove189;v06300/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08764/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v09127/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156 v12065/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189;v06223/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08673/EN.Certi\
    ficate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v09101/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove15\
    6 v12033/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove189;v06328/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove84 v08785/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove114 v09137/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove158 v12076/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove191;v02693/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v02997/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v05571/EN.Certificate.ReplayGluingRows.\
    Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v05770/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v07820/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165 v08020/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198;v02729/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v\
    03073/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove31;v05669/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove92 v05813/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove119 v07865/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove165 v08065/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove198;v02747/EN.Certificate.ReplayGluingRows.Block093.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove15 v03019/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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

end EN.Certificate.ReplayGluingRows.Block093.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block093.Rows016From000

open EN.Certificate.ReplayGluingRows.Block093
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v16874 v16895 v17079 v17110 v17079 v17110 v17526 v17541 v24645 v24672 v24\
      798 v24853 v24798 v24853 v25330 v25359;v05022 v05378 v07437 v07527;v16865 v16886 v17075 \
      v17106 v17061 v17092 v17520 v17535 v24633 v24660 v24789 v24844 v24763 v24818 v25316 v253\
      45;v16873 v16894 v17078 v17109 v17072 v17103 v17525 v17540 v24639 v24666 v24793 v24848 v\
      24778 v24833 v25324 v25353;v17987 v18115 v18051 v18196 v24646 v24673 v24799 v24854 v1897\
      4 v20060 v19450 v20099 v26080 v28182 v26620 v28248;v17985 v18113 v18049 v18194 v24645 v2\
      4672 v24798 v24853 v18973 v20063 v19448 v20102 v26078 v28187 v26616 v28253;v17980 v1811\
      0 v18046 v18191 v24633 v24660 v24789 v24844 v18969 v20062 v19443 v20101 v26071 v28185 v2\
      6608 v28251;v17988 v18114 v18050 v18195 v24639 v24666 v24793 v24848 v18975 v20056 v1945\
      1 v20095 v26081 v28173 v26619 v28239;v21815 v21894 v21952 v22022 v24771 v24826 v25324 v2\
      5353 v26083 v28188 v26623 v28254 v30499 v34891 v35158 v35189;v21816 v21896 v21953 v2202\
      3 v24799 v24854 v25331 v25360 v26079 v28178 v26618 v28244 v30500 v34903 v35161 v35192;v2\
      1813 v21893 v21951 v22021 v24798 v24853 v25330 v25359 v26078 v28187 v26616 v28253 v3049\
      8 v34904 v35162 v35193;v21807 v21889 v21948 v22018 v24763 v24818 v25316 v25345 v26071 v2\
      8185 v26608 v28251 v30487 v34883 v35151 v35182;v21817 v21895 v21952 v22022 v24778 v2483\
      3 v25324 v25353 v26081 v28173 v26619 v28239 v30502 v34877 v35145 v35176;v06394 v06646 v0\
      7821 v08021;v16953 v16998 v17350 v17389 v17185 v17224 v17584 v17615 v24914 v24969 v2538\
      8 v25424 v25007 v25045 v25510 v25568;v06401 v06653 v07866 v08066;v16968 v17013 v17351 v1\
      7390 v17196 v17235 v17591 v17622 v24928 v24983 v25390 v25426 v25015 v25053 v25525 v25583\
      \x3bv06380 v06632 v07780 v07980"

/-- Consecutive entries of Row016From000Witnesses, part 0. -/
noncomputable def Row016From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;v16874/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMov\
    es.Part0001.maskMove224 v16895/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove246 v17079/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove268 v17110/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v17079/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v17110/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v17526/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v17541/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v24645/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v24672\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove45\
    6 v24798/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove477 v24853/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove496 v24798/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove520 v24853/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove545 v25330/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove567 v25359/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove600;v05022/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41 v05378/EN.Certificate.ReplayGluingRow\
    s.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v07437/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126 v07527/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206;v16865/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v16886\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove24\
    7 v17075/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove268 v17106/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove289 v17061/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove308 v17092/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove329 v17520/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove355 v17535/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v24633/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v24660/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457 v24789/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove477 v24844/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v24763/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v248\
    18/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    545 v25316/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove569 v25345/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove602;v16873/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove225 v16894/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove247 v17078/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove269 v17109/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v17072/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v17103/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v17525/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v17540/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v24639/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v2\
    4666/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve457 v24793/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove477 v24848/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove496 v24778/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove520 v24833/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove545 v25324/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v25353/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove603;v17987/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v18115/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v18051/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v18196/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v24646/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 \
    v24673/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move332 v24799/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove359 v24854/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove396 v18974/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove435 v20060/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove458 v19450/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v20099/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v26080/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v28182/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v26620/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v28248/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604;v17985\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove22\
    6 v18113/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove248 v18049/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove270 v18194/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove291 v24645/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove311 v24672/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove332 v24798/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v24853/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v18973/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v20063/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v19448/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v20102/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v260\
    78/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    521 v28187/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove546 v26616/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove571 v28253/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove604;v17980/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove226 v18110/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove248 v18046/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v18191/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v24633/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v24660/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v24789/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v24844/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v1\
    8969/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve435 v20062/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove458 v19443/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove478 v20101/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove497 v26071/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove521 v28185/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v26608/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v28251/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604;v17988/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v18114/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v18050/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v18195/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 \
    v24639/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move310 v24666/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove331 v24793/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove359 v24848/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove396 v18975/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove435 v20056/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v19451/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v20095/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v26081/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v28173/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v26619/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v28239\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove60\
    4;v21815/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove230 v21894/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove251 v21952/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove272 v22022/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove293 v24771/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove313 v24826/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v25324/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v25353/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v26083/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v28188/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v26623/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v282\
    54/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    500 v30499/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove523 v34891/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove548 v35158/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove577 v35189/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove610;v21816/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove230 v21896/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v21953/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v22023/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v24799/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v24854/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v25331/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v2\
    5360/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve401 v26079/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove439 v28178/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove462 v26618/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove481 v28244/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove500 v30500/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v34903/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v35161/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove576 v35192/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove609;v21813/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v21893/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v21951/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 \
    v22021/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move293 v24798/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove313 v24853/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove334 v25330/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove364 v25359/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove401 v26078/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v28187/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v26616/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v28253/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v30498/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v34904/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v35162\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove57\
    6 v35193/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove609"

/-- Consecutive entries of Row016From000Witnesses, part 1. -/
noncomputable def Row016From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v21807/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove230 v21889/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove251 v21948/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove272 v22018/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove293 v24763/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v24818/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v25316/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v25345/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v26071/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v28185/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v266\
    08/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    481 v28251/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove500 v30487/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove523 v34883/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove548 v35151/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove577 v35182/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove610;v21817/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v21895/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v21952/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v22022/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v24778/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v24833/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v2\
    5324/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve367 v25353/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove404 v26081/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove439 v28173/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove462 v26619/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove481 v28239/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v30502/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v34877/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v35145/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove577 v35176/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove610;v06394/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v06646/EN\
    .Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v0\
    7821/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve127 v08021/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove207;v16953/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove235 v16998/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove255 v17350/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove276 v17389/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v17185/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v17224/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v17584/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v17615/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v24914/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v24969/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 \
    v25388/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move487 v25424/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove506 v25007/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove530 v25045/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove555 v25510/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove588 v25568/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove621;v06401/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v06653/EN.Certificate.ReplayGluingRows.\
    Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v07866/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v08066/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207;v16968/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v17013/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 \
    v17351/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move276 v17390/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove297 v17196/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove316 v17235/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove337 v17591/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove374 v17622/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v24928/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v24983/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v25390/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove487 v25426/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v25015/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove530 v25053\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove55\
    5 v25525/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove588 v25583/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove621;v06380/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove43 v06632/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove58 v07780/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove127 v07980/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove207"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
    ";;;;;;;;;;;;;;;;;v01299 v02059;v04997 v05245 v07424 v07514;v05033 v05350 v07431 v07521;v0\
      5431 v08272 v06239 v08710;v05424 v08244 v06225 v08675;v05418 v08237 v06218 v08668;v0543\
      8 v08265 v06246 v08703;v06272 v08729 v09121 v12054;v06279 v08757 v09108 v12060;v06265 v0\
      8722 v09102 v12034;v06216 v08666 v09096 v12028;v06293 v08743 v09121 v12054;v02671 v02976\
      \x3bv05564 v05763 v07799 v07999;v02653 v03052;v05655 v05806 v07839 v08039;v02687 v02977"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v01299/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove11 v02059/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove27;v04997/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove80 v05245/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v07424/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v07514/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v05033/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v05350/EN.Certificate.Rep\
    layGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v07431/EN.Certifi\
    cate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152 v07521/EN\
    .Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185;v\
    05431/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove83 v08272/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove113 v06239/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove154 v08710/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove187;v05424/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove83 v08244/EN.Certificate.ReplayGluingRows.Block093.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove113 v06225/EN.Certificate.ReplayGluingRows.Block093.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154 v08675/EN.Certificate.ReplayGluingRows.Bl\
    ock093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v05418/EN.Certificate.ReplayGluin\
    gRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v08237/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v06218/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154 v08668/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v0\
    5438/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve83 v08265/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove113 v06246/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove154 v08703/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove187;v06272/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove84 v08729/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove114 v09121/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155 v12054/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v06279/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08757/EN.Certificate.Repla\
    yGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v09108/EN.Certifica\
    te.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155 v12060/EN.C\
    ertificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v06\
    265/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e84 v08722/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove114 v09102/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove155 v12034/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove188;v06216/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove84 v08666/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove114 v09096/EN.Certificate.ReplayGluingRows.Block093.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156 v12028/EN.Certificate.ReplayGluingRows.Bloc\
    k093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189;v06293/EN.Certificate.ReplayGluingR\
    ows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08743/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v09121/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157 v12054/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190;v026\
    71/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    15 v02976/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove31;v05564/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove92 v05763/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove119 v07799/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove165 v07999/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove198;v02653/EN.Certificate.ReplayGluingRows.Block093.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v03052/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v05655/EN.Certificate.ReplayGluingRows.\
    Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v05806/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v07839/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165 v08039/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198;v02687/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v\
    02977/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove32"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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

end EN.Certificate.ReplayGluingRows.Block093.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block093.Rows016From000

open EN.Certificate.ReplayGluingRows.Block093
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v16862 v16883 v17059 v17090 v17059 v17090 v17518 v17533 v24630 v24657 v2476\
    0 v24815 v24760 v24815 v25313 v25342;v16864 v16885 v17060 v17091 v17070 v17101 v17519 v17534 v\
    24631 v24658 v24761 v24816 v24775 v24830 v25314 v25343;v17978 v18090 v18026 v18163 v24634 v246\
    61 v24764 v24819 v18965 v20037 v19439 v20076 v26065 v28141 v26603 v28207;v17977 v18088 v18024 \
    v18161 v24633 v24660 v24763 v24818 v18964 v20039 v19437 v20078 v26063 v28143 v26599 v28209;v17\
    976 v18087 v18023 v18160 v24630 v24657 v24760 v24815 v18963 v20038 v19436 v20077 v26062 v2814\
    2 v26598 v28208;v17978 v18089 v18025 v18162 v24631 v24658 v24761 v24816 v18966 v20036 v19440 v\
    20075 v26066 v28139 v26602 v28205;v21804 v21864 v21932 v21995 v24768 v24823 v25314 v25343 v260\
    68 v28144 v26606 v28210 v30494 v34886 v35149 v35180;v21805 v21866 v21933 v21996 v24790 v24845 \
    v25317 v25346 v26064 v28140 v26601 v28206 v30495 v34894 v35150 v35181;v21803 v21863 v21931 v21\
    994 v24789 v24844 v25316 v25345 v26063 v28143 v26599 v28209 v30493 v34895 v35151 v35182;v2180\
    2 v21862 v21930 v21993 v24760 v24815 v25313 v25342 v26062 v28142 v26598 v28208 v30486 v34880 v\
    35148 v35179;v21805 v21865 v21932 v21995 v24775 v24830 v25314 v25343 v26066 v28139 v26602 v282\
    05 v30497 v34874 v35142 v35173;v06247 v06499 v07800 v08000;v16950 v16995 v17326 v17365 v17182 \
    v17221 v17581 v17612 v24911 v24966 v25377 v25413 v25005 v25043 v25507 v25565;v06254 v06506 v07\
    840 v08040;v16962 v17007 v17327 v17366 v17192 v17231 v17587 v17618 v24919 v24974 v25379 v2541\
    5 v25011 v25049 v25515 v25573;v06240 v06492 v07767 v07967"

/-- Consecutive entries of Row018From000Witnesses, part 0. -/
noncomputable def Row018From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v16862/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askM\
    oves.Part0001.maskMove224 v16883/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove246 v17059/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove268 v17090/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v17059/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v17090/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v17518/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v17533/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v24630/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v246\
    57/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    456 v24760/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove477 v24815/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove496 v24760/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove520 v24815/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove545 v25313/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove567 v25342/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove600;v16864/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v16885/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v17060/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v17091/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v17070/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v1\
    7101/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve329 v17519/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove356 v17534/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove393 v24631/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove433 v24658/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove456 v24761/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove477 v24816/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v24775/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v24830/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove545 v25314/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove568 v25343/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove601;v17978/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 \
    v18090/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move248 v18026/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove270 v18163/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove291 v24634/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove311 v24661/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove332 v24764/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v24819/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v18965/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v20037/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v19439/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v20076/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v26065\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove52\
    1 v28141/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove546 v26603/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove571 v28207/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove604;v17977/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove226 v18088/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove248 v18024/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v18161/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v24633/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v24660/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v24763/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v24818/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v189\
    64/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    435 v20039/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove458 v19437/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove478 v20078/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove497 v26063/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove521 v28143/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove546 v26599/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v28209/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604;v17976/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v18087/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v18023/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v18160/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v2\
    4630/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve311 v24657/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove332 v24760/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove359 v24815/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove396 v18963/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove435 v20038/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v19436/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v20077/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v26062/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v28142/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v26598/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v28208/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604;\
    v17978/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move227 v18089/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove248 v18025/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove270 v18162/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove291 v24631/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove311 v24658/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v24761/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v24816/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v18966/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v20036/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v19440/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v20075\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove49\
    7 v26066/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove521 v28139/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove546 v26602/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove571 v28205/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove604;v21804/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove231 v21864/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v21932/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v21995/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v24768/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v24823/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v25314/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v253\
    43/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    401 v26068/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove439 v28144/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove462 v26606/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove481 v28210/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove500 v30494/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove523 v34886/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v35149/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove576 v35180/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove609;v21805/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v21866/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v21933/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v2\
    1996/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve293 v24790/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove313 v24845/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove334 v25317/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove364 v25346/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove401 v26064/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v28140/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v26601/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v28206/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v30495/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v34894/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v35150/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove576 \
    v35181/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move609;v21803/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove230 v21863/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove251 v21931/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove272 v21994/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove293 v24789/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v24844/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v25316/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v25345/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v26063/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v28143/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v26599\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove48\
    1 v28209/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove500 v30493/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove523 v34895/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove548 v35151/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove576 v35182/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove609;v21802/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v21862/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v21930/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v21993/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v24760/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v24815/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v253\
    13/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    364 v25342/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove401 v26062/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove439 v28142/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove462 v26598/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove481 v28208/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove500 v30486/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v34880/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v35148/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove576 v35179/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove609"

/-- Consecutive entries of Row018From000Witnesses, part 1. -/
noncomputable def Row018From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v21805/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v21865/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v2\
    1932/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve273 v21995/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove294 v24775/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove313 v24830/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove334 v25314/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove366 v25343/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v26066/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v28139/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v26602/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v28205/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v30497/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v34874/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 \
    v35142/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move577 v35173/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove610;v06247/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove43 v06499/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove58 v07800/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove127 v08000/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove207;v16950/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v16995/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v17326/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v17365/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v17182/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v17221/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 \
    v17581/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move374 v17612/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove411 v24911/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove444 v24966/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove467 v25377/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove486 v25413/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v25005/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove530 v25043/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove555 v25507/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v25565/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove621;v06254/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v06506/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 \
    v07840/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move127 v08040/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove207;v16962/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove235 v17007/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove255 v17327/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove276 v17366/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v17192/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v17231/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v17587/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v17618/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v24919/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v24974\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove46\
    7 v25379/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove486 v25415/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove505 v25011/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove530 v25049/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove555 v25515/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove588 v25573/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove621;v06240/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v06492/EN.Certificate.ReplayGluingRow\
    s.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v07767/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v07967/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
    ";;;;;;;;;;;;;;;;;;;v16872 v16893 v17071 v17102 v17071 v17102 v17524 v17539 v24637 v24664 v2477\
    6 v24831 v24776 v24831 v25322 v25351;v17988 v18108 v18044 v18189 v24644 v24671 v24785 v24840 v\
    18981 v20050 v19461 v20089 v26093 v28158 v26643 v28224;v17986 v18106 v18042 v18187 v24643 v246\
    70 v24784 v24839 v18976 v20052 v19452 v20091 v26082 v28160 v26621 v28226;v17982 v18105 v18041 \
    v18186 v24632 v24659 v24781 v24836 v18972 v20051 v19447 v20090 v26075 v28159 v26613 v28225;v17\
    987 v18107 v18043 v18188 v24638 v24665 v24782 v24837 v18983 v20048 v19463 v20087 v26097 v2815\
    6 v26639 v28222;v21815 v21885 v21945 v22015 v24770 v24825 v25323 v25352 v26104 v28168 v26650 v\
    28234 v30508 v34888 v35155 v35186;v21817 v21887 v21946 v22016 v24797 v24852 v25329 v25358 v260\
    90 v28164 v26635 v28230 v30513 v34899 v35157 v35188;v21814 v21884 v21944 v22014 v24796 v24851 \
    v25328 v25357 v26084 v28167 v26622 v28233 v30501 v34900 v35158 v35189;v21809 v21883 v21943 v22\
    013 v24762 v24817 v25315 v25344 v26077 v28166 v26614 v28232 v30490 v34881 v35149 v35180;v2181\
    6 v21886 v21945 v22015 v24777 v24832 v25323 v25352 v26099 v28163 v26640 v28229 v30517 v34875 v\
    35143 v35174;v06324 v06576 v07814 v08014;v16952 v16997 v17339 v17378 v17184 v17223 v17583 v176\
    14 v24912 v24967 v25383 v25419 v25005 v25043 v25508 v25566;v06331 v06583 v07860 v08060;v16967 \
    v17012 v17340 v17379 v17195 v17234 v17590 v17621 v24923 v24978 v25385 v25421 v25012 v25050 v25\
    520 v25578;v06317 v06569 v07774 v07974"

/-- Consecutive entries of Row019From000Witnesses, part 0. -/
noncomputable def Row019From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v16872/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.\
    Mask\
    Moves.Part0001.maskMove224 v16893/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove246 v17071/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove269 v17102/EN.Certificate.ReplayGluingRows.Block093.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v17071/EN.Certificate.ReplayGluingRows.Bloc\
    k093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v17102/EN.Certificate.ReplayGluingR\
    ows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v17524/EN.Certificate.Repla\
    yGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v17539/EN.Certifica\
    te.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v24637/EN.C\
    ertificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v24\
    664/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e456 v24776/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove477 v24831/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove496 v24776/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0004.maskMove520 v24831/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0004.maskMove545 v25322/EN.Certificate.ReplayGluingRows.Block093.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0004.maskMove567 v25351/EN.Certificate.ReplayGluingRows.Block093.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove600;v17988/EN.Certificate.ReplayGluingRows.Bl\
    ock093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v18108/EN.Certificate.ReplayGluin\
    gRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v18044/EN.Certificate.Rep\
    layGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v18189/EN.Certifi\
    cate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v24644/EN\
    .Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v\
    24671/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove332 v24785/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove359 v24840/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove396 v18981/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove435 v20050/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove459 v19461/EN.Certificate.ReplayGluingRows.Block093.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v20089/EN.Certificate.ReplayGluingRows.Block093\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v26093/EN.Certificate.ReplayGluingRows.\
    Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v28158/EN.Certificate.ReplayGlu\
    ingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v26643/EN.Certificate.R\
    eplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v28224/EN.Certi\
    ficate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604;v17986/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove22\
    7 v18106/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove248 v18042/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove270 v18187/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove291 v24643/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove311 v24670/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove332 v24784/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v24839/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v18976/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v20052/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove459 v19452/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v20091/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v260\
    82/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    521 v28160/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove546 v26621/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove571 v28226/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove604;v17982/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove226 v18105/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove248 v18041/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v18186/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v24632/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v24659/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v24781/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v24836/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v1\
    8972/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve436 v20051/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove459 v19447/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove479 v20090/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove498 v26075/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove521 v28159/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v26613/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v28225/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604;v17987/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v18107/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v18043/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v18188/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 \
    v24638/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move310 v24665/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove331 v24782/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove359 v24837/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove396 v18983/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove436 v20048/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove459 v19463/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v20087/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v26097/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v28156/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v26639/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v28222\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove60\
    4;v21815/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove231 v21885/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove251 v21945/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove272 v22015/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove293 v24770/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove313 v24825/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v25323/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v25352/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v26104/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v28168/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v26650/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v282\
    34/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    500 v30508/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove523 v34888/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove548 v35155/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove578 v35186/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove611;v21817/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove231 v21887/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v21946/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v22016/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v24797/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v24852/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v25329/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v2\
    5358/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve401 v26090/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove439 v28164/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove462 v26635/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove481 v28230/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove500 v30513/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v34899/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v35157/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove578 v35188/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove611;v21814/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v21884/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v21944/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 \
    v22014/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move293 v24796/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove313 v24851/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove334 v25328/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove364 v25357/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove401 v26084/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v28167/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v26622/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v28233/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v30501/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v34900/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v35158\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove57\
    8 v35189/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove611;v21809/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove230 v21883/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove251 v21943/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove272 v22013/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove293 v24762/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v24817/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v25315/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v25344/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v26077/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v28166/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v266\
    14/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    481 v28232/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove500 v30490/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove524 v34881/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove549 v35149/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove579 v35180/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove612;v21816/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v21886/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v21945/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v22015/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v24777/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v24832/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v2\
    5323/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve367 v25352/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove404 v26099/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove439 v28163/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove462 v26640/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove481 v28229/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v30517/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v34875/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v35143/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove579 v35174/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove612;v06324/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v06576/EN\
    .Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v0\
    7814/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve127 v08014/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove207"

/-- Consecutive entries of Row019From000Witnesses, part 1. -/
noncomputable def Row019From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v16952/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove235 v16997/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove255 v17339/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove276 v17378/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v17184/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v17223/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v17583/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v17614/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v24912/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v24967/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 \
    v25383/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move486 v25419/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove505 v25005/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove529 v25043/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove554 v25508/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove588 v25566/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove621;v06331/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v06583/EN.Certificate.ReplayGluingRows.\
    Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v07860/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128 v08060/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208;v16967/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v17012/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 \
    v17340/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move276 v17379/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove297 v17195/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove317 v17234/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove338 v17590/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove375 v17621/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v24923/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v24978/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v25385/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v25421/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v25012/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove529 v25050\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove55\
    4 v25520/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove588 v25578/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove621;v06317/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove43 v06569/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove58 v07774/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove128 v07974/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove208"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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

end EN.Certificate.ReplayGluingRows.Block093.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block093.Rows016From000

open EN.Certificate.ReplayGluingRows.Block093
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v18212 v25633 v19046 v26023 v19046 v26023 v20822 v30321 v18629 v25862 v195\
    43 v26765 v19543 v26765 v20952 v30773;v18208 v25629 v19037 v26005 v19034 v26003 v20814 v30311 \
    v18622 v25850 v19528 v26743 v19525 v26741 v20941 v30759;v18203 v25623 v19031 v25998 v19021 v25\
    988 v20811 v30307 v18616 v25843 v19521 v26735 v19510 v26724 v20937 v30754;v18213 v25635 v1904\
    9 v26025 v19045 v26014 v20820 v30318 v18630 v25859 v19546 v26761 v19542 v26764 v20950 v30770;v\
    22168 v25763 v26092 v28171 v22741 v26573 v30514 v34876 v22907 v30441 v27011 v36815 v23270 v309\
    24 v31012 v37914;v22169 v25769 v26086 v28176 v22743 v26592 v30512 v34902 v22906 v30452 v27002 \
    v36809 v23272 v30935 v31010 v37923;v22161 v25757 v26080 v28182 v22728 v26566 v30500 v34903 v22\
    899 v30435 v26996 v36795 v23258 v30912 v30993 v37896;v22148 v25742 v26073 v28181 v22713 v2654\
    9 v30489 v34882 v22888 v30422 v26990 v36789 v23245 v30897 v30980 v37881;v22170 v25771 v26094 v\
    28183 v22742 v26588 v30507 v34890 v22908 v30442 v27007 v36803 v23271 v30925 v31005 v37905;v095\
    73 v09945 v09705 v10177;v18230 v18321 v24902 v24957 v18267 v18364 v25003 v25041 v20151 v20299 \
    v28563 v28816 v20190 v20347 v28629 v28894;v09591 v10029 v09743 v10215;v18248 v18339 v24929 v24\
    984 v18276 v18373 v25016 v25054 v20162 v20310 v28580 v28833 v20201 v20358 v28646 v28911;v0959\
    9 v09980 v09691 v10163"

/-- Consecutive entries of Row020From000Witnesses, part 0. -/
noncomputable def Row020From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v18212/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .Mas\
    kMoves.Part0001.maskMove229 v25633/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove249 v19046/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove271 v26023/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v19046/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v26023/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v20822/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v30321/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v18629/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v2\
    5862/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve461 v19543/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove480 v26765/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove499 v19543/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove522 v26765/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove547 v20952/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove572 v30773/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605;v18208/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v25629/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v19037/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v26005/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v19034/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 \
    v26003/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move333 v20814/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove360 v30311/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove397 v18622/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove438 v25850/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove461 v19528/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v26743/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v19525/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v26741/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v20941/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove572 v30759/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605;v18203\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove22\
    9 v25623/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove250 v19031/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove271 v25998/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove292 v19021/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove312 v25988/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove333 v20811/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v30307/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v18616/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v25843/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461 v19521/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v26735/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v195\
    10/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    522 v26724/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove547 v20937/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove574 v30754/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove607;v18213/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove229 v25635/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove250 v19049/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v26025/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v19045/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v26014/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v20820/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 v30318/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v1\
    8630/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve438 v25859/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove460 v19546/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove480 v26761/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove499 v19542/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove522 v26764/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v20950/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v30770/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove608;v22168/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v25763/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v26092/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v28171/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 \
    v22741/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move314 v26573/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove335 v30514/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove368 v34876/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove405 v22907/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove440 v30441/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove463 v27011/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove482 v36815/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v23270/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v30924/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v31012/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v37914\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove61\
    3;v22169/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove232 v25769/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove252 v26086/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove274 v28176/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove295 v22743/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove314 v26592/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v30512/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v34902/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v22906/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v30452/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463 v27002/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove482 v368\
    09/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    501 v23272/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove525 v30935/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove550 v31010/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove580 v37923/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove613;v22161/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove232 v25757/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v26080/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v28182/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v22728/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v26566/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v30500/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v3\
    4903/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve405 v22899/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove440 v30435/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove463 v26996/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove483 v36795/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove501 v23258/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v30912/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v30993/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v37896/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove613;v22148/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v25742/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v26073/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 \
    v28181/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move295 v22713/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove314 v26549/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove335 v30489/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove368 v34882/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove405 v22888/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v30422/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463 v26990/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v36789/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v23245/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v30897/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v30980\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove58\
    0 v37881/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove613;v22170/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove232 v25771/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove252 v26094/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove274 v28183/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove295 v22742/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v26588/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v30507/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v34890/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v22908/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v30442/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464 v270\
    07/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    483 v36803/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove502 v23271/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove525 v30925/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove551 v31005/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove581 v37905/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove614;v09573/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45 v09945/EN.Certificate.ReplayGluingRows.Bloc\
    k093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v09705/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v10177/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209;v18230/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v18321/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v249\
    02/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    277 v24957/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove298 v18267/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove318 v18364/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove339 v25003/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove376 v25041/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove413 v20151/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v20299/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v28563/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove488 v28816/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v20190/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v20347/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove556 v2\
    8629/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve589 v28894/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove622;v09591/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove44 v10029/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove59 v09743/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove129 v10215/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove209"

/-- Consecutive entries of Row020From000Witnesses, part 1. -/
noncomputable def Row020From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v18248/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v18339/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v24929/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v24984/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v18276/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v18373/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v2\
    5016/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve376 v25054/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove413 v20162/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove445 v20310/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove468 v28580/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove488 v28833/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v20201/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v20358/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove556 v28646/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v28911/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove622;v09599/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45 v09980/EN\
    .Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v0\
    9691/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve130 v10163/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove210"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
    ";;;;;;;;;;;;;;;;;;;;;v18207 v25628 v19032 v25999 v19032 v25999 v20812 v30309 v18620 v25847 v19\
    522 v26737 v19522 v26737 v20938 v30756;v18202 v25622 v19026 v25992 v19019 v25984 v20808 v3030\
    4 v18614 v25840 v19515 v26729 v19507 v26720 v20933 v30750;v18209 v25631 v19035 v26004 v19036 v\
    26001 v20813 v30310 v18623 v25849 v19526 v26740 v19527 v26742 v20940 v30758;v22163 v25756 v260\
    81 v28173 v22730 v26562 v30502 v34877 v22902 v30433 v26997 v36794 v23260 v30910 v30995 v37893;\
    v22164 v25758 v26079 v28178 v22732 v26567 v30500 v34903 v22901 v30437 v26994 v36792 v23261 v30\
    914 v30993 v37896;v22160 v25755 v26078 v28187 v22726 v26561 v30498 v34904 v22898 v30432 v2699\
    3 v36790 v23256 v30908 v30990 v37890;v22147 v25740 v26071 v28185 v22711 v26544 v30487 v34883 v\
    22887 v30419 v26985 v36781 v23243 v30893 v30977 v37875;v22165 v25760 v26083 v28188 v22731 v265\
    65 v30499 v34891 v22902 v30433 v26995 v36791 v23260 v30910 v30992 v37891;v09559 v09931 v09691 \
    v10163;v18228 v18319 v24901 v24956 v18265 v18362 v25002 v25040 v20154 v20302 v28565 v28818 v20\
    193 v20350 v28631 v28896;v09579 v10015 v09738 v10210;v18246 v18337 v24928 v24983 v18275 v1837\
    2 v25015 v25053 v20165 v20313 v28585 v28838 v20204 v20361 v28651 v28916;v09585 v09966 v09705 v\
    10177"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v18207/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove229 v25628/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove249 v19032/EN.Certificate.ReplayGluingRows.Block093.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove271 v25999/EN.Certificate.ReplayGluingRows.Block093.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v19032/EN.Certificate.ReplayGluingRows.Bl\
    ock093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v25999/EN.Certificate.ReplayGluin\
    gRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v20812/EN.Certificate.Rep\
    layGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v30309/EN.Certifi\
    cate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v18620/EN\
    .Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v\
    25847/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove461 v19522/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove480 v26737/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove499 v19522/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0004.maskMove522 v26737/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0004.maskMove547 v20938/EN.Certificate.ReplayGluingRows.Block093.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0004.maskMove572 v30756/EN.Certificate.ReplayGluingRows.Block093\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605;v18202/EN.Certificate.ReplayGluingRows.\
    Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v25622/EN.Certificate.ReplayGlu\
    ingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v19026/EN.Certificate.R\
    eplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v25992/EN.Certi\
    ficate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v19019/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    2 v25984/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove333 v20808/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove362 v30304/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove399 v18614/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove438 v25840/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove461 v19515/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v26729/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v19507/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v26720/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v20933/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 v30750/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove607;v182\
    09/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    228 v25631/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove250 v19035/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove271 v26004/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove292 v19036/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove312 v26001/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove333 v20813/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 v30310/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v18623/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v25849/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove460 v19526/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v26740/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v1\
    9527/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve522 v26742/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove547 v20940/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove575 v30758/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove608;v22163/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove232 v25756/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v26081/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v28173/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v22730/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v26562/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v30502/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v34877/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 \
    v22902/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move440 v30433/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove463 v26997/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove482 v36794/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove502 v23260/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove525 v30910/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v30995/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v37893/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove613;v22164/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v25758/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v26079/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v28178\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    5 v22732/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove314 v26567/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove335 v30500/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove369 v34903/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove406 v22901/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove440 v30437/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463 v26994/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove482 v36792/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v23261/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v30914/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v30993/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove581 v378\
    96/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    614;v22160/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove232 v25755/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove252 v26078/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove274 v28187/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove295 v22726/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove314 v26561/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v30498/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v34904/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v22898/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v30432/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463 v26993/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v3\
    6790/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve501 v23256/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove525 v30908/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove550 v30990/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove580 v37890/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove613;v22147/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v25740/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v26071/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v28185/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v22711/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v26544/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v30487/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 \
    v34883/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move405 v22887/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove440 v30419/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove463 v26985/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove483 v36781/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove502 v23243/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v30893/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v30977/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v37875/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove613;v22165/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v25760/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v26083\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    4 v28188/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove295 v22731/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove314 v26565/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove335 v30499/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove369 v34891/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove406 v22902/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v30433/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464 v26995/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v36791/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v23260/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v30910/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove551 v309\
    92/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    581 v37891/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove614;v09559/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove45 v09931/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove59 v09691/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove129 v10163/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove209;v18228/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v18319/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v24901/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v24956/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v18265/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v18362/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v250\
    02/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    376 v25040/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove413 v20154/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove445 v20302/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove468 v28565/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove488 v28818/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove507 v20193/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v20350/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove556 v28631/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v28896/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove622;v09579/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v10015/EN.C\
    ertificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v097\
    38/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    129 v10210/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove209;v18246/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove236 v18337/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove256 v24928/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove277 v24983/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove298 v18275/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v18372/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v25015/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v25053/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v20165/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v20313/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v2\
    8585/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve488 v28838/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove507 v20204/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove531 v20361/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove556 v28651/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove589 v28916/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove622;v09585/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v09966/EN.Certificate.ReplayGluingRows.Bl\
    ock093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v09705/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v10177/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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

end EN.Certificate.ReplayGluingRows.Block093.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block093.Rows016From000

open EN.Certificate.ReplayGluingRows.Block093
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v18201 v25621 v19018 v25983 v19018 v25983 v20807 v30303 v18613 v25839 v1\
    9506 v26719 v19506 v26719 v20932 v30749;v18204 v25627 v19022 v25989 v19030 v25994 v20810 v3030\
    6 v18617 v25842 v19511 v26723 v19520 v26734 v20936 v30753;v22157 v25749 v26066 v28139 v22723 v\
    26554 v30497 v34874 v22897 v30427 v26991 v36788 v23254 v30903 v30989 v37886;v22158 v25751 v260\
    64 v28140 v22725 v26559 v30495 v34894 v22896 v30431 v26986 v36783 v23255 v30907 v30987 v37889;\
    v22154 v25748 v26063 v28143 v22719 v26553 v30493 v34895 v22893 v30426 v26985 v36781 v23250 v30\
    901 v30984 v37883;v22146 v25739 v26062 v28142 v22710 v26543 v30486 v34880 v22886 v30418 v2698\
    4 v36780 v23242 v30892 v30976 v37874;v22159 v25753 v26068 v28144 v22724 v26557 v30494 v34886 v\
    22897 v30427 v26989 v36784 v23254 v30903 v30986 v37884;v09552 v09924 v09684 v10156;v18227 v183\
    18 v24898 v24953 v18264 v18361 v24999 v25037 v20153 v20301 v28564 v28817 v20192 v20349 v28630 \
    v28895;v09546 v09994 v09719 v10191;v18243 v18334 v24919 v24974 v18272 v18369 v25011 v25049 v20\
    164 v20312 v28583 v28836 v20203 v20360 v28649 v28914;v09558 v09959 v09698 v10170"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v18201/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove229 v25621/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove249 v19018/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v25983/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v19018/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v25983/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v20807/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v30303/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v18613/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 \
    v25839/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move461 v19506/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove480 v26719/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove499 v19506/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove522 v26719/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove547 v20932/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove572 v30749/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605;v18204/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v25627/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v19022/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v25989/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v19030\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    2 v25994/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove333 v20810/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove361 v30306/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove398 v18617/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove437 v25842/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove460 v19511/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v26723/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v19520/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v26734/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v20936/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove573 v30753/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove606;v221\
    57/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    232 v25749/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove252 v26066/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove274 v28139/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove295 v22723/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove314 v26554/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove335 v30497/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v34874/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v22897/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v30427/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463 v26991/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove482 v36788/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v2\
    3254/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve525 v30903/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove550 v30989/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove580 v37886/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove613;v22158/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove232 v25751/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v26064/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v28140/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v22725/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v26559/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v30495/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v34894/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 \
    v22896/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move440 v30431/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove463 v26986/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove482 v36783/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove501 v23255/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove525 v30907/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v30987/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove581 v37889/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove614;v22154/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v25748/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v26063/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v28143\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    5 v22719/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove314 v26553/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove335 v30493/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove368 v34895/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove405 v22893/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove440 v30426/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463 v26985/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove482 v36781/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v23250/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v30901/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v30984/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v378\
    83/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    613;v22146/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove232 v25739/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove252 v26062/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove274 v28142/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove295 v22710/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove314 v26543/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v30486/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v34880/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v22886/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v30418/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463 v26984/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v3\
    6780/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve501 v23242/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove525 v30892/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove550 v30976/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove580 v37874/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove613;v22159/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v25753/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v26068/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v28144/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v22724/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v26557/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v30494/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 \
    v34886/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move406 v22897/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove441 v30427/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove464 v26989/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove482 v36784/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove501 v23254/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v30903/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove551 v30986/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove581 v37884/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove614;v09552/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v09924/EN.Certi\
    ficate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v09684/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 \
    v10156/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move209;v18227/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove236 v18318/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove256 v24898/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove277 v24953/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove298 v18264/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v18361/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v24999/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v25037/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v20153/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v20301/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v28564\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove48\
    8 v28817/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove507 v20192/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove531 v20349/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove556 v28630/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove589 v28895/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove622;v09546/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v09994/EN.Certificate.ReplayGluingRows.Block0\
    93.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v09719/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v10191/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209;v18243/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v18334/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v24919\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    7 v24974/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove298 v18272/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove318 v18369/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove339 v25011/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove376 v25049/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove413 v20164/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v20312/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v28583/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove488 v28836/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v20203/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v20360/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove556 v286\
    49/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    589 v28914/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove622;v09558/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove44 v09959/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove59 v09698/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove130 v10170/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove210"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
    ";;;;;;;;;;;;;;;;;;;;;;;v18215 v25640 v19048 v26015 v19048 v26015 v20819 v30317 v18632 v25\
      858 v19545 v26760 v19545 v26760 v20949 v30769;v22172 v25767 v26099 v28163 v22745 v26575 \
      v30517 v34875 v22911 v30443 v27013 v36814 v23274 v30926 v31015 v37913;v22173 v25776 v260\
      90 v28164 v22747 v26595 v30513 v34899 v22910 v30454 v27004 v36807 v23275 v30937 v31011 v\
      37921;v22162 v25761 v26084 v28167 v22729 v26568 v30501 v34900 v22900 v30436 v26997 v3679\
      4 v23259 v30913 v30994 v37895;v22149 v25746 v26077 v28166 v22714 v26551 v30490 v34881 v2\
      2889 v30423 v26991 v36788 v23246 v30898 v30981 v37880;v22174 v25781 v26104 v28168 v2274\
      6 v26590 v30508 v34888 v22911 v30443 v27008 v36802 v23274 v30926 v31006 v37904;v09566 v0\
      9938 v09698 v10170;v18229 v18320 v24899 v24954 v18266 v18363 v25000 v25038 v20150 v2029\
      8 v28561 v28814 v20189 v20346 v28627 v28892;v09598 v10022 v09731 v10203;v18247 v18338 v2\
      4923 v24978 v18274 v18371 v25012 v25050 v20158 v20306 v28571 v28824 v20197 v20354 v2863\
      7 v28902;v09592 v09973 v09684 v10156"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v18215/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove229 v25640/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove249 v19048/EN.Certificate.ReplayGluingRows.Block093.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v26015/EN.Certificate.ReplayGluingRows.Block093\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v19048/EN.Certificate.ReplayGluingRows.\
    Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v26015/EN.Certificate.ReplayGlu\
    ingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v20819/EN.Certificate.R\
    eplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v30317/EN.Certi\
    ficate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v18632/\
    EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove43\
    8 v25858/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove461 v19545/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove480 v26760/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove499 v19545/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove522 v26760/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove547 v20949/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove572 v30769/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605;v22172/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v25767/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v26099/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v28163/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v227\
    45/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    314 v26575/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove335 v30517/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove368 v34875/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove405 v22911/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove440 v30443/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove463 v27013/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v36814/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v23274/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v30926/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v31015/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v37913/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove613;v2\
    2173/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve232 v25776/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove252 v26090/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove274 v28164/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove295 v22747/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove314 v26595/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v30513/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v34899/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v22910/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v30454/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463 v27004/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove482 v36807/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 \
    v23275/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move525 v30937/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove550 v31011/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove581 v37921/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove613;v22162/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove232 v25761/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v26084/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v28167/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v22729/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v26568/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v30501/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v34900\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove40\
    5 v22900/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove440 v30436/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove463 v26997/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove483 v36794/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove501 v23259/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove525 v30913/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v30994/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v37895/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove613;v22149/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v25746/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v26077/EN.Ce\
    rtificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v281\
    66/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    295 v22714/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove314 v26551/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove335 v30490/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove368 v34881/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove405 v22889/EN.Certificate.ReplayGluingRows.Block093.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove440 v30423/EN.Certificate.ReplayGluingRows.Block093.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463 v26991/EN.Certificate.ReplayGluingRows.Blo\
    ck093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v36788/EN.Certificate.ReplayGluing\
    Rows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v23246/EN.Certificate.Repl\
    ayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v30898/EN.Certific\
    ate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v30981/EN.\
    Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v3\
    7880/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve613;v22174/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove232 v25781/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove252 v26104/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove274 v28168/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove295 v22746/EN.Certificate.ReplayGluingRows.Block093.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v26590/EN.Certificate.ReplayGluingRows.Block093.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v30508/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v34888/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v22911/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v30443/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464 v27008/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 \
    v36802/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move502 v23274/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove526 v30926/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove551 v31006/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove581 v37904/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove614;v09566/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove45 v09938/EN.Certificate.ReplayGluingRows.Block093\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v09698/EN.Certificate.ReplayGluingRows.B\
    lock093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v10170/EN.Certificate.ReplayGlui\
    ngRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209;v18229/EN.Certificate.Re\
    playGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v18320/EN.Certif\
    icate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v24899/E\
    N.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 \
    v24954/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move298 v18266/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove318 v18363/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove339 v25000/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove376 v25038/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove413 v20150/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v20298/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v28561/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove488 v28814/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v20189/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v20346/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove556 v28627\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove58\
    9 v28892/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove622;v09598/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove44 v10022/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove59 v09731/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove130 v10203/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove210;v18247/EN.Certificate.ReplayGluingRows.Block093.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v18338/EN.Certificate.ReplayGluingRows.Block09\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v24923/EN.Certificate.ReplayGluingRows\
    .Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v24978/EN.Certificate.ReplayGl\
    uingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v18274/EN.Certificate.\
    ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v18371/EN.Cert\
    ificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v25012\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove37\
    7 v25050/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove414 v20158/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove445 v20306/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove468 v28571/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove488 v28824/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove507 v20197/EN.Certificate.ReplayGluingRows.Block093.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v20354/EN.Certificate.ReplayGluingRows.Block\
    093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove556 v28637/EN.Certificate.ReplayGluingRo\
    ws.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v28902/EN.Certificate.Replay\
    GluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove622;v09592/EN.Certificat\
    e.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45 v09973/EN.Cer\
    tificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v09684\
    /EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove13\
    0 v10156/EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove210"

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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block093.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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

end EN.Certificate.ReplayGluingRows.Block093.Rows016From000
end
