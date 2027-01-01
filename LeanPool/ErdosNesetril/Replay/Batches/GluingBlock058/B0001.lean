/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block038.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000



public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P071

public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block058.Rows008From000

open EN.Certificate.ReplayGluingRows.Block058
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v21099 v21123 v21178 v21213 v21178 v21213 v21395 v21412 v33324 v33362 v33551 v3362\
    9 v33551 v33629 v34411 v34449;v21098 v21118 v21177 v21212 v21176 v21208 v21391 v21408 v33310 v\
    33348 v33549 v33627 v33534 v33612 v34398 v34436;v28445 v28555 v28676 v28808 v33326 v33364 v335\
    53 v33631 v34950 v35263 v34992 v35314 v39152 v39230 v39308 v39399;v28449 v28559 v28680 v28812 \
    v33328 v33366 v33555 v33633 v34942 v35262 v34984 v35313 v39150 v39228 v39306 v39397;v28444 v28\
    554 v28675 v28807 v33325 v33363 v33552 v33630 v34930 v35260 v34972 v35311 v39148 v39226 v3930\
    4 v39395;v28448 v28558 v28679 v28811 v33324 v33362 v33551 v33629 v34951 v35264 v34993 v35315 v\
    39147 v39225 v39303 v39394;v28447 v28557 v28678 v28810 v33310 v33348 v33549 v33627 v34936 v352\
    61 v34978 v35312 v39145 v39223 v39301 v39392;v20150 v20425 v20475 v20571 v21120 v21164 v21286 \
    v21332 v29097 v29229 v29373 v29529 v31743 v31809 v31910 v31964;v20138 v20418 v20473 v20569 v21\
    105 v21141 v21284 v21328 v29094 v29226 v29370 v29526 v31740 v31803 v31908 v31960;v20144 v2042\
    4 v20474 v20570 v21125 v21166 v21285 v21331 v29095 v29227 v29371 v29527 v31742 v31808 v31909 v\
    31963;v20157 v20427 v20477 v20573 v21121 v21154 v21288 v21330 v29099 v29231 v29375 v29531 v317\
    46 v31806 v31912 v31962;v20158 v20426 v20476 v20572 v21126 v21151 v21287 v21329 v29098 v29230 \
    v29374 v29530 v31745 v31805 v31911 v31961;v32131 v32223 v32335 v32431 v33107 v35034 v35461 v35\
    485 v33327 v39172 v39151 v40937 v33572 v39328 v40401 v41535;v32135 v32227 v32339 v32435 v3309\
    3 v35026 v35460 v35484 v33313 v39159 v39142 v40935 v33561 v39315 v40397 v41525;v32133 v32225 v\
    32337 v32433 v33111 v35014 v35458 v35482 v33331 v39177 v39187 v40936 v33576 v39333 v40410 v415\
    31;v32136 v32228 v32340 v32436 v33114 v35035 v35462 v35486 v33331 v39187 v39177 v40936 v33579 \
    v39343 v40404 v41533;v32134 v32226 v32338 v32434 v33117 v35020 v35459 v35483 v33334 v39184 v39\
    184 v40934 v33582 v39340 v40408 v41507;v23651 v23700 v23780 v23848 v32592 v32724 v32858 v3297\
    4 v33310 v33534 v33390 v33690 v39138 v39294 v39463 v39645;v23650 v23699 v23779 v23847 v32590 v\
    32722 v32856 v32972 v33308 v33532 v33388 v33688 v39136 v39292 v39461 v39643;v23652 v23701 v237\
    81 v23849 v32593 v32725 v32859 v32975 v33314 v33538 v33394 v33694 v39141 v39297 v39466 v39648;\
    v23654 v23703 v23783 v23851 v32596 v32728 v32862 v32978 v33312 v33536 v33392 v33692 v39143 v39\
    299 v39468 v39650;v23653 v23702 v23782 v23850 v32594 v32726 v32860 v32976 v33311 v33535 v3339\
    1 v33691 v39139 v39295 v39464 v39646"

/-- Consecutive entries of Row012From000Witnesses, part 0. -/
noncomputable def Row012From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;v21099/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.P\
    art0001.maskMove179 v21123/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove213 v21178/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove241 v21213/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove273 v21178/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v21213/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v21395/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v21412/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v33324/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v33362/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v3\
    3551/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve509 v33629/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove531 v33551/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove557 v33629/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove577 v34411/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove600 v34449/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove648;v21098/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182 v21118/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v21177/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v21212/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v21176/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v21208/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 \
    v21391/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move349 v21408/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove403 v33310/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove454 v33348/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove484 v33549/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove509 v33627/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 v33534/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove557 v33612/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove577 v34398/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove603 v34436/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove651;v28445/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183 v28555\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove21\
    5 v28676/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove245 v28808/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove275 v33326/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove308 v33364/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove329 v33553/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove353 v33631/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v34950/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v35263/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v34992/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v35314/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v39152/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v392\
    30/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    578 v39308/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove604 v39399/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove652;v28449/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove183 v28559/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove215 v28680/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove245 v28812/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v33328/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v33366/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v33555/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v33633/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v34942/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v3\
    5262/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve485 v34984/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove510 v35313/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove532 v39150/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove558 v39228/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove578 v39306/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove604 v39397/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove652;v28444/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183 v28554/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v28675/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28807/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v33325/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 \
    v33363/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move329 v33552/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove353 v33630/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove407 v34930/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove455 v35260/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove485 v34972/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v35311/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v39148/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v39226/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove578 v39304/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604 v39395/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove652;v28448\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove18\
    3 v28558/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove215 v28679/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove245 v28811/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove275 v33324/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove308 v33362/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove329 v33551/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v33629/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v34951/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v35264/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v34993/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v35315/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v391\
    47/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    558 v39225/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove578 v39303/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove604 v39394/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove652;v28447/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove183 v28557/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove215 v28678/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28810/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v33310/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v33348/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v33549/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v33627/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v3\
    4936/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve455 v35261/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove485 v34978/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove510 v35312/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove532 v39145/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove558 v39223/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove578 v39301/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604 v39392/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove652;v20150/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188 v20425/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v20475/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v20571/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 \
    v21120/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move312 v21164/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove332 v21286/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove363 v21332/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove416 v29097/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove461 v29229/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v29373/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 v29529/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v31743/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v31809/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove581 v31910/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove614 v31964\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove66\
    1;v20138/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove188 v20418/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove220 v20473/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove248 v20569/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove278 v21105/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove312 v21141/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v21284/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 v21328/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v29094/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461 v29226/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v29370/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 v295\
    26/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    536 v31740/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove562 v31803/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove581 v31908/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove614 v31960/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove661;v20144/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove188 v20424/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v20474/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v20570/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v21125/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v21166/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v21285/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v2\
    1331/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve417 v29095/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove461 v29227/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove491 v29371/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove514 v29527/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove536 v31742/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v31808/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove581 v31909/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove615 v31963/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove662"

/-- Consecutive entries of Row012From000Witnesses, part 1. -/
noncomputable def Row012From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v20157/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188 v20427/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v20477/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 \
    v20573/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move278 v21121/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove311 v21154/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove332 v21288/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove363 v21330/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove416 v29099/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove461 v29231/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v29375/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 v29531/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v31746/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v31806/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove581 v31912\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove61\
    4 v31962/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove661;v20158/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove188 v20426/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove221 v20476/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove248 v20572/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove278 v21126/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v21151/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v21287/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v21329/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v29098/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461 v29230/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v293\
    74/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    514 v29530/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove536 v31745/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove562 v31805/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove581 v31911/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove615 v31961/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove662;v32131/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195 v32223/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v32335/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v32431/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v33107/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v35034/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v3\
    5461/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve370 v35485/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove423 v33327/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove465 v39172/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove495 v39151/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove518 v40937/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v33572/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v39328/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584 v40401/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove621 v41535/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove669;v32135/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v32227/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 \
    v32339/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move252 v32435/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove282 v33093/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove316 v35026/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove336 v35460/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove370 v35484/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v33313/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465 v39159/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v39142/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v40935/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove543 v33561/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v39315\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove58\
    4 v40397/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove622 v41525/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove670;v32133/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove195 v32225/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove228 v32337/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove252 v32433/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v33111/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v35014/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v35458/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v35482/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v33331/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v391\
    77/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    495 v39187/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove518 v40936/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove543 v33576/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove565 v39333/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove584 v40410/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove621 v41531/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove669;v32136/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195 v32228/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v32340/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v32436/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v33114/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v3\
    5035/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve336 v35462/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove370 v35486/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove423 v33331/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove465 v39187/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove495 v39177/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v40936/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v33579/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v39343/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584 v40404/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove621 v41533/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove669;v32134/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195 \
    v32226/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move228 v32338/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove252 v32434/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove282 v33117/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove316 v35020/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove336 v35459/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v35483/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v33334/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465 v39184/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v39184/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v40934/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove543 v33582\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove56\
    5 v39340/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove584 v40408/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove622 v41507/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove670;v23651/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove201 v23700/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove231 v23780/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v23848/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v32592/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v32724/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v32858/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v32974/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v333\
    10/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    473 v33534/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove499 v33390/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove522 v33690/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove547 v39138/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove568 v39294/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove589 v39463/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove625 v39645/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove674;v23650/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v23699/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v23779/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v23847/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v3\
    2590/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve320 v32722/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove340 v32856/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove380 v32972/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove433 v33308/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove473 v33532/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v33388/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v33688/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v39136/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove568 v39292/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39461/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove625 v39643/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove674;\
    v23652/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move201 v23701/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove231 v23781/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove260 v23849/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove290 v32593/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove320 v32725/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v32859/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v32975/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v33314/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473 v33538/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v33394/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v33694\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove54\
    7 v39141/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove568 v39297/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove589 v39466/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove625 v39648/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove674"

/-- Consecutive entries of Row012From000Witnesses, part 2. -/
noncomputable def Row012From000WitnessesChunk2 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v23654/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove201 v23703/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v23783/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v23851/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v32596/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v32728/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v32862/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v329\
    78/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    433 v33312/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove473 v33536/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove499 v33392/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove522 v33692/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove547 v39143/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove568 v39299/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39468/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove625 v39650/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove674;v23653/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v23702/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v23782/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v2\
    3850/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve290 v32594/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove320 v32726/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove340 v32860/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove380 v32976/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove433 v33311/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove473 v33535/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v33391/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v33691/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v39139/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove568 v39295/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39464/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove625 \
    v39646/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move674"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
    ";;;;;;;;;;;;;v21097 v21117 v21175 v21207 v21175 v21207 v21390 v21407 v33308 v33346 v3353\
      2 v33610 v33532 v33610 v34396 v34434;v28452 v28562 v28683 v28815 v33320 v33358 v33545 v3\
      3623 v34955 v35272 v34997 v35323 v39133 v39211 v39289 v39380;v28456 v28566 v28687 v2881\
      9 v33322 v33360 v33547 v33625 v34944 v35270 v34986 v35321 v39131 v39209 v39287 v39378;v2\
      8451 v28561 v28682 v28814 v33319 v33357 v33544 v33622 v34931 v35267 v34973 v35318 v3912\
      9 v39207 v39285 v39376;v28455 v28565 v28686 v28818 v33318 v33356 v33543 v33621 v34956 v3\
      5273 v34998 v35324 v39128 v39206 v39284 v39375;v28454 v28564 v28685 v28817 v33309 v3334\
      7 v33541 v33619 v34937 v35268 v34979 v35319 v39126 v39204 v39282 v39373;v20152 v20431 v2\
      0483 v20579 v21119 v21159 v21281 v21319 v29088 v29220 v29364 v29520 v31736 v31790 v3190\
      4 v31949;v20139 v20419 v20480 v20576 v21104 v21139 v21278 v21313 v29085 v29217 v29361 v2\
      9517 v31733 v31784 v31901 v31943;v20145 v20425 v20481 v20577 v21124 v21160 v21280 v2131\
      8 v29086 v29218 v29362 v29518 v31735 v31789 v31903 v31948;v20161 v20433 v20485 v20581 v2\
      1119 v21152 v21281 v21316 v29090 v29222 v29366 v29522 v31736 v31787 v31904 v31946;v2016\
      2 v20432 v20484 v20580 v21124 v21149 v21280 v21315 v29089 v29221 v29365 v29521 v31735 v3\
      1786 v31903 v31945;v32143 v32238 v32349 v32445 v33098 v35039 v35468 v35492 v33318 v3912\
      8 v39146 v40932 v33543 v39284 v40378 v41521;v32131 v32242 v32352 v32448 v33089 v35028 v3\
      5466 v35490 v33309 v39126 v39137 v40927 v33541 v39282 v40377 v41516;v32145 v32240 v3235\
      1 v32447 v33099 v35015 v35460 v35484 v33319 v39129 v39167 v40928 v33544 v39285 v40383 v4\
      1517;v32147 v32243 v32353 v32449 v33100 v35040 v35469 v35493 v33320 v39133 v39163 v4093\
      0 v33545 v39289 v40379 v41519;v32146 v32241 v32351 v32447 v33102 v35021 v35460 v35484 v3\
      3322 v39131 v39165 v40926 v33547 v39287 v40381 v41505;v23658 v23708 v23788 v23856 v3260\
      1 v32733 v32867 v32983 v33318 v33543 v33399 v33699 v39128 v39284 v39453 v39635;v23651 v2\
      3706 v23786 v23854 v32599 v32731 v32865 v32981 v33309 v33541 v33397 v33697 v39126 v3928\
      2 v39451 v39633;v23659 v23709 v23789 v23857 v32602 v32734 v32868 v32984 v33322 v33547 v3\
      3403 v33703 v39131 v39287 v39456 v39638;v23661 v23711 v23790 v23858 v32605 v32737 v3287\
      0 v32986 v33320 v33545 v33401 v33701 v39133 v39289 v39458 v39640;v23660 v23710 v23789 v2\
      3857 v32603 v32735 v32868 v32984 v33319 v33544 v33400 v33700 v39129 v39285 v39454 v39636"

/-- Consecutive entries of Row013From000Witnesses, part 0. -/
noncomputable def Row013From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;v21097/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMo\
    ves.\
    Part0001.maskMove181 v21117/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove213 v21175/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove244 v21207/EN.Certificate.ReplayGluingRows.Block058.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove274 v21175/EN.Certificate.ReplayGluingRows.Block058.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v21207/EN.Certificate.ReplayGluingRows.Bl\
    ock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v21390/EN.Certificate.ReplayGluin\
    gRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v21407/EN.Certificate.Rep\
    layGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v33308/EN.Certifi\
    cate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v33346/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v\
    33532/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove509 v33610/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    04.maskMove531 v33532/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0004.maskMove557 v33610/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0004.maskMove577 v34396/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0004.maskMove600 v34434/EN.Certificate.ReplayGluingRows.Block058.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0005.maskMove648;v28452/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183 v28562/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v28683/EN.Certificate.ReplayGlu\
    ingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28815/EN.Certificate.R\
    eplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v33320/EN.Certi\
    ficate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v33358/\
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    9 v33545/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove353 v33623/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove407 v34955/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove456 v35272/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove486 v34997/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove511 v35323/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove533 v39133/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v39211/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove578 v39289/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604 v39380/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove652;v28456/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183 v285\
    66/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    215 v28687/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove245 v28819/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove275 v33322/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove308 v33360/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove329 v33547/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove353 v33625/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v34944/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v35270/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v34986/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v35321/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove533 v39131/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v3\
    9209/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve578 v39287/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove604 v39378/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove652;v28451/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove183 v28561/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove215 v28682/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28814/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v33319/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v33357/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v33544/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v33622/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v34931/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 \
    v35267/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move486 v34973/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove511 v35318/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove533 v39129/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove558 v39207/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove578 v39285/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove604 v39376/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove652;v28455/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183 v28565/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v28686/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28818/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v33318\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    8 v33356/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove329 v33543/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove353 v33621/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove407 v34956/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove456 v35273/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove486 v34998/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove511 v35324/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove533 v39128/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove558 v39206/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove578 v39284/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604 v39375/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove652;v284\
    54/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    183 v28564/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove215 v28685/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove245 v28817/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove275 v33309/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove307 v33347/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove328 v33541/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v33619/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v34937/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v35268/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v34979/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove511 v35319/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove533 v3\
    9126/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve558 v39204/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove578 v39282/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove604 v39373/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove652;v20152/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove188 v20431/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v20483/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v20579/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v21119/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v21159/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v21281/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 v21319/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 \
    v29088/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move461 v29220/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove491 v29364/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove514 v29520/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove536 v31736/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove562 v31790/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove581 v31904/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove614 v31949/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove661;v20139/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v20419/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v20480/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v20576\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    9 v21104/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove312 v21139/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove332 v21278/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove363 v21313/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove416 v29085/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove461 v29217/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v29361/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 v29517/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v31733/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove562 v31784/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove581 v31901/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove614 v319\
    43/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    661;v20145/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove189 v20425/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove222 v20481/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove249 v20577/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove279 v21124/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove312 v21160/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v21280/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 v21318/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v29086/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461 v29218/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v29362/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 v2\
    9518/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve536 v31735/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove562 v31789/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove581 v31903/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove614 v31948/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove661;v20161/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v20433/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v20485/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v20581/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v21119/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v21152/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v21281/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 \
    v21316/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move416 v29090/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove461 v29222/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove491 v29366/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove514 v29522/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove536 v31736/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove561 v31787/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove581 v31904/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove612 v31946/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove661"

/-- Consecutive entries of Row013From000Witnesses, part 1. -/
noncomputable def Row013From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v20162/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v20432/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v20484\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove24\
    9 v20580/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove279 v21124/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove311 v21149/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove333 v21280/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove361 v21315/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove416 v29089/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461 v29221/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v29365/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 v29521/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v31735/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove561 v31786/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove581 v319\
    03/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    612 v31945/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove661;v32143/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove194 v32238/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove228 v32349/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove252 v32445/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove282 v33098/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v35039/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v35468/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v35492/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v33318/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v39128/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v3\
    9146/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve518 v40932/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove543 v33543/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove565 v39284/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove584 v40378/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove621 v41521/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove669;v32131/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v32242/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v32352/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v32448/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v33089/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v35028/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 \
    v35466/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move373 v35490/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove426 v33309/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove465 v39126/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove495 v39137/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove518 v40927/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove543 v33541/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v39282/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584 v40377/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove621 v41516/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove669;v32145/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195 v32240\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove22\
    8 v32351/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove252 v32447/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove282 v33099/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove317 v35015/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove337 v35460/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove374 v35484/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v33319/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v39129/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v39167/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v40928/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove543 v33544/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v392\
    85/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    584 v40383/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove621 v41517/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove669;v32147/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove195 v32243/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove228 v32353/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove252 v32449/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v33100/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v35040/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v35469/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v35493/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v33320/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v3\
    9133/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve495 v39163/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove518 v40930/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove543 v33545/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove565 v39289/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove584 v40379/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove621 v41519/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove669;v32146/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195 v32241/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v32351/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v32447/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v33102/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 \
    v35021/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move337 v35460/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove375 v35484/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove428 v33322/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove466 v39131/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove495 v39165/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v40926/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove543 v33547/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v39287/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584 v40381/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove621 v41505/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove670;v23658\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove20\
    3 v23708/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove232 v23788/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove262 v23856/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove292 v32601/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove320 v32733/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove340 v32867/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v32983/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v33318/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473 v33543/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v33399/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v33699/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v391\
    28/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    568 v39284/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove589 v39453/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove625 v39635/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove674;v23651/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove202 v23706/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove232 v23786/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v23854/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v32599/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v32731/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v32865/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v32981/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v3\
    3309/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve472 v33541/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove499 v33397/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove522 v33697/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove547 v39126/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove568 v39282/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39451/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove625 v39633/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove674;v23659/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v23709/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v23789/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v23857/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 \
    v32602/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move320 v32734/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove340 v32868/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove380 v32984/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove433 v33322/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove473 v33547/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v33403/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v33703/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v39131/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove568 v39287/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39456/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove625 v39638\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove67\
    4;v23661/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove203 v23711/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove232 v23790/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove262 v23858/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove292 v32605/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove320 v32737/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v32870/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v32986/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v33320/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473 v33545/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v33401/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v337\
    01/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    547 v39133/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove568 v39289/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove589 v39458/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove625 v39640/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove674"

/-- Consecutive entries of Row013From000Witnesses, part 2. -/
noncomputable def Row013From000WitnessesChunk2 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v23660/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove203 v23710/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v23789/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v23857/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v32603/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v32735/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v32868/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v3\
    2984/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve434 v33319/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove473 v33544/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove499 v33400/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove522 v33700/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove547 v39129/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove568 v39285/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove589 v39454/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove625 v39636/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove674"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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

end EN.Certificate.ReplayGluingRows.Block058.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block058.Rows008From000

open EN.Certificate.ReplayGluingRows.Block058
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v31309 v38250 v32369 v38485 v32369 v38485 v35473 v40359 v31649 v43862 v32465 v43\
    920 v32465 v43920 v35497 v44177;v31305 v38251 v32340 v38486 v32366 v38487 v35462 v40360 v3164\
    5 v43861 v32436 v43916 v32462 v43919 v35486 v44176;v31305 v38251 v32340 v38486 v32366 v38487 v\
    35462 v40360 v31645 v43861 v32436 v43916 v32462 v43919 v35486 v44176;v31298 v38247 v32362 v384\
    82 v32358 v38473 v35472 v40357 v31634 v43853 v32458 v43907 v32454 v43896 v35496 v44168;v31308 \
    v38242 v32353 v38478 v32368 v38467 v35469 v40352 v31648 v43847 v32449 v43902 v32464 v43889 v35\
    493 v44163;v27428 v28296 v32636 v32702 v27736 v28418 v33221 v33299 v28523 v32693 v37079 v3874\
    3 v28765 v32837 v37190 v38794;v27421 v28283 v32618 v32684 v27728 v28373 v33169 v33247 v28514 v\
    32682 v37063 v38731 v28756 v32826 v37179 v38775;v27429 v28297 v32637 v32703 v27737 v28419 v332\
    22 v33300 v28519 v32688 v37072 v38736 v28761 v32832 v37185 v38791;v27430 v28298 v32629 v32695 \
    v27739 v28400 v33196 v33274 v28524 v32695 v37084 v38746 v28766 v32839 v37192 v38789;v27431 v28\
    299 v32624 v32690 v27740 v28407 v33188 v33266 v28526 v32696 v37083 v38742 v28768 v32840 v3719\
    1 v38783;v28279 v32209 v38245 v43848 v28364 v32330 v38481 v43903 v28585 v35291 v38332 v43954 v\
    28838 v35342 v38589 v44015;v28278 v32173 v38239 v43841 v28362 v32294 v38477 v43898 v28583 v352\
    82 v38326 v43949 v28836 v35333 v38583 v44010;v28264 v32164 v38249 v43852 v28350 v32275 v38483 \
    v43905 v28571 v35278 v38336 v43956 v28824 v35329 v38593 v44017;v28271 v32199 v38247 v43853 v28\
    355 v32320 v38482 v43907 v28576 v35290 v38333 v43958 v28829 v35341 v38590 v44019;v28280 v3218\
    8 v38249 v43852 v28365 v32309 v38483 v43905 v28586 v35287 v38334 v43955 v28839 v35338 v38591 v\
    44016;v28279 v32209 v38245 v43848 v28364 v32330 v38481 v43903 v28585 v35291 v38332 v43954 v288\
    38 v35342 v38589 v44015;v28278 v32173 v38239 v43841 v28362 v32294 v38477 v43898 v28583 v35282 \
    v38326 v43949 v28836 v35333 v38583 v44010;v28264 v32164 v38249 v43852 v28350 v32275 v38483 v43\
    905 v28571 v35278 v38336 v43956 v28824 v35329 v38593 v44017;v28271 v32199 v38247 v43853 v2835\
    5 v32320 v38482 v43907 v28576 v35290 v38333 v43958 v28829 v35341 v38590 v44019;v28280 v32188 v\
    38249 v43852 v28365 v32309 v38483 v43905 v28586 v35287 v38334 v43955 v28839 v35338 v38591 v440\
    16"

/-- Consecutive entries of Row014From000Witnesses, part 0. -/
noncomputable def Row014From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;v31309/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves\
    .Part0001.maskMove185 v38250/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove216 v32369/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove246 v38485/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v32369/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v38485/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v35473/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v40359/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v31649/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v43862/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove487 \
    v32465/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move512 v43920/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove534 v32465/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove559 v43920/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove579 v35497/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove605 v44177/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove653;v31305/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184 v38251/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove216 v32340/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v38486/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v32366/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v38487\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove33\
    0 v35462/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove355 v40360/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove409 v31645/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove457 v43861/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove487 v32436/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove512 v43916/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v32462/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove559 v43919/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove579 v35486/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove606 v44176/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove654;v31305/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186 v382\
    51/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    218 v32340/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove247 v38486/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove277 v32366/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove310 v38487/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove331 v35462/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove359 v40360/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v31645/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove459 v43861/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove489 v32436/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v43916/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v32462/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove560 v4\
    3919/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve580 v35486/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove610 v44176/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove658;v31298/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove185 v38247/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove217 v32362/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v38482/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v32358/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v38473/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v35472/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v40357/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v31634/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 \
    v43853/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move488 v32458/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove512 v43907/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove534 v32454/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove559 v43896/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove579 v35496/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove607 v44168/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove655;v31308/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184 v38242/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v32353/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v38478/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v32368\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    9 v38467/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove330 v35469/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove357 v40352/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove411 v31648/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove457 v43847/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove488 v32449/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v43902/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v32464/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove559 v43889/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove579 v35493/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove608 v44163/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove656;v274\
    28/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    190 v28296/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove225 v32636/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove250 v32702/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove280 v27736/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove313 v28418/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove334 v33221/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v33299/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v28523/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v32693/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v37079/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove515 v38743/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 v2\
    8765/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve563 v32837/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove582 v37190/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove616 v38794/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove664;v27421/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove190 v28283/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v32618/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v32684/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v27728/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v28373/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v33169/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v33247/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 \
    v28514/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move462 v32682/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove492 v37063/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove515 v38731/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove539 v28756/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove563 v32826/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove582 v37179/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v38775/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove663;v27429/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191 v28297/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v32637/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v32703\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    0 v27737/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove314 v28419/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove334 v33222/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove365 v33300/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove418 v28519/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove462 v32688/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v37072/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove515 v38736/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 v28761/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v32832/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582 v37185/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v387\
    91/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    664;v27430/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove190 v28298/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove225 v32629/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove250 v32695/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove280 v27739/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove313 v28400/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v33196/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v33274/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v28524/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v32695/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v37084/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove515 v3\
    8746/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve539 v28766/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove563 v32839/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove582 v37192/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove616 v38789/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove663;v27431/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove190 v28299/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v32624/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v32690/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v27740/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v28407/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v33188/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 \
    v33266/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move418 v28526/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove462 v32696/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove492 v37083/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove515 v38742/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove538 v28768/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v32840/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582 v37191/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v38783/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove663"

/-- Consecutive entries of Row014From000Witnesses, part 1. -/
noncomputable def Row014From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28279/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v32209/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v38245\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove25\
    4 v43848/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove284 v28364/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove318 v32330/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove338 v38481/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove376 v43903/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove429 v28585/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v35291/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v38332/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove519 v43954/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v28838/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v35342/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove585 v385\
    89/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    623 v44015/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove671;v28278/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove196 v32173/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove229 v38239/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove254 v43841/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove284 v28362/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v32294/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v38477/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v43898/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v28583/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v35282/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v3\
    8326/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve519 v43949/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove544 v28836/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove566 v35333/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove585 v38583/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove623 v44010/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove671;v28264/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v32164/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v38249/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v43852/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v28350/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v32275/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 \
    v38483/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move376 v43905/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove429 v28571/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove467 v35278/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove496 v38336/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove519 v43956/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v28824/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v35329/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove585 v38593/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623 v44017/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove671;v28271/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v32199\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove22\
    9 v38247/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove254 v43853/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove284 v28355/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove318 v32320/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove338 v38482/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove376 v43907/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v28576/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v35290/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v38333/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove519 v43958/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove545 v28829/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v353\
    41/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    586 v38590/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove623 v44019/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove672;v28280/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove196 v32188/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove229 v38249/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove255 v43852/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v28365/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v32309/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v38483/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v43905/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v28586/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v3\
    5287/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve497 v38334/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove519 v43955/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove545 v28839/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove566 v35338/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove586 v38591/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove623 v44016/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove672;v28279/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v32209/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v38245/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v43848/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v28364/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 \
    v32330/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move341 v38481/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove382 v43903/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove435 v28585/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove474 v35291/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove500 v38332/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v43954/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v28838/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v35342/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v38589/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove626 v44015/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove675;v28278\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove20\
    5 v32173/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove233 v38239/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove264 v43841/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove294 v28362/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove321 v32294/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove341 v38477/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v43898/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v28583/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 v35282/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v38326/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v43949/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v288\
    36/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    569 v35333/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove590 v38583/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove626 v44010/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove675;v28264/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove204 v32164/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove233 v38249/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v43852/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v28350/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v32275/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v38483/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v43905/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v2\
    8571/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve474 v35278/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove500 v38336/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove523 v43956/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove548 v28824/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove569 v35329/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v38593/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove626 v44017/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove675;v28271/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v32199/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v38247/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v43853/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 \
    v28355/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move321 v32320/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove341 v38482/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove382 v43907/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove435 v28576/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove474 v35290/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v38333/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v43958/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v28829/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v35341/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove591 v38590/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove626 v44019\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove67\
    6;v28280/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove205 v32188/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove233 v38249/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove265 v43852/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove295 v28365/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove321 v32309/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v38483/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v43905/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v28586/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 v35287/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v38334/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v439\
    55/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    549 v28839/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove569 v35338/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove591 v38591/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove626 v44016/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove676"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
    ";;;;;;;;;;;;;;;v31302 v38253 v32337 v38489 v32337 v38489 v35458 v40362 v31642 v43859 v32433 v4\
    3914 v32433 v43914 v35482 v44174;v31303 v38255 v32338 v38491 v32338 v38491 v35459 v40364 v3164\
    3 v43860 v32434 v43915 v32434 v43915 v35483 v44175;v31294 v38248 v32360 v38484 v32335 v38474 v\
    35461 v40358 v31630 v43851 v32456 v43906 v32431 v43894 v35485 v44167;v31304 v38243 v32351 v384\
    80 v32339 v38468 v35460 v40354 v31644 v43845 v32447 v43901 v32435 v43887 v35484 v44162;v27433 \
    v28301 v32638 v32704 v27742 v28422 v33223 v33301 v28508 v32675 v37080 v38744 v28750 v32819 v37\
    172 v38786;v27426 v28286 v32620 v32686 v27734 v28377 v33171 v33249 v28506 v32673 v37066 v3873\
    4 v28748 v32817 v37170 v38773;v27431 v28306 v32640 v32706 v27740 v28426 v33225 v33303 v28507 v\
    32674 v37074 v38738 v28749 v32818 v37171 v38785;v27438 v28302 v32631 v32697 v27751 v28404 v331\
    98 v33276 v28509 v32677 v37082 v38745 v28751 v32821 v37174 v38787;v27441 v28307 v32626 v32692 \
    v27754 v28411 v33190 v33268 v28511 v32678 v37081 v38740 v28753 v32822 v37173 v38781;v28263 v32\
    203 v38235 v43836 v28320 v32324 v38451 v43868 v28541 v35257 v38292 v43925 v28784 v35308 v3853\
    8 v43977;v28262 v32170 v38234 v43835 v28319 v32291 v38450 v43867 v28540 v35254 v38291 v43924 v\
    28783 v35305 v38537 v43976;v28259 v32161 v38237 v43838 v28316 v32272 v38453 v43870 v28537 v352\
    53 v38296 v43927 v28780 v35304 v38542 v43979;v28260 v32196 v38236 v43839 v28317 v32317 v38452 \
    v43872 v28538 v35256 v38293 v43929 v28781 v35307 v38539 v43981;v28264 v32185 v38237 v43838 v28\
    321 v32306 v38453 v43870 v28542 v35255 v38294 v43926 v28785 v35306 v38540 v43978;v28270 v3220\
    6 v38246 v43849 v28337 v32327 v38472 v43892 v28558 v35264 v38319 v43943 v28811 v35315 v38576 v\
    44004;v28269 v32171 v38241 v43843 v28336 v32292 v38471 v43891 v28557 v35261 v38318 v43942 v288\
    10 v35312 v38575 v44003;v28260 v32162 v38248 v43851 v28333 v32273 v38474 v43894 v28554 v35260 \
    v38323 v43945 v28807 v35311 v38580 v44006;v28267 v32197 v38247 v43853 v28334 v32318 v38473 v43\
    896 v28555 v35263 v38320 v43947 v28808 v35314 v38577 v44008;v28271 v32186 v38248 v43851 v2833\
    8 v32307 v38474 v43894 v28559 v35262 v38321 v43944 v28812 v35313 v38578 v44005"

/-- Consecutive entries of Row015From000Witnesses, part 0. -/
noncomputable def Row015From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;v31302/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mask\
    Move\
    s.Part0001.maskMove185 v38253/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove216 v32337/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove246 v38489/EN.Certificate.ReplayGluingRows.Block058.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v32337/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v38489/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v35458/EN.Certificate.ReplayGlu\
    ingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v40362/EN.Certificate.R\
    eplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v31642/EN.Certi\
    ficate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v43859/\
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove48\
    7 v32433/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove512 v43914/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove534 v32433/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove559 v43914/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove579 v35482/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove605 v44174/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove653;v31303/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185 v38255/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v32338/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v38491/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v32338/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v384\
    91/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    330 v35459/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove354 v40364/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove408 v31643/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove458 v43860/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove489 v32434/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove513 v43915/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v32434/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove559 v43915/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove579 v35483/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605 v44175/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove653;v31294/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185 v3\
    8248/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve217 v32360/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove246 v38484/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove276 v32335/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove309 v38474/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove330 v35461/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v40358/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v31630/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v43851/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove488 v32456/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove512 v43906/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v32431/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove559 \
    v43894/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move579 v35485/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove607 v44167/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove655;v31304/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove185 v38243/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove217 v32351/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v38480/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v32339/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v38468/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v35460/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v40354/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v31644\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove45\
    8 v43845/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove488 v32447/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove512 v43901/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove534 v32435/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove559 v43887/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove579 v35484/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove607 v44162/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove656;v27433/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190 v28301/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v32638/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v32704/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v277\
    42/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    313 v28422/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove334 v33223/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove365 v33301/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove418 v28508/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove462 v32675/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove492 v37080/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove516 v38744/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 v28750/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v32819/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582 v37172/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v38786/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove664;v2\
    7426/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve190 v28286/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove225 v32620/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove250 v32686/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove280 v27734/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove313 v28377/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v33171/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v33249/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v28506/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v32673/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v37066/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove515 v38734/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 \
    v28748/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move563 v32817/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove582 v37170/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove616 v38773/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove663;v27431/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove191 v28306/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v32640/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v32706/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v27740/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v28426/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v33225/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v33303\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove41\
    8 v28507/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove462 v32674/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove492 v37074/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove515 v38738/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove539 v28749/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove563 v32818/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582 v37171/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v38785/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove664;v27438/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190 v28302/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v32631/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v326\
    97/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    280 v27751/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove313 v28404/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove334 v33198/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove365 v33276/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove418 v28509/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove462 v32677/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v37082/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove516 v38745/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v28751/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v32821/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582 v37174/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v3\
    8787/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve663;v27441/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove191 v28307/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove224 v32626/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove250 v32692/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove280 v27754/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v28411/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v33190/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v33268/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v28511/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v32678/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v37081/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove516 \
    v38740/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move538 v28753/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove563 v32822/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove582 v37173/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove616 v38781/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove663;v28263/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v32203/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v38235/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v43836/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v28320/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v32324/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v38451\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove37\
    6 v43868/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove429 v28541/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove467 v35257/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove496 v38292/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove519 v43925/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove544 v28784/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v35308/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove585 v38538/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623 v43977/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove671"

/-- Consecutive entries of Row015From000Witnesses, part 1. -/
noncomputable def Row015From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28262/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v32170/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v382\
    34/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    254 v43835/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove284 v28319/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove318 v32291/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove338 v38450/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove376 v43867/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove429 v28540/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v35254/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v38291/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove519 v43924/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v28783/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v35305/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove585 v3\
    8537/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve623 v43976/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove671;v28259/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove196 v32161/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove229 v38237/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove256 v43838/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v28316/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v32272/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v38453/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v43870/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v28537/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v35253/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 \
    v38296/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move519 v43927/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove544 v28780/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove566 v35304/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove585 v38542/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove623 v43979/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove671;v28260/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v32196/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v38236/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v43839/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v28317/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v32317\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove33\
    8 v38452/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove376 v43872/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove429 v28538/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove467 v35256/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove497 v38293/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove519 v43929/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove545 v28781/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v35307/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove586 v38539/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623 v43981/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove672;v28264/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v321\
    85/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    229 v38237/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove257 v43838/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove287 v28321/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove318 v32306/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove338 v38453/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove377 v43870/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v28542/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v35255/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v38294/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove519 v43926/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove545 v28785/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v3\
    5306/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve586 v38540/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove623 v43978/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove672;v28270/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove205 v32206/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove233 v38246/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v43849/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v28337/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v32327/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v38472/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v43892/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v28558/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 \
    v35264/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move500 v38319/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove523 v43943/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove548 v28811/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove569 v35315/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove590 v38576/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove626 v44004/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove675;v28269/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v32171/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v38241/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v43843/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v28336\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    1 v32292/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove341 v38471/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove382 v43891/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove435 v28557/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove474 v35261/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove500 v38318/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v43942/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v28810/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v35312/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v38575/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove626 v44003/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove675;v282\
    60/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    204 v32162/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove233 v38248/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove266 v43851/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove296 v28333/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove321 v32273/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove341 v38474/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v43894/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v28554/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 v35260/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v38323/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v43945/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v2\
    8807/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve569 v35311/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove590 v38580/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove626 v44006/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove675;v28267/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove205 v32197/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v38247/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v43853/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v28334/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v32318/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v38473/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v43896/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 \
    v28555/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move474 v35263/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove501 v38320/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove523 v43947/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove549 v28808/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove569 v35314/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove591 v38577/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove626 v44008/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove676;v28271/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v32186/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v38248/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v43851\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    7 v28338/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove321 v32307/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove341 v38474/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove383 v43894/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove436 v28559/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove474 v35262/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v38321/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v43944/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v28812/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v35313/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove591 v38578/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove626 v440\
    05/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    676"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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

end EN.Certificate.ReplayGluingRows.Block058.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block058.Rows016From000

open EN.Certificate.ReplayGluingRows.Block058
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v31302 v38253 v32337 v38489 v32337 v38489 v35458 v40362 v31642 v43859 v32433 v\
    43914 v32433 v43914 v35482 v44174;v31294 v38248 v32360 v38484 v32335 v38474 v35461 v40358 v316\
    30 v43851 v32456 v43906 v32431 v43894 v35485 v44167;v31304 v38243 v32351 v38480 v32339 v38468 \
    v35460 v40354 v31644 v43845 v32447 v43901 v32435 v43887 v35484 v44162;v27422 v28288 v32633 v32\
    699 v27729 v28413 v33218 v33296 v28484 v32648 v37058 v38725 v28716 v32781 v37134 v38754;v2742\
    0 v28282 v32617 v32683 v27727 v28372 v33168 v33246 v28482 v32646 v37056 v38723 v28714 v32779 v\
    37132 v38752;v27421 v28289 v32634 v32700 v27728 v28414 v33219 v33297 v28483 v32647 v37057 v387\
    24 v28715 v32780 v37133 v38753;v27425 v28291 v32628 v32694 v27733 v28399 v33195 v33273 v28485 \
    v32650 v37060 v38728 v28717 v32783 v37136 v38757;v27426 v28292 v32623 v32689 v27734 v28406 v33\
    187 v33265 v28487 v32651 v37059 v38727 v28719 v32784 v37135 v38756;v28270 v32206 v38246 v4384\
    9 v28337 v32327 v38472 v43892 v28558 v35264 v38319 v43943 v28811 v35315 v38576 v44004;v28269 v\
    32171 v38241 v43843 v28336 v32292 v38471 v43891 v28557 v35261 v38318 v43942 v28810 v35312 v385\
    75 v44003;v28260 v32162 v38248 v43851 v28333 v32273 v38474 v43894 v28554 v35260 v38323 v43945 \
    v28807 v35311 v38580 v44006;v28267 v32197 v38247 v43853 v28334 v32318 v38473 v43896 v28555 v35\
    263 v38320 v43947 v28808 v35314 v38577 v44008;v28271 v32186 v38248 v43851 v28338 v32307 v3847\
    4 v43894 v28559 v35262 v38321 v43944 v28812 v35313 v38578 v44005;v28263 v32203 v38235 v43836 v\
    28320 v32324 v38451 v43868 v28541 v35257 v38292 v43925 v28784 v35308 v38538 v43977;v28262 v321\
    70 v38234 v43835 v28319 v32291 v38450 v43867 v28540 v35254 v38291 v43924 v28783 v35305 v38537 \
    v43976;v28259 v32161 v38237 v43838 v28316 v32272 v38453 v43870 v28537 v35253 v38296 v43927 v28\
    780 v35304 v38542 v43979;v28260 v32196 v38236 v43839 v28317 v32317 v38452 v43872 v28538 v3525\
    6 v38293 v43929 v28781 v35307 v38539 v43981;v28264 v32185 v38237 v43838 v28321 v32306 v38453 v\
    43870 v28542 v35255 v38294 v43926 v28785 v35306 v38540 v43978"

/-- Consecutive entries of Row016From000Witnesses, part 0. -/
noncomputable def Row016From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;v31302/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMov\
    es.Part0001.maskMove187 v38253/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove218 v32337/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove247 v38489/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v32337/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v38489/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v35458/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v40362/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v31642/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove460 v43859\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove48\
    9 v32433/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove513 v43914/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove535 v32433/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove560 v43914/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove580 v35482/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove609 v44174/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove657;v31294/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187 v38248/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219 v32360/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v38484/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v32335/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v384\
    74/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    331 v35461/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove360 v40358/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove414 v31630/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove460 v43851/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove490 v32456/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove513 v43906/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v32431/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove560 v43894/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v35485/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove611 v44167/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove659;v31304/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187 v3\
    8243/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve219 v32351/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove247 v38480/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove277 v32339/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove310 v38468/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove331 v35460/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v40354/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v31644/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove460 v43845/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove490 v32447/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove513 v43901/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v32435/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove560 \
    v43887/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move580 v35484/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove611 v44162/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove660;v27422/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove191 v28288/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove225 v32633/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v32699/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v27729/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v28413/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v33218/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v33296/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v28484\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove46\
    2 v32648/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove492 v37058/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove515 v38725/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove539 v28716/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove563 v32781/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove582 v37134/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v38754/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove664;v27420/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191 v28282/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v32617/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v32683/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v277\
    27/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    314 v28372/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove334 v33168/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove365 v33246/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove418 v28482/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove462 v32646/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove492 v37056/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove515 v38723/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 v28714/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v32779/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582 v37132/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v38752/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove664;v2\
    7421/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve191 v28289/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove225 v32634/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove250 v32700/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove280 v27728/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove314 v28414/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v33219/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v33297/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v28483/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v32647/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v37057/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove515 v38724/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 \
    v28715/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move563 v32780/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove582 v37133/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove616 v38753/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove664;v27425/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove191 v28291/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v32628/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v32694/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v27733/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v28399/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v33195/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v33273\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove41\
    8 v28485/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove462 v32650/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove492 v37060/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove516 v38728/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove540 v28717/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove563 v32783/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582 v37136/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v38757/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove664;v27426/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191 v28292/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v32623/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v326\
    89/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    280 v27734/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove314 v28406/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove334 v33187/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove365 v33265/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove418 v28487/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove462 v32651/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v37059/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove516 v38727/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v28719/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v32784/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582 v37135/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v3\
    8756/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve664;v28270/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove196 v32206/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove229 v38246/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove256 v43849/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove284 v28337/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v32327/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v38472/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v43892/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v28558/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v35264/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v38319/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove519 \
    v43943/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move544 v28811/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove566 v35315/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove585 v38576/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove623 v44004/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove671;v28269/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v32171/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v38241/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v43843/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v28336/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v32292/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v38471\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove37\
    6 v43891/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove429 v28557/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove467 v35261/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove496 v38318/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove519 v43942/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove544 v28810/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v35312/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove585 v38575/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623 v44003/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove671"

/-- Consecutive entries of Row016From000Witnesses, part 1. -/
noncomputable def Row016From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28260/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v32162/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v382\
    48/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    256 v43851/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove286 v28333/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove318 v32273/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove338 v38474/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove376 v43894/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove429 v28554/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v35260/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v38323/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove519 v43945/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v28807/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v35311/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove585 v3\
    8580/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve623 v44006/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove671;v28267/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove196 v32197/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove229 v38247/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove256 v43853/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v28334/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v32318/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v38473/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v43896/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v28555/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v35263/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 \
    v38320/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move519 v43947/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove545 v28808/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove566 v35314/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove586 v38577/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove623 v44008/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove672;v28271/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v32186/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v38248/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v43851/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v28338/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v32307\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove33\
    8 v38474/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove377 v43894/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove430 v28559/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove467 v35262/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove497 v38321/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove519 v43944/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove545 v28812/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v35313/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove586 v38578/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623 v44005/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove672;v28263/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v322\
    03/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    233 v38235/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove264 v43836/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove294 v28320/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove321 v32324/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove341 v38451/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove382 v43868/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v28541/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 v35257/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v38292/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v43925/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v28784/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v3\
    5308/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve590 v38538/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove626 v43977/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove675;v28262/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove205 v32170/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove233 v38234/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v43835/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v28319/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v32291/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v38450/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v43867/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v28540/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 \
    v35254/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move500 v38291/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove523 v43924/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove548 v28783/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove569 v35305/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove590 v38537/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove626 v43976/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove675;v28259/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v32161/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v38237/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v43838/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v28316\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    1 v32272/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove341 v38453/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove382 v43870/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove435 v28537/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove474 v35253/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove500 v38296/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v43927/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v28780/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v35304/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v38542/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove626 v43979/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove675;v282\
    60/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    205 v32196/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove233 v38236/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove266 v43839/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove294 v28317/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove321 v32317/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove341 v38452/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v43872/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v28538/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 v35256/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v38293/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v43929/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v2\
    8781/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve569 v35307/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove591 v38539/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove626 v43981/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove676;v28264/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove205 v32185/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v38237/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v43838/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v28321/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v32306/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v38453/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v43870/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 \
    v28542/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move474 v35255/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove501 v38294/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove523 v43926/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove549 v28785/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove569 v35306/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove591 v38540/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove626 v43978/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove676"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
    ";;;;;;;;;;;;;;;;;v31293 v38246 v32355 v38472 v32355 v38472 v35471 v40356 v31628 v43849 v32451 \
    v43892 v32451 v43892 v35495 v44165;v31295 v38241 v32349 v38471 v32361 v38466 v35468 v40351 v31\
    631 v43843 v32445 v43891 v32457 v43885 v35492 v44159;v27434 v28302 v32611 v32677 v27743 v2842\
    1 v33214 v33292 v28525 v32697 v37082 v38745 v28767 v32841 v37194 v38795;v27427 v28286 v32607 v\
    32673 v27735 v28376 v33167 v33245 v28516 v32686 v37068 v38734 v28758 v32830 v37183 v38771;v274\
    34 v28307 v32612 v32678 v27743 v28425 v33215 v33293 v28521 v32692 v37076 v38740 v28763 v32836 \
    v37189 v38793;v27439 v28301 v32609 v32675 v27752 v28403 v33194 v33272 v28528 v32704 v37090 v38\
    744 v28770 v32848 v37201 v38786;v27442 v28306 v32608 v32674 v27755 v28410 v33186 v33264 v2853\
    1 v32706 v37088 v38738 v28773 v32850 v37198 v38779;v28276 v32194 v38248 v43851 v28359 v32315 v\
    38484 v43906 v28580 v35290 v38337 v43958 v28833 v35341 v38594 v44019;v28274 v32168 v38243 v438\
    45 v28358 v32289 v38480 v43901 v28579 v35281 v38331 v43953 v28832 v35332 v38588 v44014;v28258 \
    v32159 v38253 v43859 v28348 v32270 v38489 v43914 v28569 v35277 v38351 v43967 v28822 v35328 v38\
    608 v44028;v28266 v32190 v38251 v43861 v28353 v32311 v38487 v43919 v28574 v35289 v38342 v4397\
    1 v28827 v35340 v38599 v44032;v28275 v32183 v38255 v43860 v28360 v32304 v38491 v43915 v28581 v\
    35286 v38346 v43964 v28834 v35337 v38603 v44025;v28276 v32194 v38248 v43851 v28359 v32315 v384\
    84 v43906 v28580 v35290 v38337 v43958 v28833 v35341 v38594 v44019;v28274 v32168 v38243 v43845 \
    v28358 v32289 v38480 v43901 v28579 v35281 v38331 v43953 v28832 v35332 v38588 v44014;v28258 v32\
    159 v38253 v43859 v28348 v32270 v38489 v43914 v28569 v35277 v38351 v43967 v28822 v35328 v3860\
    8 v44028;v28266 v32190 v38251 v43861 v28353 v32311 v38487 v43919 v28574 v35289 v38342 v43971 v\
    28827 v35340 v38599 v44032;v28275 v32183 v38255 v43860 v28360 v32304 v38491 v43915 v28581 v352\
    86 v38346 v43964 v28834 v35337 v38603 v44025"

/-- Consecutive entries of Row017From000Witnesses, part 0. -/
noncomputable def Row017From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;v31293/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMo\
    ves.Part0001.maskMove185 v38246/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove216 v32355/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove246 v38472/EN.Certificate.ReplayGluingRows.Block058.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v32355/EN.Certificate.ReplayGluingRows.Block0\
    58.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v38472/EN.Certificate.ReplayGluingRow\
    s.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v35471/EN.Certificate.ReplayG\
    luingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v40356/EN.Certificate\
    .ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v31628/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v4384\
    9/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove4\
    87 v32451/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.m\
    askMove512 v43892/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0004.maskMove534 v32451/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0004.maskMove559 v43892/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0004.maskMove579 v35495/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0004.maskMove605 v44165/EN.Certificate.ReplayGluingRows.Block058.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0005.maskMove653;v31295/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184 v38241/EN.Certificate.ReplayGluingR\
    ows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v32349/EN.Certificate.Repla\
    yGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v38471/EN.Certifica\
    te.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v32361/EN.C\
    ertificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v38\
    466/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e330 v35468/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove357 v40351/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove411 v31631/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove457 v43843/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove488 v32445/EN.Certificate.ReplayGluingRows.Block058.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0004.maskMove512 v43891/EN.Certificate.ReplayGluingRows.Block058.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v32457/EN.Certificate.ReplayGluingRows.Bl\
    ock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove559 v43885/EN.Certificate.ReplayGluin\
    gRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove579 v35492/EN.Certificate.Rep\
    layGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove608 v44159/EN.Certifi\
    cate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove656;v27434/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190 v\
    28302/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove225 v32611/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove250 v32677/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove280 v27743/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove313 v28421/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove334 v33214/EN.Certificate.ReplayGluingRows.Block058.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v33292/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v28525/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v32697/EN.Certificate.ReplayGlu\
    ingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v37082/EN.Certificate.R\
    eplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove515 v38745/EN.Certi\
    ficate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 v28767/\
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove56\
    3 v32841/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove582 v37194/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove616 v38795/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove663;v27427/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove190 v28286/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove224 v32607/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v32673/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v27735/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v28376/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v33167/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v33245/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v285\
    16/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    462 v32686/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove492 v37068/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove515 v38734/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove538 v28758/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove563 v32830/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove582 v37183/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v38771/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove663;v27434/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191 v28307/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v32612/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v32678/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v2\
    7743/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve314 v28425/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove334 v33215/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove365 v33293/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove418 v28521/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove462 v32692/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v37076/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove515 v38740/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 v28763/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v32836/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582 v37189/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v38793/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove664;\
    v27439/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move190 v28301/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove224 v32609/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove250 v32675/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove280 v27752/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove313 v28403/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v33194/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v33272/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v28528/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v32704/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v37090/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove516 v38744\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove53\
    7 v28770/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove563 v32848/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove582 v37201/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove616 v38786/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove663;v27442/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove190 v28306/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v32608/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v32674/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v27755/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v28410/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v33186/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v332\
    64/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    418 v28531/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove462 v32706/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove492 v37088/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove516 v38738/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove538 v28773/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove563 v32850/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582 v37198/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v38779/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove663;v28276/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v32194/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v38248/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v4\
    3851/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve284 v28359/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove318 v32315/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove338 v38484/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove376 v43906/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove429 v28580/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v35290/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v38337/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove519 v43958/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v28833/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v35341/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove585 v38594/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623 \
    v44019/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move671;v28274/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove197 v32168/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove229 v38243/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove254 v43845/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove284 v28358/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v32289/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v38480/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v43901/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v28579/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v35281/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v38331\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove51\
    9 v43953/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove544 v28832/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove566 v35332/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove585 v38588/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove623 v44014/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove671;v28258/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v32159/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v38253/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v43859/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v28348/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v32270/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v384\
    89/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    376 v43914/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove429 v28569/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove467 v35277/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove496 v38351/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove519 v43967/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove544 v28822/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v35328/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove585 v38608/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623 v44028/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove671"

/-- Consecutive entries of Row017From000Witnesses, part 1. -/
noncomputable def Row017From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28266/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v32190/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v3\
    8251/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve254 v43861/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove284 v28353/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove318 v32311/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove338 v38487/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove376 v43919/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v28574/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v35289/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v38342/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove519 v43971/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v28827/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v35340/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove585 \
    v38599/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move623 v44032/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove671;v28275/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove197 v32183/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove229 v38255/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove257 v43860/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v28360/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v32304/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v38491/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v43915/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v28581/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v35286\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove49\
    7 v38346/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove519 v43964/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove545 v28834/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove566 v35337/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove586 v38603/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove623 v44025/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove672;v28276/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v32194/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v38248/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v43851/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v28359/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v323\
    15/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    341 v38484/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove382 v43906/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove435 v28580/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove474 v35290/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove500 v38337/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove523 v43958/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v28833/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v35341/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v38594/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove626 v44019/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove675;v28274/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v3\
    2168/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve233 v38243/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove264 v43845/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove294 v28358/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove321 v32289/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove341 v38480/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v43901/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v28579/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 v35281/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v38331/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v43953/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v28832/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 \
    v35332/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move590 v38588/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove626 v44014/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove675;v28258/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove204 v32159/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove233 v38253/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v43859/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v28348/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v32270/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v38489/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v43914/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v28569\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove47\
    4 v35277/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove500 v38351/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove523 v43967/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove548 v28822/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove569 v35328/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove590 v38608/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove626 v44028/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove675;v28266/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v32190/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v38251/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v43861/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v283\
    53/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    321 v32311/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove341 v38487/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove382 v43919/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove435 v28574/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove474 v35289/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove500 v38342/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v43971/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v28827/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v35340/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v38599/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove626 v44032/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove675;v2\
    8275/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve204 v32183/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove233 v38255/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove267 v43860/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove294 v28360/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove321 v32304/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v38491/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v43915/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v28581/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 v35286/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v38346/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v43964/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 \
    v28834/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move569 v35337/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove591 v38603/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove626 v44025/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove676"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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

end EN.Certificate.ReplayGluingRows.Block058.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block058.Rows016From000

open EN.Certificate.ReplayGluingRows.Block058
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v31307 v38240 v32352 v38465 v32352 v38465 v35466 v40350 v31647 v43842 v3244\
    8 v43884 v32448 v43884 v35490 v44158;v27432 v28300 v32594 v32660 v27741 v28420 v33203 v33281 v\
    28501 v32658 v37066 v38734 v28743 v32802 v37155 v38771;v27425 v28285 v32590 v32656 v27733 v283\
    75 v33165 v33243 v28499 v32656 v37064 v38732 v28741 v32800 v37153 v38769;v27430 v28305 v32595 \
    v32661 v27739 v28424 v33204 v33282 v28500 v32657 v37065 v38733 v28742 v32801 v37154 v38770;v27\
    437 v28300 v32592 v32658 v27750 v28402 v33192 v33270 v28502 v32660 v37068 v38734 v28744 v3280\
    4 v37157 v38773;v27438 v28305 v32591 v32657 v27751 v28409 v33184 v33262 v28504 v32661 v37067 v\
    38733 v28746 v32805 v37156 v38772;v28275 v32208 v38241 v43843 v28344 v32329 v38466 v43885 v285\
    65 v35273 v38311 v43934 v28818 v35324 v38568 v43995;v28274 v32172 v38240 v43842 v28343 v32293 \
    v38465 v43884 v28564 v35268 v38310 v43933 v28817 v35319 v38567 v43994;v28261 v32163 v38243 v43\
    845 v28340 v32274 v38468 v43887 v28561 v35267 v38315 v43937 v28814 v35318 v38572 v43998;v2826\
    8 v32198 v38242 v43847 v28341 v32319 v38467 v43889 v28562 v35272 v38312 v43940 v28815 v35323 v\
    38569 v44001;v28276 v32187 v38243 v43845 v28345 v32308 v38468 v43887 v28566 v35270 v38313 v439\
    36 v28819 v35321 v38570 v43997;v28275 v32208 v38241 v43843 v28344 v32329 v38466 v43885 v28565 \
    v35273 v38311 v43934 v28818 v35324 v38568 v43995;v28274 v32172 v38240 v43842 v28343 v32293 v38\
    465 v43884 v28564 v35268 v38310 v43933 v28817 v35319 v38567 v43994;v28261 v32163 v38243 v4384\
    5 v28340 v32274 v38468 v43887 v28561 v35267 v38315 v43937 v28814 v35318 v38572 v43998;v28268 v\
    32198 v38242 v43847 v28341 v32319 v38467 v43889 v28562 v35272 v38312 v43940 v28815 v35323 v385\
    69 v44001;v28276 v32187 v38243 v43845 v28345 v32308 v38468 v43887 v28566 v35270 v38313 v43936 \
    v28819 v35321 v38570 v43997"

/-- Consecutive entries of Row018From000Witnesses, part 0. -/
noncomputable def Row018From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v31307/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askM\
    oves.Part0001.maskMove185 v38240/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove216 v32352/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove246 v38465/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v32352/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v38465/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v35466/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v40350/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v31647/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v438\
    42/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    487 v32448/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove512 v43884/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove534 v32448/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove559 v43884/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove579 v35490/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove605 v44158/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove653;v27432/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190 v28300/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v32594/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v32660/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v27741/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v2\
    8420/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve334 v33203/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove365 v33281/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove418 v28501/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove462 v32658/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove492 v37066/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove516 v38734/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v28743/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v32802/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582 v37155/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v38771/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove664;v27425/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190 \
    v28285/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move225 v32590/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove250 v32656/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove280 v27733/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove313 v28375/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove334 v33165/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v33243/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v28499/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v32656/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v37064/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove516 v38732/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 v28741\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove56\
    3 v32800/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove582 v37153/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove616 v38769/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove663;v27430/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove191 v28305/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove225 v32595/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v32661/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v27739/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v28424/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v33204/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v33282/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v285\
    00/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    462 v32657/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove492 v37065/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove516 v38733/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove540 v28742/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove563 v32801/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove582 v37154/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v38770/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove664;v27437/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191 v28300/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v32592/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v32658/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v2\
    7750/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve314 v28402/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove334 v33192/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove365 v33270/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove418 v28502/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove462 v32660/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v37068/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove516 v38734/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove537 v28744/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove563 v32804/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582 v37157/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove616 v38773/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove664;\
    v27438/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move191 v28305/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove224 v32591/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove250 v32657/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove280 v27751/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove314 v28409/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v33184/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v33262/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v28504/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v32661/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v37067/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove516 v38733\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove53\
    7 v28746/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove563 v32805/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove582 v37156/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove616 v38772/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove664;v28275/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove196 v32208/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v38241/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v43843/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v28344/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v32329/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v38466/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v438\
    85/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    429 v28565/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove467 v35273/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove496 v38311/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove519 v43934/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove544 v28818/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove566 v35324/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove585 v38568/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623 v43995/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove671;v28274/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v32172/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v38240/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v4\
    3842/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve284 v28343/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove318 v32293/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove338 v38465/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove376 v43884/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove429 v28564/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v35268/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v38310/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove519 v43933/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v28817/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v35319/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove585 v38567/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623 \
    v43994/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move671;v28261/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove197 v32163/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove229 v38243/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove256 v43845/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove286 v28340/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v32274/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v38468/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v43887/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v28561/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v35267/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v38315\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove51\
    9 v43937/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove544 v28814/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove566 v35318/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove585 v38572/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove623 v43998/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove671;v28268/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v32198/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v38242/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v43847/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v28341/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v32319/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v384\
    67/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    376 v43889/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove429 v28562/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove467 v35272/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove496 v38312/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove519 v43940/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove544 v28815/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v35323/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove585 v38569/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove623 v44001/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove671"

/-- Consecutive entries of Row018From000Witnesses, part 1. -/
noncomputable def Row018From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28276/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v32187/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v3\
    8243/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve257 v43845/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove287 v28345/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove318 v32308/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove338 v38468/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove377 v43887/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v28566/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v35270/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v38313/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove519 v43936/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove544 v28819/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v35321/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove585 \
    v38570/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move623 v43997/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove671;v28275/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove205 v32208/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove233 v38241/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove266 v43843/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v28344/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v32329/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v38466/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v43885/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v28565/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 v35273\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove50\
    0 v38311/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove523 v43934/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove548 v28818/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove569 v35324/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove590 v38568/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove626 v43995/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove675;v28274/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v32172/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v38240/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v43842/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v28343/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v322\
    93/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    341 v38465/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove382 v43884/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove435 v28564/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove474 v35268/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove500 v38310/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove523 v43933/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v28817/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v35319/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v38567/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove626 v43994/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove675;v28261/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v3\
    2163/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve233 v38243/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove266 v43845/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove296 v28340/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove321 v32274/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove341 v38468/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v43887/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v28561/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 v35267/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v38315/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v43937/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v28814/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 \
    v35318/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move590 v38572/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove626 v43998/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove675;v28268/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove204 v32198/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove233 v38242/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v43847/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v28341/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v32319/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v38467/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v43889/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v28562\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove47\
    4 v35272/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove500 v38312/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove523 v43940/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove548 v28815/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove569 v35323/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove590 v38569/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove626 v44001/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove675;v28276/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v32187/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v38243/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v43845/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v283\
    45/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    321 v32308/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove341 v38468/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove383 v43887/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove436 v28566/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove474 v35270/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove500 v38313/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v43936/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v28819/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v35321/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove590 v38570/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove626 v43997/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove675"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
    ";;;;;;;;;;;;;;;;;;;v18268 v18696 v19177 v19698 v19177 v19698 v20871 v21011 v25713 v25940 v2625\
    4 v26947 v26254 v26947 v30382 v30845;v18256 v18682 v19156 v19674 v19147 v19664 v20860 v20998 v\
    25699 v25924 v26239 v26920 v26220 v26909 v30369 v30830;v18263 v18690 v19164 v19683 v19171 v196\
    91 v20867 v21006 v25707 v25933 v26230 v26930 v26247 v26939 v30377 v30839;v18269 v18698 v19182 \
    v19704 v19179 v19701 v20873 v21014 v25715 v25943 v26260 v26953 v26256 v26951 v30384 v30848;v18\
    270 v18699 v19181 v19703 v19180 v19702 v20872 v21013 v25714 v25942 v26258 v26952 v26257 v2695\
    0 v30383 v30847;v28272 v28357 v31318 v31659 v28578 v28831 v32889 v33005 v37215 v37301 v38895 v\
    39011 v37301 v37429 v39493 v39675;v28273 v28342 v31323 v31665 v28563 v28816 v32874 v32990 v372\
    16 v37283 v38896 v38990 v37283 v37418 v39472 v39654;v28261 v28318 v31322 v31664 v28539 v28782 \
    v32858 v32974 v37210 v37275 v38889 v38981 v37266 v37411 v39463 v39645;v28276 v28359 v31324 v31\
    666 v28580 v28833 v32892 v33008 v37217 v37305 v38898 v39016 v37305 v37432 v39498 v39680;v2826\
    8 v28335 v31322 v31664 v28556 v28809 v32858 v32974 v37210 v37266 v38880 v38971 v37275 v37411 v\
    39442 v39624;v22205 v22781 v22937 v23304 v25892 v26803 v30470 v30955 v26298 v30549 v27082 v310\
    50 v30549 v36836 v36882 v37945;v22192 v22766 v22926 v23291 v25868 v26776 v30459 v30942 v26293 \
    v30532 v27065 v31031 v30532 v36819 v36866 v37927;v22208 v22785 v22941 v23308 v25893 v26804 v30\
    471 v30957 v26301 v30556 v27089 v31058 v30553 v36838 v36887 v37949;v22209 v22787 v22940 v2330\
    9 v25897 v26809 v30473 v30959 v26299 v30554 v27084 v31056 v30554 v36841 v36885 v37951;v22210 v\
    22786 v22941 v23308 v25895 v26807 v30471 v30957 v26301 v30553 v27085 v31055 v30556 v36838 v368\
    83 v37947"

/-- Consecutive entries of Row019From000Witnesses, part 0. -/
noncomputable def Row019From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v18268/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.\
    Mask\
    Moves.Part0001.maskMove192 v18696/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove226 v19177/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove251 v19698/EN.Certificate.ReplayGluingRows.Block058.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v19177/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v19698/EN.Certificate.ReplayGluingR\
    ows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v20871/EN.Certificate.Repla\
    yGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v21011/EN.Certifica\
    te.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v25713/EN.C\
    ertificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463 v25\
    940/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e493 v26254/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004\
    .maskMove517 v26947/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0004.maskMove541 v26254/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0004.maskMove564 v26947/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0004.maskMove583 v30382/EN.Certificate.ReplayGluingRows.Block058.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0004.maskMove617 v30845/EN.Certificate.ReplayGluingRows.Block058.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove665;v18256/EN.Certificate.ReplayGluingRows.Bl\
    ock058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193 v18682/EN.Certificate.ReplayGluin\
    gRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v19156/EN.Certificate.Rep\
    layGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v19674/EN.Certifi\
    cate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v19147/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v\
    19664/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove335 v20860/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove368 v20998/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove421 v25699/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove464 v25924/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove494 v26239/EN.Certificate.ReplayGluingRows.Block058.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v26920/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v26220/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v26909/EN.Certificate.ReplayGlu\
    ingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v30369/EN.Certificate.R\
    eplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove619 v30830/EN.Certi\
    ficate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove667;v18263/\
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove19\
    2 v18690/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove226 v19164/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove251 v19683/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove281 v19171/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove315 v19691/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove335 v20867/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v21006/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v25707/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463 v25933/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v26230/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v26930/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v262\
    47/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    564 v26939/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove583 v30377/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove618 v30839/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove666;v18269/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove193 v18698/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove227 v19182/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v19704/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v19179/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v19701/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v20873/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v21014/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v2\
    5715/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve464 v25943/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove494 v26260/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove517 v26953/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove541 v26256/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove564 v26951/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v30384/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove619 v30848/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove667;v18270/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193 v18699/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v19181/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v19703/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 \
    v19180/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move315 v19702/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove335 v20872/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove369 v21013/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove422 v25714/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove464 v25942/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v26258/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v26952/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v26257/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v26950/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v30383/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove620 v30847\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove66\
    8;v28272/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove198 v28357/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove230 v31318/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove258 v31659/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove288 v28578/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove319 v28831/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v32889/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v33005/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v37215/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v37301/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v38895/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v390\
    11/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    546 v37301/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove567 v37429/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove588 v39493/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove624 v39675/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove673;v28273/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove198 v28342/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v31323/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v31665/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v28563/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v28816/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v32874/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v3\
    2990/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve431 v37216/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove468 v37283/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove498 v38896/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove520 v38990/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove546 v37283/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove567 v37418/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v39472/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v39654/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove673;v28261/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v28318/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v31322/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 \
    v31664/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move288 v28539/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove319 v28782/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove339 v32858/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove378 v32974/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove431 v37210/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove470 v37275/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v38889/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v38981/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v37266/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove567 v37411/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove587 v39463\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove62\
    4 v39645/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove673;v28276/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove198 v28359/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove230 v31324/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove258 v31666/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove288 v28580/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v28833/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v32892/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v33008/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v37217/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v37305/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v388\
    98/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    520 v39016/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove546 v37305/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove567 v37432/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove588 v39498/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove624 v39680/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove673;v28268/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v28335/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v31322/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v31664/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v28556/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v28809/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v3\
    2858/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve379 v32974/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove432 v37210/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove471 v37266/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove498 v38880/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove521 v38971/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v37275/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove567 v37411/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v39442/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v39624/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove673"

/-- Consecutive entries of Row019From000Witnesses, part 1. -/
noncomputable def Row019From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v22205/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v22781/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 \
    v22937/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move268 v23304/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove298 v25892/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove322 v26803/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove342 v30470/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove384 v30955/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v26298/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v30549/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v27082/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v31050/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v30549/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v36836\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove59\
    3 v36882/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove627 v37945/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove677;v22192/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove206 v22766/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove234 v22926/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove268 v23291/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v25868/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v26776/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v30459/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v30942/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v26293/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v305\
    32/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    502 v27065/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove524 v31031/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove550 v30532/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove570 v36819/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove593 v36866/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove628 v37927/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove678;v22208/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v22785/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v22941/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v23308/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v25893/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v2\
    6804/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve342 v30471/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove385 v30957/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove438 v26301/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove475 v30556/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove502 v27089/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v31058/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v30553/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v36838/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v36887/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove628 v37949/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove678;v22209/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 \
    v22787/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move234 v22940/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove268 v23309/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove298 v25897/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove322 v26809/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove342 v30473/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v30959/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v26299/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v30554/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v27084/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v31056/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v30554\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove57\
    0 v36841/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove593 v36885/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove627 v37951/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove677;v22210/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove206 v22786/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove234 v22941/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v23308/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v25895/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v26807/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v30471/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v30957/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v263\
    01/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    476 v30553/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove502 v27085/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove524 v31055/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove550 v30556/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove570 v36838/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove593 v36883/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove628 v37947/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove678"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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

end EN.Certificate.ReplayGluingRows.Block058.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block058.Rows016From000

open EN.Certificate.ReplayGluingRows.Block058
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v18253 v18679 v19144 v19661 v19144 v19661 v20858 v20996 v25696 v25921 v262\
    18 v26906 v26218 v26906 v30367 v30828;v18254 v18680 v19145 v19662 v19155 v19673 v20859 v20997 \
    v25697 v25922 v26217 v26907 v26238 v26919 v30368 v30829;v18259 v18686 v19152 v19670 v19158 v19\
    677 v20864 v21003 v25703 v25929 v26226 v26915 v26241 v26924 v30373 v30835;v18260 v18687 v1915\
    1 v19669 v19159 v19678 v20863 v21002 v25702 v25928 v26224 v26914 v26242 v26923 v30372 v30834;v\
    28258 v28348 v31311 v31651 v28569 v28822 v32880 v32996 v37207 v37290 v38877 v38998 v37296 v374\
    24 v39480 v39662;v28261 v28340 v31316 v31657 v28561 v28814 v32872 v32988 v37210 v37281 v38880 \
    v38988 v37282 v37417 v39470 v39652;v28259 v28316 v31315 v31656 v28537 v28780 v32856 v32972 v37\
    209 v37273 v38879 v38979 v37265 v37410 v39461 v39643;v28264 v28350 v31317 v31658 v28571 v2882\
    4 v32883 v32999 v37211 v37294 v38882 v39003 v37300 v37428 v39485 v39667;v28260 v28333 v31315 v\
    31656 v28554 v28807 v32856 v32972 v37208 v37264 v38878 v38969 v37274 v37409 v39440 v39622;v221\
    84 v22757 v22919 v23283 v25877 v26786 v30459 v30942 v26285 v30522 v27055 v31020 v30541 v36827 \
    v36866 v37927;v22182 v22755 v22917 v23281 v25866 v26774 v30457 v30940 v26284 v30520 v27053 v31\
    018 v30531 v36818 v36864 v37925;v22187 v22761 v22923 v23287 v25878 v26787 v30462 v30946 v2629\
    0 v30529 v27062 v31028 v30545 v36831 v36874 v37934;v22188 v22763 v22922 v23288 v25882 v26792 v\
    30464 v30948 v26286 v30527 v27057 v31026 v30546 v36835 v36870 v37936;v22189 v22762 v22923 v232\
    87 v25880 v26790 v30462 v30946 v26288 v30526 v27058 v31025 v30548 v36829 v36868 v37932"

/-- Consecutive entries of Row020From000Witnesses, part 0. -/
noncomputable def Row020From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v18253/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .Mas\
    kMoves.Part0001.maskMove192 v18679/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove226 v19144/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove251 v19661/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v19144/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v19661/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v20858/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v20996/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v25696/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463 v2\
    5921/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve493 v26218/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove517 v26906/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove541 v26218/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove564 v26906/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove583 v30367/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove617 v30828/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove665;v18254/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192 v18680/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v19145/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v19662/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v19155/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 \
    v19673/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move335 v20859/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove367 v20997/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove420 v25697/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove463 v25922/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove493 v26217/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v26907/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v26238/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v26919/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v30368/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove618 v30829/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove666;v18259\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove19\
    2 v18686/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove226 v19152/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove251 v19670/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove281 v19158/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove315 v19677/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove335 v20864/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v21003/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v25703/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463 v25929/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v26226/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v26915/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v262\
    41/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    564 v26924/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove583 v30373/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove617 v30835/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove665;v18260/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove192 v18687/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove226 v19151/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v19669/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v19159/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v19678/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v20863/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v21002/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v2\
    5702/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve463 v25928/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove493 v26224/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove517 v26914/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove541 v26242/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove564 v26923/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v30372/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove618 v30834/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove666;v28258/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v28348/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v31311/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v31651/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 \
    v28569/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move319 v28822/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove339 v32880/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove378 v32996/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove431 v37207/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove469 v37290/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v38877/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v38998/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v37296/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove567 v37424/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v39480/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v39662\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove67\
    3;v28261/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove198 v28340/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove230 v31316/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove258 v31657/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove288 v28561/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove319 v28814/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v32872/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v32988/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v37210/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v37281/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v38880/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v389\
    88/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    546 v37282/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove567 v37417/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove588 v39470/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove624 v39652/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove673;v28259/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove198 v28316/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v31315/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v31656/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v28537/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v28780/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v32856/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v3\
    2972/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve431 v37209/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove469 v37273/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove498 v38879/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove520 v38979/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove546 v37265/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove567 v37410/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove587 v39461/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v39643/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove673;v28264/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v28350/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v31317/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 \
    v31658/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move288 v28571/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove319 v28824/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove339 v32883/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove378 v32999/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove431 v37211/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v37294/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v38882/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v39003/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v37300/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove567 v37428/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v39485\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove62\
    4 v39667/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove673;v28260/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove198 v28333/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove230 v31315/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove259 v31656/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove289 v28554/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v28807/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v32856/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v32972/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v37208/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v37264/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v388\
    78/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    520 v38969/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove546 v37274/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove567 v37409/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove588 v39440/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove624 v39622/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove673;v22184/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v22757/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v22919/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v23283/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v25877/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v26786/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v3\
    0459/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve384 v30942/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove437 v26285/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove476 v30522/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove502 v27055/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove524 v31020/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v30541/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v36827/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove593 v36866/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove627 v37927/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove677"

/-- Consecutive entries of Row020From000Witnesses, part 1. -/
noncomputable def Row020From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v22182/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v22755/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 \
    v22917/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move268 v23281/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove298 v25866/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove322 v26774/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove342 v30457/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove384 v30940/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v26284/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476 v30520/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v27053/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v31018/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v30531/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v36818\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove59\
    3 v36864/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove627 v37925/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove677;v22187/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove206 v22761/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove234 v22923/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove268 v23287/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v25878/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v26787/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v30462/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v30946/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v26290/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476 v305\
    29/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    502 v27062/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove524 v31028/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove550 v30545/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove570 v36831/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove593 v36874/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove627 v37934/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove677;v22188/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v22763/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v22922/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v23288/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v25882/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v2\
    6792/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve342 v30464/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove384 v30948/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove437 v26286/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove476 v30527/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove502 v27057/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v31026/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v30546/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v36835/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove593 v36870/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove627 v37936/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove677;v22189/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 \
    v22762/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move234 v22923/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove269 v23287/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove299 v25880/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove322 v26790/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove342 v30462/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v30946/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v26288/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476 v30526/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v27058/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v31025/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v30548\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove57\
    0 v36829/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove593 v36868/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove627 v37932/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove677"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
    ";;;;;;;;;;;;;;;;;;;;;v18262 v18689 v19163 v19682 v19163 v19682 v20866 v21005 v25706 v25932 v26\
    229 v26929 v26229 v26929 v30376 v30838;v18264 v18692 v19176 v19697 v19166 v19686 v20870 v2101\
    0 v25709 v25936 v26253 v26945 v26232 v26934 v30380 v30843;v18265 v18693 v19175 v19696 v19167 v\
    19687 v20869 v21009 v25708 v25935 v26251 v26944 v26233 v26933 v30379 v30842;v28266 v28353 v313\
    19 v31660 v28574 v28827 v32885 v33001 v37207 v37296 v38887 v39005 v37290 v37424 v39487 v39669;\
    v28268 v28341 v31329 v31672 v28562 v28815 v32873 v32989 v37210 v37282 v38889 v38989 v37281 v37\
    417 v39471 v39653;v28260 v28317 v31328 v31671 v28538 v28781 v32857 v32973 v37208 v37274 v3888\
    8 v38980 v37264 v37409 v39462 v39644;v28271 v28355 v31330 v31673 v28576 v28829 v32888 v33004 v\
    37211 v37300 v38891 v39010 v37294 v37428 v39492 v39674;v28267 v28334 v31328 v31671 v28555 v288\
    08 v32857 v32973 v37209 v37265 v38879 v38970 v37273 v37410 v39441 v39623;v22199 v22774 v22932 \
    v23298 v25885 v26795 v30466 v30950 v26285 v30541 v27074 v31041 v30522 v36827 v36876 v37938;v22\
    191 v22765 v22925 v23290 v25867 v26775 v30458 v30941 v26284 v30531 v27064 v31030 v30520 v3681\
    8 v36865 v37926;v22202 v22778 v22936 v23302 v25886 v26796 v30467 v30952 v26288 v30548 v27081 v\
    31049 v30526 v36829 v36881 v37942;v22203 v22780 v22935 v23303 v25890 v26801 v30469 v30954 v262\
    86 v30546 v27076 v31047 v30527 v36835 v36879 v37944;v22204 v22779 v22936 v23302 v25888 v26799 \
    v30467 v30952 v26290 v30545 v27077 v31046 v30529 v36831 v36877 v37940"

/-- Consecutive entries of Row021From000Witnesses, part 0. -/
noncomputable def Row021From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v18262/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.Ma\
    skMoves.Part0001.maskMove192 v18689/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove226 v19163/EN.Certificate.ReplayGluingRows.Block058.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove251 v19682/EN.Certificate.ReplayGluingRows.Block058.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v19163/EN.Certificate.ReplayGluingRows.Bl\
    ock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v19682/EN.Certificate.ReplayGluin\
    gRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v20866/EN.Certificate.Rep\
    layGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v21005/EN.Certifi\
    cate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v25706/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463 v\
    25932/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove493 v26229/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    04.maskMove517 v26929/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0004.maskMove541 v26229/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0004.maskMove564 v26929/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0004.maskMove583 v30376/EN.Certificate.ReplayGluingRows.Block058.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0004.maskMove617 v30838/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove665;v18264/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193 v18692/EN.Certificate.ReplayGlu\
    ingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v19176/EN.Certificate.R\
    eplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v19697/EN.Certi\
    ficate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v19166/\
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    5 v19686/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove335 v20870/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove368 v21010/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove421 v25709/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove464 v25936/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove494 v26253/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v26945/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v26232/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v26934/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v30380/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove619 v30843/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove667;v182\
    65/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    193 v18693/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove227 v19175/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove251 v19696/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove281 v19167/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove315 v19687/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove335 v20869/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v21009/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v25708/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464 v25935/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v26251/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v26944/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v2\
    6233/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve564 v26933/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove583 v30379/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove619 v30842/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove667;v28266/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove198 v28353/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v31319/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v31660/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v28574/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v28827/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v32885/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v33001/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 \
    v37207/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move468 v37296/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove498 v38887/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove520 v39005/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove546 v37290/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove567 v37424/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove587 v39487/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v39669/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove673;v28268/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v28341/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v31329/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v31672\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    8 v28562/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove319 v28815/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove339 v32873/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove378 v32989/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove431 v37210/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove468 v37282/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v38889/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v38989/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v37281/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove567 v37417/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove587 v39471/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v396\
    53/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    673;v28260/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove199 v28317/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove230 v31328/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove258 v31671/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove288 v28538/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove319 v28781/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v32857/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v32973/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v37208/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v37274/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v38888/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v3\
    8980/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve546 v37264/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove567 v37409/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove587 v39462/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove624 v39644/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove673;v28271/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v28355/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v31330/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v31673/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v28576/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v28829/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v32888/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 \
    v33004/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move431 v37211/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove468 v37300/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove498 v38891/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove520 v39010/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove546 v37294/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove567 v37428/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove587 v39492/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v39674/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove673;v28267/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v28334/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v31328\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove25\
    9 v31671/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove289 v28555/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove319 v28808/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove339 v32857/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove379 v32973/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove432 v37209/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v37265/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v38879/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v38970/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v37273/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove567 v37410/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v394\
    41/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    624 v39623/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove673;v22199/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove206 v22774/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove234 v22932/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove268 v23298/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove298 v25885/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v26795/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v30466/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v30950/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v26285/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v30541/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v2\
    7074/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve524 v31041/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove550 v30522/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove570 v36827/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove592 v36876/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove627 v37938/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove677;v22191/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v22765/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v22925/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v23290/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v25867/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v26775/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 \
    v30458/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move385 v30941/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove438 v26284/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove475 v30531/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove502 v27064/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove524 v31030/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v30520/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v36818/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v36865/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove628 v37926/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove678"

/-- Consecutive entries of Row021From000Witnesses, part 1. -/
noncomputable def Row021From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v22202/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v22778\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove23\
    4 v22936/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove268 v23302/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove298 v25886/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove322 v26796/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove342 v30467/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove385 v30952/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v26288/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v30548/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v27081/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v31049/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v30526/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v368\
    29/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    592 v36881/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove628 v37942/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove678;v22203/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove206 v22780/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove234 v22935/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove268 v23303/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v25890/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v26801/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v30469/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v30954/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v26286/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v3\
    0546/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve502 v27076/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove524 v31047/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove550 v30527/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove570 v36835/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove592 v36879/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove627 v37944/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove677;v22204/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v22779/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v22936/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v23302/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v25888/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 \
    v26799/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move342 v30467/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove387 v30952/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove440 v26290/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove475 v30545/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove502 v27077/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v31046/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v30529/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v36831/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v36877/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove628 v37940/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove678"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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

end EN.Certificate.ReplayGluingRows.Block058.Rows016From000
end
