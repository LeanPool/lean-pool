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
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Replay.Keys.P076

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block076.Rows016From000

open EN.Certificate.ReplayGluingRows.Block076
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v21096 v33330 v21181 v33575 v21181 v33575 v21398 v34416 v21130 v33368 v2\
    1227 v33653 v21227 v33653 v21415 v34454;v21098 v33311 v21177 v33535 v21184 v33560 v21393 v3440\
    0 v21120 v33349 v21209 v33613 v21221 v33638 v21410 v34438;v23656 v32622 v33316 v39162 v23718 v\
    32754 v33564 v39318 v23796 v32885 v33420 v39487 v23864 v33001 v33720 v39669;v23659 v32623 v333\
    22 v39165 v23719 v32755 v33568 v39321 v23797 v32886 v33424 v39490 v23865 v33002 v33724 v39672;\
    v23660 v32626 v33319 v39167 v23721 v32758 v33566 v39323 v23798 v32888 v33422 v39492 v23866 v33\
    004 v33722 v39674;v23649 v32615 v33306 v39154 v23713 v32747 v33557 v39310 v23792 v32879 v3341\
    3 v39479 v23860 v32995 v33713 v39661;v23661 v32624 v33320 v39163 v23720 v32756 v33565 v39319 v\
    23797 v32886 v33421 v39488 v23865 v33002 v33721 v39670;v33316 v41134 v36160 v42118 v33564 v411\
    81 v36413 v42387 v33420 v41262 v36213 v42221 v33720 v41353 v36451 v42452;v33327 v41132 v36152 \
    v42114 v33572 v41183 v36407 v42365 v33428 v41257 v36196 v42176 v33728 v41348 v36445 v42430;v33\
    328 v41140 v36163 v42119 v33573 v41177 v36414 v42384 v33429 v41253 v36214 v42218 v33729 v4134\
    4 v36452 v42449;v33325 v41142 v36144 v42121 v33571 v41185 v36399 v42372 v33427 v41260 v36187 v\
    42185 v33727 v41351 v36437 v42437;v33307 v41139 v36155 v42120 v33558 v41171 v36410 v42377 v334\
    14 v41242 v36210 v42211 v33714 v41333 v36448 v42442"

/-- Consecutive entries of Row022From000Witnesses, part 0. -/
noncomputable def Row022From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v21096/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.M\
    askMoves.Part0001.maskMove196 v33330/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove233 v21181/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v33575/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v21181/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v33575/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v21398/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v34416/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v21130/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 \
    v33368/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move488 v21227/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove514 v33653/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove537 v21227/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove561 v33653/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove593 v21415/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove631 v34454/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove673;v21098/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195 v33311/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v21177/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v33535/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v21184\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    7 v33560/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove338 v21393/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove377 v34400/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove423 v21120/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove454 v33349/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove487 v21209/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove514 v33613/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove537 v21221/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove561 v33638/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove593 v21410/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove632 v34438/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove676;v236\
    56/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    204 v32622/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove236 v33316/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove269 v39162/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove291 v23718/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove320 v32754/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove341 v33564/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v39318/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v23796/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462 v32885/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v33420/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v39487/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v2\
    3864/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve568 v33001/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove598 v33720/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove637 v39669/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove681;v23659/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove206 v32623/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v33322/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v39165/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v23719/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v32755/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v33568/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v39321/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 \
    v23797/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move464 v32886/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove493 v33424/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove518 v39490/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove541 v23865/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove570 v33002/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v33724/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove637 v39672/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove681;v23660/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v32626/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v33319/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v39167\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    1 v23721/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove321 v32758/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove341 v33566/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove382 v39323/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove428 v23798/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove464 v32888/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v33422/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v39492/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v23866/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v33004/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v33722/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove637 v396\
    74/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    681;v23649/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove206 v32615/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove236 v33306/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove269 v39154/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove291 v23713/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove321 v32747/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v33557/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v39310/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v23792/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464 v32879/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v33413/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v3\
    9479/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve541 v23860/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove570 v32995/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove598 v33713/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove637 v39661/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove681;v23661/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v32624/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v33320/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v39163/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v23720/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v32756/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v33565/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 \
    v39319/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move428 v23797/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove465 v32886/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove494 v33421/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove518 v39488/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove541 v23865/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v33002/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove599 v33721/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove637 v39670/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove681;v33316/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v41134/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v36160\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    3 v42118/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove296 v33564/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove326 v41181/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove345 v36413/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove386 v42387/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove432 v33420/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v41262/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v36213/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v42221/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v33720/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v41353/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602 v364\
    51/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    640 v42452/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove685;v33327/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove213 v41132/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove243 v36152/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove273 v42114/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove297 v33572/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v41183/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v36407/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v42365/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v33428/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v41257/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v3\
    6196/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve522 v42176/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove546 v33728/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove580 v41348/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove602 v36445/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove641 v42430/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove686;v33328/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v41140/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v36163/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v42119/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v33573/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v41177/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 \
    v36414/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move388 v42384/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove432 v33429/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove469 v41253/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove498 v36214/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove523 v42218/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v33729/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v41344/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602 v36452/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove642 v42449/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove685"

/-- Consecutive entries of Row022From000Witnesses, part 1. -/
noncomputable def Row022From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v33325/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v41142\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove24\
    2 v36144/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove275 v42121/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove297 v33571/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove326 v41185/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove345 v36399/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove389 v42372/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v33427/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v41260/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v36187/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v42185/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v33727/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v413\
    51/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    602 v36437/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove643 v42437/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove686;v33307/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove213 v41139/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove244 v36155/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove275 v42120/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v33558/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v41171/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v36410/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v42377/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v33414/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v4\
    1242/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve498 v36210/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove523 v42211/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove546 v33714/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove580 v41333/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove602 v36448/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove642 v42442/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove685"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
    ";;;;;;;;;;;;;;;;;;;;;;;v21097 v33308 v21175 v33532 v21175 v33532 v21390 v34396 v21117 v33\
      346 v21207 v33610 v21207 v33610 v21407 v34434;v23658 v32601 v33318 v39128 v23708 v32733 \
      v33543 v39284 v23788 v32867 v33399 v39453 v23856 v32983 v33699 v39635;v23659 v32602 v333\
      22 v39131 v23709 v32734 v33547 v39287 v23789 v32868 v33403 v39456 v23857 v32984 v33703 v\
      39638;v23661 v32605 v33320 v39133 v23711 v32737 v33545 v39289 v23790 v32870 v33401 v3945\
      8 v23858 v32986 v33701 v39640;v23651 v32599 v33309 v39126 v23706 v32731 v33541 v39282 v2\
      3786 v32865 v33397 v39451 v23854 v32981 v33697 v39633;v23660 v32603 v33319 v39129 v2371\
      0 v32735 v33544 v39285 v23789 v32868 v33400 v39454 v23857 v32984 v33700 v39636;v33318 v4\
      1133 v36162 v42111 v33550 v41164 v36407 v42357 v33406 v41217 v36207 v42194 v33706 v4130\
      8 v36445 v42422;v33327 v41131 v36152 v42109 v33554 v41162 v36404 v42351 v33410 v41215 v3\
      6193 v42170 v33710 v41306 v36442 v42416;v33328 v41130 v36163 v42112 v33555 v41161 v3640\
      8 v42355 v33411 v41214 v36208 v42192 v33711 v41305 v36446 v42420;v33326 v41132 v36146 v4\
      2114 v33553 v41163 v36397 v42352 v33409 v41216 v36185 v42179 v33709 v41307 v36435 v42417\
      \x3bv33310 v41128 v36157 v42113 v33549 v41159 v36405 v42353 v33405 v41212 v36205 v42190 \
      v33705 v41303 v36443 v42418"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v21097/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove200 v33308/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove233 v21175/EN.Certificate.ReplayGluingRows.Block076.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v33532/EN.Certificate.ReplayGluingRows.Block076\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v21175/EN.Certificate.ReplayGluingRows.\
    Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v33532/EN.Certificate.ReplayGlu\
    ingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v21390/EN.Certificate.R\
    eplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v34396/EN.Certi\
    ficate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v21117/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove45\
    5 v33346/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove488 v21207/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove514 v33610/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove537 v21207/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove561 v33610/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove593 v21407/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove630 v34434/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove673;v23658/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v32601/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v33318/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v39128/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v237\
    08/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    321 v32733/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove341 v33543/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove382 v39284/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove428 v23788/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove464 v32867/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove493 v33399/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v39453/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v23856/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v32983/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v33699/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove637 v39635/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove681;v2\
    3659/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve207 v32602/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove236 v33322/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove270 v39131/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove291 v23709/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove321 v32734/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v33547/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v39287/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v23789/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464 v32868/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v33403/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v39456/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 \
    v23857/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move570 v32984/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove598 v33703/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove637 v39638/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove681;v23661/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove207 v32605/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v33320/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v39133/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v23711/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v32737/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v33545/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v39289\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove42\
    8 v23790/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove464 v32870/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove493 v33401/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove518 v39458/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove541 v23858/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove570 v32986/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v33701/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove637 v39640/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove681;v23651/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v32599/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v33309/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v391\
    26/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    291 v23706/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove321 v32731/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove341 v33541/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove382 v39282/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove428 v23786/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove464 v32865/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove493 v33397/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 v39451/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v23854/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v32981/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v33697/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove637 v3\
    9633/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve681;v23660/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove207 v32603/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove236 v33319/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove270 v39129/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove291 v23710/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v32735/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v33544/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v39285/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v23789/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465 v32868/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove494 v33400/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove518 \
    v39454/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move541 v23857/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove571 v32984/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove599 v33700/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove637 v39636/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove681;v33318/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v41133/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v36162/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v42111/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v33550/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v41164/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v36407\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove38\
    8 v42357/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove432 v33406/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove469 v41217/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove498 v36207/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove523 v42194/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove546 v33706/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v41308/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602 v36445/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove642 v42422/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove685;v33327/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v41131/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v361\
    52/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    274 v42109/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove297 v33554/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove326 v41162/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove346 v36404/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove388 v42351/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove432 v33410/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v41215/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v36193/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove522 v42170/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v33710/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v41306/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602 v3\
    6442/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve642 v42416/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove685;v33328/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove214 v41130/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove245 v36163/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove276 v42112/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v33555/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v41161/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v36408/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v42355/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v33411/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v41214/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 \
    v36208/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move523 v42192/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove546 v33711/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove580 v41305/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove602 v36446/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove642 v42420/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove685;v33326/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v41132/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v36146/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v42114/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v33553/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v41163\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    6 v36397/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove389 v42352/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove432 v33409/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove469 v41216/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove498 v36185/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove523 v42179/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v33709/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v41307/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602 v36435/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove643 v42417/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove685;v33310/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v411\
    28/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    245 v36157/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove275 v42113/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove296 v33549/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove326 v41159/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove346 v36405/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove388 v42353/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v33405/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v41212/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v36205/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v42190/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v33705/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580 v4\
    1303/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve602 v36443/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove642 v42418/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove685"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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

end EN.Certificate.ReplayGluingRows.Block076.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block076.Rows024From000

open EN.Certificate.ReplayGluingRows.Block076
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v24221 v26438 v26616 v28253 v26616 v28253 v35162 v35193 v26993 v36790 \
    v30990 v37890 v30990 v37890 v38016 v43665;v24222 v26439 v26619 v28239 v26617 v28199 v35145 v35\
    176 v26995 v36791 v30994 v37895 v30992 v37891 v38018 v43667;v24223 v26440 v26618 v28244 v2662\
    0 v28248 v35161 v35192 v26994 v36792 v30991 v37894 v30993 v37896 v38017 v43668;v24214 v26430 v\
    26608 v28251 v26599 v28209 v35151 v35182 v26985 v36781 v30984 v37883 v30977 v37875 v38012 v436\
    60;v24224 v26442 v26623 v28254 v26622 v28233 v35158 v35189 v26997 v36794 v30994 v37895 v30995 \
    v37893 v38018 v43667;v32606 v37089 v33212 v37204 v39144 v40952 v40398 v41545 v33425 v39493 v33\
    725 v39675 v39909 v44382 v40495 v44505;v32609 v37090 v33194 v37201 v39147 v40953 v40386 v4154\
    4 v33407 v39472 v33707 v39654 v39912 v44364 v40486 v44494;v32612 v37076 v33215 v37189 v39149 v\
    40921 v40400 v41511 v33428 v39497 v33728 v39679 v39914 v44384 v40497 v44507;v32607 v37068 v331\
    67 v37183 v39145 v40946 v40369 v41539 v33380 v39442 v33669 v39624 v39910 v44354 v40471 v44487;\
    v32598 v37086 v33207 v37203 v39125 v40931 v40392 v41529 v33420 v39487 v33720 v39669 v39894 v44\
    371 v40491 v44500"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v24221/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove215 v26438/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove246 v26616/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v28253/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v26616/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v28253/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v35162/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v35193/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v26993\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove47\
    1 v36790/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove499 v30990/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove524 v37890/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove547 v30990/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove581 v37890/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove603 v38016/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove644 v43665/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove687;v24222/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove216 v26439/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v26619/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v28239/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v266\
    17/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    327 v28199/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove347 v35145/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove392 v35176/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove436 v26995/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove471 v36791/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove500 v30994/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v37895/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v30992/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove581 v37891/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove603 v38018/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove646 v43667/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove689;v2\
    4223/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve215 v26440/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove246 v26618/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove277 v28244/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove298 v26620/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove327 v28248/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v35161/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v35192/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v26994/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove470 v36792/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v30991/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v37894/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 \
    v30993/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move581 v37896/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove603 v38017/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove645 v43668/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove688;v24214/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove216 v26430/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v26608/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v28251/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v26599/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v28209/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v35151/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v35182\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove43\
    6 v26985/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove471 v36781/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove500 v30984/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove524 v37883/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove547 v30977/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove581 v37875/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove603 v38012/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove646 v43660/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove689;v24224/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove216 v26442/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v26623/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v282\
    54/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    298 v26622/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove327 v28233/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove347 v35158/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove393 v35189/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove437 v26997/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove470 v36794/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v30994/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v37895/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v30995/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove581 v37893/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove603 v38018/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove648 v4\
    3667/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve691;v32606/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove217 v37089/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove248 v33212/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove278 v37204/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove299 v39144/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v40952/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v40398/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v41545/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v33425/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v39493/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v33725/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 \
    v39675/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move549 v39909/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove583 v44382/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove605 v40495/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove650 v44505/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove693;v32609/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v37090/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v33194/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v37201/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v39147/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v40953/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v40386\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    4 v41544/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove438 v33407/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove472 v39472/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove501 v33707/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove526 v39654/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove549 v39912/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v44364/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605 v40486/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove650 v44494/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove693;v32612/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v37076/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v332\
    15/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    278 v37189/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove299 v39149/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove328 v40921/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove348 v40400/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove395 v41511/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove439 v33428/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v39497/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v33728/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v39679/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v39914/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v44384/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605 v4\
    0497/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve651 v44507/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove694;v32607/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove217 v37068/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove248 v33167/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove278 v37183/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v39145/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v40946/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v40369/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v41539/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v33380/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v39442/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 \
    v33669/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move526 v39624/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove549 v39910/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove583 v44354/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove605 v40471/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove650 v44487/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove693;v32598/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v37086/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v33207/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v37203/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v39125/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v40931\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    8 v40392/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove395 v41529/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove439 v33420/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove472 v39487/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove501 v33720/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove526 v39669/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v39894/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v44371/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605 v40491/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove651 v44500/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove694"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;v24226 v26444 v26626 v28195 v26626 v28195 v35141 v35172 v27006 v3679\
    8 v31003 v37902 v31003 v37902 v38024 v43674;v24227 v26445 v26625 v28196 v26638 v28237 v35144 v\
    35175 v27000 v36797 v30997 v37901 v31009 v37919 v38021 v43676;v24216 v26432 v26609 v28198 v266\
    02 v28205 v35142 v35173 v26989 v36784 v30986 v37884 v30981 v37880 v38015 v43663;v24230 v26449 \
    v26630 v28200 v26640 v28229 v35143 v35174 v27008 v36802 v31006 v37904 v31015 v37913 v38026 v43\
    675;v32610 v37060 v33213 v37138 v39150 v40941 v40400 v41511 v33426 v39494 v33726 v39676 v3991\
    5 v44385 v40497 v44507;v32628 v37060 v33195 v37136 v39171 v40941 v40388 v41510 v33408 v39473 v\
    33708 v39655 v39933 v44367 v40488 v44496;v32634 v37057 v33219 v37133 v39180 v40916 v40406 v415\
    04 v33432 v39502 v33732 v39684 v39938 v44393 v40501 v44514;v32617 v37056 v33168 v37132 v39158 \
    v40939 v40371 v41508 v33381 v39443 v33670 v39625 v39922 v44358 v40473 v44489;v32602 v37059 v33\
    208 v37137 v39131 v40926 v40395 v41506 v33421 v39488 v33721 v39670 v39900 v44374 v40494 v44503"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v24226/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove215 v26444/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove246 v26626/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v28195/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v26626/EN.Certificate.ReplayGluingRow\
    s.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v28195/EN.Certificate.ReplayG\
    luingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v35141/EN.Certificate\
    .ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v35172/EN.Cer\
    tificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v2700\
    6/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove4\
    71 v36798/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.m\
    askMove499 v31003/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0004.maskMove524 v37902/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0004.maskMove547 v31003/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0004.maskMove581 v37902/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0004.maskMove603 v38024/EN.Certificate.ReplayGluingRows.Block076.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0005.maskMove644 v43674/EN.Certificate.ReplayGluingRows.Bloc\
    k076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove687;v24227/EN.Certificate.ReplayGluingR\
    ows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v26445/EN.Certificate.Repla\
    yGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v26625/EN.Certifica\
    te.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v28196/EN.C\
    ertificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v26\
    638/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e327 v28237/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove347 v35144/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove391 v35175/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove435 v27000/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove470 v36797/EN.Certificate.ReplayGluingRows.Block076.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove499 v30997/EN.Certificate.ReplayGluingRows.Block076.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v37901/EN.Certificate.ReplayGluingRows.Bl\
    ock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v31009/EN.Certificate.ReplayGluin\
    gRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove581 v37919/EN.Certificate.Rep\
    layGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove603 v38021/EN.Certifi\
    cate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove645 v43676/EN\
    .Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove688;v\
    24216/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove216 v26432/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove247 v26609/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove277 v28198/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove298 v26602/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove327 v28205/EN.Certificate.ReplayGluingRows.Block076.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v35142/EN.Certificate.ReplayGluingRows.Block076\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v35173/EN.Certificate.ReplayGluingRows.\
    Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v26989/EN.Certificate.ReplayGlu\
    ingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471 v36784/EN.Certificate.R\
    eplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v30986/EN.Certi\
    ficate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v37884/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove54\
    7 v30981/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove581 v37880/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove603 v38015/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove646 v43663/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove689;v24230/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove215 v26449/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v26630/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v28200/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v26640/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v28229/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v35143/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v351\
    74/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    435 v27008/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove470 v36802/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove499 v31006/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove524 v37904/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove547 v31015/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove581 v37913/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove603 v38026/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove645 v43675/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove688;v32610/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v37060/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v33213/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v3\
    7138/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve299 v39150/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove328 v40941/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove348 v40400/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove394 v41511/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove438 v33426/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v39494/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v33726/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v39676/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v39915/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v44385/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605 v40497/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove650 \
    v44507/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move693;v32628/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove217 v37060/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove249 v33195/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove278 v37136/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove299 v39171/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v40941/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v40388/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v41510/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v33408/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v39473/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v33708\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove52\
    6 v39655/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove549 v39933/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove583 v44367/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove605 v40488/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove650 v44496/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove693;v32634/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v37057/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v33219/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v37133/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v39180/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v40916/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v404\
    06/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    394 v41504/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove438 v33432/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove472 v39502/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove501 v33732/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove526 v39684/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove549 v39938/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v44393/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605 v40501/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove650 v44514/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove693;v32617/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v37056/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v3\
    3168/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve278 v37132/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove299 v39158/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove328 v40939/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove348 v40371/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove394 v41508/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v33381/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v39443/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v33670/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v39625/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v39922/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v44358/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605 \
    v40473/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move650 v44489/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove693;v32602/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove217 v37059/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove248 v33208/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove278 v37137/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v39131/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v40926/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v40395/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v41506/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v33421/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v39488\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove50\
    1 v33721/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove526 v39670/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove549 v39900/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove583 v44374/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove605 v40494/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove651 v44503/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove694"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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

end EN.Certificate.ReplayGluingRows.Block076.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block076.Rows024From000

open EN.Certificate.ReplayGluingRows.Block076
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v24232 v26451 v26633 v28242 v26633 v28242 v35160 v35191 v26999 v3680\
    5 v30998 v37917 v30998 v37917 v38020 v43679;v24217 v26433 v26612 v28247 v26601 v28206 v35150 v\
    35181 v26986 v36783 v30987 v37889 v30978 v37879 v38013 v43664;v24233 v26453 v26645 v28249 v266\
    35 v28230 v35157 v35188 v27004 v36807 v31011 v37921 v31000 v37912 v38022 v43677;v32611 v37082 \
    v33214 v37194 v39148 v40950 v40399 v41542 v33427 v39498 v33727 v39680 v39913 v44386 v40496 v44\
    508;v32629 v37084 v33196 v37192 v39169 v40951 v40387 v41541 v33409 v39477 v33709 v39659 v3993\
    1 v44368 v40487 v44497;v32637 v37072 v33222 v37185 v39175 v40918 v40403 v41509 v33435 v39512 v\
    33735 v39694 v39935 v44395 v40499 v44516;v32618 v37063 v33169 v37179 v39156 v40943 v40370 v415\
    37 v33382 v39447 v33671 v39629 v39920 v44360 v40472 v44491;v32603 v37081 v33209 v37193 v39129 \
    v40928 v40393 v41527 v33422 v39492 v33722 v39674 v39898 v44375 v40492 v44504"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v24232/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove215 v26451/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove246 v26633/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v28242/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v26633/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v28242/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v35160/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v35191/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v269\
    99/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    471 v36805/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove499 v30998/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove524 v37917/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove547 v30998/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove581 v37917/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove603 v38020/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove644 v43679/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove687;v24217/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove216 v26433/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v26612/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v28247/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v2\
    6601/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve327 v28206/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove347 v35150/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove392 v35181/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove436 v26986/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove471 v36783/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v30987/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v37889/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v30978/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove581 v37879/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove603 v38013/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove646 v43664/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove689;\
    v24233/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move216 v26453/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove247 v26645/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove277 v28249/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove298 v26635/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove327 v28230/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v35157/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v35188/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v27004/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471 v36807/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v31011/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v37921\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove54\
    8 v31000/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove581 v37912/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove603 v38022/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove646 v43677/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove691;v32611/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove217 v37082/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v33214/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v37194/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v39148/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v40950/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v40399/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v415\
    42/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    438 v33427/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove472 v39498/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove501 v33727/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove526 v39680/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove549 v39913/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove583 v44386/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605 v40496/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove650 v44508/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove693;v32629/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v37084/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v33196/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v3\
    7192/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve299 v39169/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove328 v40951/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove348 v40387/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove394 v41541/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove438 v33409/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v39477/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v33709/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v39659/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v39931/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v44368/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605 v40487/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove650 \
    v44497/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move693;v32637/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove217 v37072/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove248 v33222/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove278 v37185/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove299 v39175/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v40918/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v40403/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v41509/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v33435/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v39512/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v33735\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove52\
    6 v39694/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove549 v39935/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove583 v44395/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove605 v40499/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove651 v44516/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove694;v32618/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v37063/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v33169/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v37179/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v39156/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v40943/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v403\
    70/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    394 v41537/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove438 v33382/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove472 v39447/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove501 v33671/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove526 v39629/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove549 v39920/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v44360/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605 v40472/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove650 v44491/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove693;v32603/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v37081/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v3\
    3209/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve278 v37193/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove299 v39129/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove328 v40928/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove348 v40393/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove395 v41527/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v33422/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v39492/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v33722/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v39674/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v39898/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v44375/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605 \
    v40492/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move651 v44504/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove694"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
    v35180 v26991 v36788 v30981 v37880 v30989 v37886 v38015 v43663;v32589 v37070 v33201 v37159 v39\
    135 v40947 v40392 v41529 v33414 v39480 v33714 v39662 v39902 v44377 v40491 v44500;v32592 v3706\
    8 v33192 v37157 v39138 v40946 v40385 v41528 v33405 v39470 v33705 v39652 v39905 v44363 v40485 v\
    44493;v32595 v37065 v33204 v37154 v39140 v40919 v40395 v41506 v33417 v39484 v33717 v39666 v399\
    07 v44379 v40494 v44503;v32590 v37064 v33165 v37153 v39136 v40944 v40368 v41526 v33378 v39440 \
    v33667 v39622 v39903 v44353 v40470 v44486;v32588 v37069 v33200 v37158 v39124 v40929 v40391 v41\
    524 v33413 v39479 v33713 v39661 v39893 v44370 v40490 v44499"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v24213/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0001.maskMove215 v26429/EN.Certificate.ReplayGluingRows.Block076.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v26598/EN.Certificate.ReplayGluing\
      Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v28208/EN.Certificat\
      e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v26598\
      /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
      Move327 v28208/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0002.maskMove347 v35148/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0003.maskMove390 v35179/EN.Certificate.ReplayGluingRows.Block076.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v26984/EN.Certificate.ReplayGluingRows\
      .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471 v36780/EN.Certificate.Re\
      playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v30976/EN.\
      Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
      524 v37874/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0004.maskMove547 v30976/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0004.maskMove581 v37874/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0004.maskMove603 v38011/EN.Certificate.ReplayGluingRows.Blo\
      ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove644 v43659/EN.Certificate.Replay\
      GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove687;v24220/EN.Cert\
      ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 \
      v26437/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      1.maskMove246 v26606/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0002.maskMove277 v28210/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0002.maskMove298 v26614/EN.Certificate.ReplayGluingRows.Block07\
      6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v28232/EN.Certificate.ReplayGlui\
      ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v35149/EN.Certific\
      ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v351\
      80/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
      skMove435 v26991/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0003.maskMove470 v36788/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0003.maskMove499 v30981/EN.Certificate.ReplayGluingRows.Block076.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v37880/EN.Certificate.ReplayGluingRo\
      ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v30989/EN.Certificate.\
      ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove581 v37886/E\
      N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
      ve603 v38015/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0005.maskMove647 v43663/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0005.maskMove690;v32589/EN.Certificate.ReplayGluingRows.Block076.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v37070/EN.Certificate.ReplayGluingRows.B\
      lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v33201/EN.Certificate.Repl\
      ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v37159/EN.Ce\
      rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
      9 v39135/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      002.maskMove328 v40947/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
      askMoves.Part0002.maskMove349 v40392/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
      b657caa4c1b7.MaskMoves.Part0003.maskMove394 v41529/EN.Certificate.ReplayGluingRows.Block\
      076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v33414/EN.Certificate.ReplayGl\
      uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v39480/EN.Certif\
      icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v3\
      3714/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
      maskMove526 v39662/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0004.maskMove549 v39902/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0004.maskMove583 v44377/EN.Certificate.ReplayGluingRows.Block076.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605 v40491/EN.Certificate.ReplayGluing\
      Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove650 v44500/EN.Certificat\
      e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove693;v32592\
      /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
      Move217 v37068/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0001.maskMove249 v33192/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0002.maskMove278 v37157/EN.Certificate.ReplayGluingRows.Block076.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v39138/EN.Certificate.ReplayGluingRows\
      .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v40946/EN.Certificate.Re\
      playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v40385/EN.\
      Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
      394 v41528/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0003.maskMove438 v33405/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0003.maskMove472 v39470/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v33705/EN.Certificate.ReplayGluingRows.Blo\
      ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v39652/EN.Certificate.Replay\
      GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v39905/EN.Cert\
      ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583 \
      v44363/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      4.maskMove605 v40485/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0005.maskMove650 v44493/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0005.maskMove693;v32595/EN.Certificate.ReplayGluingRows.Block07\
      6.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v37065/EN.Certificate.ReplayGlui\
      ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v33204/EN.Certific\
      ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v371\
      54/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
      skMove299 v39140/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0002.maskMove328 v40919/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0002.maskMove348 v40395/EN.Certificate.ReplayGluingRows.Block076.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v41506/EN.Certificate.ReplayGluingRo\
      ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v33417/EN.Certificate.\
      ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v39484/E\
      N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
      ve501 v33717/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0004.maskMove526 v39666/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0004.maskMove549 v39907/EN.Certificate.ReplayGluingRows.Block076.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v44379/EN.Certificate.ReplayGluingRows.B\
      lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605 v40494/EN.Certificate.Repl\
      ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove650 v44503/EN.Ce\
      rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove69\
      3;v32590/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove217 v37064/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove249 v33165/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
      b657caa4c1b7.MaskMoves.Part0002.maskMove278 v37153/EN.Certificate.ReplayGluingRows.Block\
      076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v39136/EN.Certificate.ReplayGl\
      uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v40944/EN.Certif\
      icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v4\
      0368/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
      maskMove394 v41526/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0003.maskMove438 v33378/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0003.maskMove472 v39440/EN.Certificate.ReplayGluingRows.Block076.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v33667/EN.Certificate.ReplayGluing\
      Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v39622/EN.Certificat\
      e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v39903\
      /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
      Move583 v44353/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0004.maskMove605 v40470/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0005.maskMove650 v44486/EN.Certificate.ReplayGluingRows.Block076.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove693;v32588/EN.Certificate.ReplayGluingRows\
      .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v37069/EN.Certificate.Re\
      playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v33200/EN.\
      Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
      278 v37158/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0002.maskMove299 v39124/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0002.maskMove328 v40929/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v40391/EN.Certificate.ReplayGluingRows.Blo\
      ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v41524/EN.Certificate.Replay\
      GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v33413/EN.Cert\
      ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 \
      v39479/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      3.maskMove501 v33713/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0004.maskMove526 v39661/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0004.maskMove549 v39893/EN.Certificate.ReplayGluingRows.Block07\
      6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v44370/EN.Certificate.ReplayGlui\
      ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605 v40490/EN.Certific\
      ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove650 v444\
      99/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
      skMove693"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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

end EN.Certificate.ReplayGluingRows.Block076.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block076.Rows024From000

open EN.Certificate.ReplayGluingRows.Block076
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v24236 v26458 v26650 v28234 v26650 v28234 v35155 v35186 v27013 v36\
    814 v31015 v37913 v31015 v37913 v38026 v43675;v32613 v37084 v33216 v37176 v39152 v40951 v4040\
    1 v41535 v33429 v39496 v33729 v39678 v39915 v44385 v40497 v44507;v32631 v37082 v33198 v37174 v\
    39173 v40950 v40389 v41534 v33411 v39475 v33711 v39657 v39933 v44367 v40488 v44496;v32640 v370\
    74 v33225 v37171 v39182 v40920 v40408 v41507 v33438 v39509 v33738 v39691 v39940 v44394 v40503 \
    v44515;v32620 v37066 v33171 v37170 v39160 v40945 v40372 v41532 v33384 v39445 v33673 v39627 v39\
    924 v44359 v40474 v44490;v32605 v37083 v33211 v37175 v39133 v40930 v40397 v41525 v33424 v3949\
    0 v33724 v39672 v39900 v44374 v40494 v44503"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v24236/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove215 v26458/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove246 v26650/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v28234/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v26650/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v28234/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v35155/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v35186/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v2\
    7013/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve471 v36814/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove499 v31015/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove525 v37913/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove548 v31015/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove582 v37913/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove604 v38026/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove649 v43675/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove692;v32613/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v37084/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v33216/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v37176/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 \
    v39152/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move328 v40951/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove349 v40401/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove394 v41535/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove438 v33429/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove472 v39496/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v33729/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v39678/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v39915/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584 v44385/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove606 v40497/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove652 v44507\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove69\
    5;v32631/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove217 v37082/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove249 v33198/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove278 v37174/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove299 v39173/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove328 v40950/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v40389/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v41534/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v33411/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v39475/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v33711/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v396\
    57/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    549 v39933/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove584 v44367/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove606 v40488/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove652 v44496/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove695;v32640/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove217 v37074/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v33225/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v37171/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v39182/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v40920/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v40408/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v4\
    1507/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve439 v33438/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove472 v39509/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove501 v33738/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove526 v39691/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove549 v39940/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v44394/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605 v40503/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove651 v44515/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove695;v32620/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v37066/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v33171/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 \
    v37170/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move299 v39160/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove328 v40945/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove348 v40372/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove394 v41532/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove438 v33384/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v39445/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v33673/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v39627/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v39924/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v44359/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605 v40474\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove65\
    0 v44490/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove693;v32605/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove217 v37083/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove249 v33211/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove278 v37175/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove299 v39133/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v40930/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v40397/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v41525/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v33424/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v39490/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v337\
    24/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    526 v39672/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove549 v39900/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove584 v44374/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove606 v40494/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove653 v44503/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove696"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v41121 v41907 v42123 v42258 v42123 v42258 v43086 v43124 v41907 v4\
    6393 v42258 v46507 v42258 v46507 v43124 v46883;v41122 v41908 v42110 v42254 v42124 v42259 v4308\
    5 v43121 v41912 v46392 v42246 v46497 v42264 v46506 v43117 v46882;v41123 v41909 v42125 v42260 v\
    42094 v42229 v43074 v43101 v41910 v46385 v42262 v46502 v42261 v46489 v43125 v46877;v41123 v419\
    10 v42094 v42261 v42125 v42262 v43074 v43125 v41909 v46385 v42229 v46489 v42260 v46502 v43101 \
    v46877;v41122 v41912 v42124 v42264 v42110 v42246 v43085 v43117 v41908 v46392 v42259 v46506 v42\
    254 v46497 v43121 v46882"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v41121/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove219 v41907/EN.Certificate.ReplayGluingRows.Block076.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove250 v42123/EN.Certificate.ReplayGluingRows.Block076.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v42258/EN.Certificate.ReplayGluingRows.Bl\
    ock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v42123/EN.Certificate.ReplayGluin\
    gRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v42258/EN.Certificate.Rep\
    layGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v43086/EN.Certifi\
    cate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v43124/EN\
    .Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v\
    41907/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove474 v46393/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove503 v42258/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0004.maskMove527 v46507/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0004.maskMove551 v42258/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0004.maskMove585 v46507/EN.Certificate.ReplayGluingRows.Block076.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0004.maskMove607 v43124/EN.Certificate.ReplayGluingRows.Block076\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove654 v46883/EN.Certificate.ReplayGluingRows.\
    Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove697;v41122/EN.Certificate.ReplayGlu\
    ingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v41908/EN.Certificate.R\
    eplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v42110/EN.Certi\
    ficate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v42254/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    0 v42124/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove329 v42259/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove351 v43085/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove400 v43121/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove441 v41912/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove473 v46392/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove504 v42246/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v46497/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove551 v42264/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove585 v46506/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove608 v43117/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove655 v468\
    82/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    701;v41123/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove219 v41909/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove251 v42125/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove279 v42260/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove300 v42094/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove329 v42229/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v43074/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v43101/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v41910/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474 v46385/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v42262/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v4\
    6502/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve550 v42261/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove585 v46489/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove607 v43125/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove656 v46877/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove699;v41123/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v41910/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v42094/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v42261/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v42125/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v42262/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v43074/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 \
    v43125/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move441 v41909/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove473 v46385/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove504 v42229/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove527 v46489/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove551 v42260/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove585 v46502/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove608 v43101/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove655 v46877/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove701;v41122/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v41912/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v42124\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    0 v42264/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove300 v42110/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove329 v42246/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove350 v43085/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove398 v43117/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove442 v41908/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v46392/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v42259/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove528 v46506/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v42254/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove585 v46497/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove607 v431\
    21/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    656 v46882/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove699"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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

end EN.Certificate.ReplayGluingRows.Block076.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block076.Rows024From000

open EN.Certificate.ReplayGluingRows.Block076
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v41126 v41908 v42115 v42254 v42115 v42254 v43083 v43120 v41923 v\
    46389 v42252 v46494 v42252 v46494 v43115 v46880;v41127 v41909 v42127 v42260 v42093 v42228 v430\
    73 v43100 v41921 v46383 v42273 v46501 v42249 v46487 v43118 v46876;v41130 v41913 v42100 v42263 \
    v42112 v42257 v43072 v43123 v41918 v46382 v42235 v46486 v42248 v46493 v43099 v46875;v41131 v41\
    910 v42129 v42262 v42109 v42245 v43084 v43116 v41910 v46390 v42262 v46505 v42245 v46495 v4311\
    6 v46881"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v41126/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove219 v41908/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v42115/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v42254/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v42115/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v42254/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v43083/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v43120/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 \
    v41923/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move475 v46389/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove505 v42252/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove527 v46494/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove551 v42252/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove585 v46494/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove608 v43115/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove654 v46880/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove700;v41127/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219 v41909/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v42127/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v42260\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    1 v42093/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove329 v42228/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove350 v43073/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove398 v43100/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove442 v41921/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove475 v46383/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v42273/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove528 v46501/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v42249/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove585 v46487/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove607 v43118/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove656 v468\
    76/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    699;v41130/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove219 v41913/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove253 v42100/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove280 v42263/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove301 v42112/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove330 v42257/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v43072/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v43123/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v41918/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473 v46382/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove504 v42235/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v4\
    6486/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve551 v42248/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove585 v46493/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove608 v43099/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove655 v46875/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove701;v41131/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove219 v41910/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v42129/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v42262/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v42109/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v42245/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v43084/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 \
    v43116/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move442 v41910/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove475 v46390/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove503 v42262/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove528 v46505/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove551 v42245/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove585 v46495/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove607 v43116/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove656 v46881/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove699"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v41136 v41915 v42096 v42231 v42096 v42231 v43070 v43097 v41920 \
    v46381 v42269 v46485 v42269 v46485 v43127 v46874;v41137 v41916 v42097 v42232 v42131 v42267 v43\
    075 v43102 v41916 v46386 v42232 v46490 v42267 v46503 v43102 v46878;v41130 v41918 v42100 v4223\
    5 v42112 v42248 v43072 v43099 v41913 v46382 v42263 v46486 v42257 v46493 v43123 v46875"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v41136/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove219 v41915/EN.Certificate.ReplayGluingRows.Block076.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v42096/EN.Certificate.ReplayGluingRows.Block076\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v42231/EN.Certificate.ReplayGluingRows.\
    Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v42096/EN.Certificate.ReplayGlu\
    ingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v42231/EN.Certificate.R\
    eplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v43070/EN.Certi\
    ficate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v43097/\
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove44\
    0 v41920/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove474 v46381/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove503 v42269/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove527 v46485/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove550 v42269/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove585 v46485/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove607 v43127/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove654 v46874/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove697;v41137/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v41916/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v42097/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v422\
    32/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    300 v42131/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove330 v42267/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove350 v43075/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove397 v43102/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove441 v41916/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove473 v46386/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v42232/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v46490/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove551 v42267/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove585 v46503/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove607 v43102/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove655 v4\
    6878/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve698;v41130/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove221 v41918/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove250 v42100/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove279 v42235/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove300 v42112/EN.Certificate.ReplayGluingRows.Block076.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v42248/EN.Certificate.ReplayGluingRows.Block076.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v43072/EN.Certificate.ReplayGluingRows.B\
    lock076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v43099/EN.Certificate.ReplayGlui\
    ngRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v41913/EN.Certificate.Re\
    playGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v46382/EN.Certif\
    icate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v42263/E\
    N.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove528 \
    v46486/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move550 v42257/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove585 v46493/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove607 v43123/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove656 v46875/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove697"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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

end EN.Certificate.ReplayGluingRows.Block076.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block076.Rows032From000

open EN.Certificate.ReplayGluingRows.Block076
    EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v41136 v41920 v42096 v42269 v42096 v42269 v43070 v43127 v4191\
    5 v46381 v42231 v46485 v42231 v46485 v43097 v46874;v41127 v41921 v42127 v42273 v42093 v42249 v\
    43073 v43118 v41909 v46383 v42260 v46501 v42228 v46487 v43100 v46876"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v41136/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove221 v41920/EN.Certificate.ReplayGluingRows.Block076.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v42096/EN.Certificate.ReplayGluingRows.Block07\
    6.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v42269/EN.Certificate.ReplayGluingRows\
    .Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v42096/EN.Certificate.ReplayGl\
    uingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v42269/EN.Certificate.\
    ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v43070/EN.Cert\
    ificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v43127\
    /EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove44\
    0 v41915/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove474 v46381/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove505 v42231/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove527 v46485/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove551 v42231/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove585 v46485/EN.Certificate.ReplayGluingRows.Block076.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove608 v43097/EN.Certificate.ReplayGluingRows.Block\
    076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove654 v46874/EN.Certificate.ReplayGluingRo\
    ws.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove700;v41127/EN.Certificate.Replay\
    GluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v41921/EN.Certificat\
    e.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v42127/EN.Ce\
    rtificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v422\
    73/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    301 v42093/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove330 v42249/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove350 v43073/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove401 v43118/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove442 v41909/EN.Certificate.ReplayGluingRows.Block076.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove475 v46383/EN.Certificate.ReplayGluingRows.Block076.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v42260/EN.Certificate.ReplayGluingRows.Blo\
    ck076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove528 v46501/EN.Certificate.ReplayGluing\
    Rows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove551 v42228/EN.Certificate.Repl\
    ayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove585 v46487/EN.Certific\
    ate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove608 v43100/EN.\
    Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove656 v4\
    6876/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve702"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v41126 v41923 v42115 v42252 v42115 v42252 v43083 v43115 v4190\
    8 v46389 v42254 v46494 v42254 v46494 v43120 v46880"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v41126/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove221 v41923/EN.Certificate.ReplayGluingRows.Block076.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v42115/EN.Certificate.ReplayGluingRows.Block0\
    76.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v42252/EN.Certificate.ReplayGluingRow\
    s.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v42115/EN.Certificate.ReplayG\
    luingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v42252/EN.Certificate\
    .ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v43083/EN.Cer\
    tificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v4311\
    5/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove4\
    40 v41908/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0003.m\
    askMove476 v46389/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0003.maskMove503 v42254/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0004.maskMove528 v46494/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0004.maskMove550 v42254/EN.Certificate.ReplayGluingRows.Block076.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0004.maskMove586 v46494/EN.Certificate.ReplayGluingRows.Block076.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0004.maskMove607 v43120/EN.Certificate.ReplayGluingRows.Bloc\
    k076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove654 v46880/EN.Certificate.ReplayGluingR\
    ows.Block076.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove697"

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
      EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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

end EN.Certificate.ReplayGluingRows.Block076.Rows032From000
end
