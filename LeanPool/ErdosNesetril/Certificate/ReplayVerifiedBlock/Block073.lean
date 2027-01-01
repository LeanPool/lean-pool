/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block059.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block073Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock073.B0001

/-! Check gluing witnesses and assemble the verified table for block 073. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock073.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block073.Rows024From000

open EN.Certificate.ReplayGluingRows.Block073
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v17699 v17824 v19144 v19661 v19144 v19661 v21132 v21259 v32527 v32562 \
    v32712 v32790 v32712 v32790 v33936 v33987;v17701 v17826 v19146 v19663 v19156 v19674 v21135 v21\
    262 v32530 v32565 v32715 v32793 v32750 v32828 v33941 v33992;v18299 v22272 v22397 v24366 v2756\
    6 v28379 v31675 v31717 v27646 v32278 v28721 v32788 v38804 v38847 v38963 v39054;v18312 v22286 v\
    22403 v24372 v27580 v28395 v31679 v31719 v27649 v32280 v28725 v32791 v38806 v38849 v38965 v390\
    56;v18314 v22289 v22401 v24371 v27577 v28392 v31661 v31710 v27652 v32285 v28728 v32796 v38801 \
    v38844 v38960 v39051;v18308 v22282 v22398 v24365 v27557 v28369 v31653 v31702 v27647 v32277 v28\
    722 v32787 v38799 v38842 v38958 v39049;v18309 v22283 v22397 v24366 v27575 v28389 v31675 v3171\
    7 v27636 v32266 v28710 v32775 v38802 v38845 v38961 v39052;v17167 v18739 v18739 v19762 v24989 v\
    27340 v28592 v29273 v24989 v28592 v27340 v29273 v35054 v37320 v37320 v37574;v17171 v18744 v187\
    45 v19767 v24992 v27344 v28596 v29278 v24993 v28598 v27346 v29280 v35057 v37324 v37326 v37575;\
    v17168 v18737 v18738 v19761 v24987 v27337 v28589 v29270 v24990 v28590 v27338 v29271 v35055 v37\
    317 v37318 v37572"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v17699/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove156 v17824/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove183 v19144/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v19661/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v19144/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v19661/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v21132/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v21259/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v32527\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    6 v32562/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove332 v32712/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove355 v32790/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove368 v32712/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove381 v32790/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove394 v33936/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v33987/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422;v17701/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157 v17826/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184 v19146/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v19663/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v191\
    56/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    237 v19674/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove252 v21135/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove266 v21262/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove285 v32530/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove307 v32565/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove333 v32715/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v32793/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v32750/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v32828/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v33941/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v33992/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421;v1\
    8299/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve162 v22272/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove189 v22397/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove208 v24366/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove224 v27566/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove240 v28379/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v31675/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v31717/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v27646/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v32278/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v28721/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v32788/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 \
    v38804/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move384 v38847/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove397 v38963/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove410 v39054/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove424;v18312/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove162 v22286/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v22403/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v24372/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v27580/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v28395/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v31679/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v31719\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    3 v27649/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove313 v32280/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove339 v28725/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove358 v32791/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove371 v38806/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove384 v38849/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v38965/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v39056/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424;v18314/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162 v22289/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v22401/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v243\
    71/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    224 v27577/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove240 v28392/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove255 v31661/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove269 v31710/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove292 v27652/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove313 v32285/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v28728/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v32796/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v38801/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v38844/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v38960/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v3\
    9051/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve424;v18308/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove162 v22282/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove189 v22398/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove208 v24365/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove224 v27557/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v28369/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v31653/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v31702/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v27647/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v32277/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v28722/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 \
    v32787/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move371 v38799/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove384 v38842/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove397 v38958/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove410 v39049/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove424;v18309/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove162 v22283/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v22397/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v24366/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v27575/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v28389/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v31675\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    0 v31717/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove294 v27636/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove313 v32266/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove339 v28710/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove358 v32775/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove371 v38802/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v38845/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v38961/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v39052/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424;v17167/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v18739/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v187\
    39/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    213 v19762/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove229 v24989/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove244 v27340/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove259 v28592/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove274 v29273/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove298 v24989/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v28592/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v27340/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 v29273/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v35054/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v37320/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v3\
    7320/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve414 v37574/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove428;v17171/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove169 v18744/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove196 v18745/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove213 v19767/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v24992/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v27344/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v28596/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v29278/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v24993/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v28598/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 \
    v27346/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move363 v29280/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove375 v35057/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove388 v37324/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove401 v37326/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove414 v37575/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove428;v17168/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v18737/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v18738/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v19761/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v24987/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v27337\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove25\
    9 v28589/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove274 v29270/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove298 v24990/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove322 v28590/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove347 v27338/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove363 v29271/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v35055/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v37317/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v37318/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v37572/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428"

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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;v17711 v17838 v19171 v19691 v19171 v19691 v21148 v21271 v32546 v3258\
    1 v32765 v32843 v32765 v32843 v33969 v34020;v18302 v22275 v22407 v24383 v27568 v28381 v31682 v\
    31722 v27656 v32296 v28732 v32808 v38827 v38870 v39023 v39114;v18330 v22307 v22423 v24395 v275\
    93 v28410 v31690 v31729 v27670 v32304 v28749 v32818 v38829 v38872 v39025 v39116;v18332 v22310 \
    v22421 v24394 v27590 v28407 v31663 v31712 v27673 v32309 v28752 v32823 v38820 v38863 v39013 v39\
    104;v18317 v22292 v22414 v24375 v27559 v28371 v31655 v31704 v27663 v32288 v28740 v32799 v3880\
    4 v38847 v39000 v39091;v18323 v22299 v22407 v24383 v27583 v28398 v31682 v31722 v27639 v32269 v\
    28713 v32778 v38824 v38867 v39018 v39109;v17175 v18764 v18764 v19779 v24997 v27354 v28619 v293\
    03 v24997 v28619 v27354 v29303 v35047 v37350 v37350 v37589;v17188 v18774 v18775 v19788 v25000 \
    v27358 v28623 v29308 v25001 v28625 v27360 v29310 v35050 v37354 v37356 v37592;v17181 v18749 v18\
    757 v19771 v24989 v27340 v28601 v29283 v24998 v28610 v27348 v29293 v35048 v37330 v37340 v37578"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v17711/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove156 v17838/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove183 v19171/EN.Certificate.ReplayGluingRows.Block073.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v19691/EN.Certificate.ReplayGluingRows.Block0\
    73.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v19171/EN.Certificate.ReplayGluingRow\
    s.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v19691/EN.Certificate.ReplayG\
    luingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v21148/EN.Certificate\
    .ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v21271/EN.Cer\
    tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v3254\
    6/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove3\
    06 v32581/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove332 v32765/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove355 v32843/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove368 v32765/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove381 v32843/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0003.maskMove394 v33969/EN.Certificate.ReplayGluingRows.Block073.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v34020/EN.Certificate.ReplayGluingRows.Bloc\
    k073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422;v18302/EN.Certificate.ReplayGluingR\
    ows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162 v22275/EN.Certificate.Repla\
    yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v22407/EN.Certifica\
    te.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v24383/EN.C\
    ertificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v27\
    568/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e240 v28381/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove255 v31682/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove269 v31722/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove292 v27656/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove313 v32296/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove339 v28732/EN.Certificate.ReplayGluingRows.Block073.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v32808/EN.Certificate.ReplayGluingRows.Bl\
    ock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v38827/EN.Certificate.ReplayGluin\
    gRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v38870/EN.Certificate.Rep\
    layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v39023/EN.Certifi\
    cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v39114/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424;v\
    18330/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove162 v22307/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove189 v22423/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove208 v24395/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove224 v27593/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove240 v28410/EN.Certificate.ReplayGluingRows.Block073.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v31690/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v31729/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v27670/EN.Certificate.ReplayGlu\
    ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v32304/EN.Certificate.R\
    eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v28749/EN.Certi\
    ficate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v32818/\
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove37\
    1 v38829/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove384 v38872/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove397 v39025/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove410 v39116/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove424;v18332/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove162 v22310/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v22421/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v24394/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v27590/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v28407/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v31663/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v317\
    12/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    292 v27673/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove313 v32309/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove339 v28752/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove358 v32823/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove371 v38820/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove383 v38863/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v39013/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v39104/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424;v18317/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162 v22292/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v22414/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v2\
    4375/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve224 v27559/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove240 v28371/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove255 v31655/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove269 v31704/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove292 v27663/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v32288/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v28740/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v32799/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v38804/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v38847/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v39000/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 \
    v39091/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move424;v18323/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove162 v22299/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove189 v22407/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove209 v24383/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove225 v27583/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v28398/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v31682/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v31722/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v27639/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v32269/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v28713\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove35\
    8 v32778/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove371 v38824/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove384 v38867/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove397 v39018/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove410 v39109/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove424;v17175/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v18764/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v18764/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v19779/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v24997/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v27354/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v286\
    19/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    274 v29303/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove298 v24997/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove322 v28619/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove347 v27354/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove363 v29303/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove375 v35047/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v37350/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v37350/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v37589/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428;v17188/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v18774/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v1\
    8775/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve213 v19788/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove229 v25000/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove244 v27358/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove259 v28623/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove274 v29308/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v25001/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v28625/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v27360/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 v29310/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v35050/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v37354/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 \
    v37356/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move414 v37592/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove428;v17181/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove169 v18749/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove196 v18757/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove213 v19771/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v24989/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v27340/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v28601/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v29283/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v24998/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v28610\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    7 v27348/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove363 v29293/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove375 v35048/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove388 v37330/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove401 v37340/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove414 v37578/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428"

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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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

end EN.Certificate.ReplayGluingRows.Block073.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block073.Rows024From000

open EN.Certificate.ReplayGluingRows.Block073
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v19904 v23547 v27635 v32265 v27635 v32265 v38823 v38866 v23574 v4382\
    8 v32427 v43912 v32427 v43912 v40933 v44222;v19907 v23550 v27640 v32270 v27641 v32271 v38825 v\
    38868 v23578 v43830 v32433 v43914 v32436 v43916 v40936 v44224;v19908 v23552 v27643 v32275 v276\
    42 v32273 v38818 v38861 v23577 v43826 v32432 v43905 v32431 v43894 v40937 v44212;v19905 v23548 \
    v27638 v32267 v27636 v32266 v38802 v38845 v23576 v43822 v32430 v43900 v32429 v43879 v40925 v44\
    194;v19906 v23549 v27637 v32268 v27639 v32269 v38824 v38867 v23575 v43829 v32419 v43909 v3242\
    8 v43913 v40915 v44218;v17483 v25238 v25238 v34806 v20290 v28805 v32396 v38574 v20290 v32396 v\
    28805 v38574 v21211 v33626 v33626 v40439;v17486 v25242 v25243 v34811 v20292 v28807 v32400 v385\
    80 v20293 v32399 v28809 v38581 v21214 v33630 v33632 v40444;v17485 v25239 v25241 v34808 v20284 \
    v28788 v32390 v38557 v20291 v32382 v28806 v38566 v21198 v33599 v33618 v40430"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v19904/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove163 v23547/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove190 v27635/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v32265/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v27635/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v32265/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v38823/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v38866/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v235\
    74/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    314 v43828/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove340 v32427/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove359 v43912/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove372 v32427/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove385 v43912/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove398 v40933/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v44222/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426;v19907/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164 v23550/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191 v27640/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v32270/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v2\
    7641/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve241 v32271/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove256 v38825/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove272 v38868/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove296 v23578/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove315 v43830/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v32433/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v43914/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v32436/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v43916/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v40936/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v44224/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426;\
    v19908/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move165 v23552/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove192 v27643/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove210 v32275/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove226 v27642/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove241 v32273/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v38818/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v38861/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v23577/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v43826/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v32432/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v43905\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove37\
    2 v32431/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove385 v43894/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove398 v40937/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove412 v44212/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove426;v19905/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove165 v23548/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192 v27638/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v32267/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v27636/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v32266/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v38802/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v388\
    45/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    296 v23576/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove316 v43822/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove342 v32430/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove359 v43900/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove372 v32429/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove385 v43879/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v40925/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v44194/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426;v19906/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164 v23549/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191 v27637/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v3\
    2268/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve226 v27639/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove241 v32269/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove256 v38824/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove272 v38867/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove296 v23575/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v43829/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v32419/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v43909/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v32428/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v43913/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v40915/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 \
    v44218/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move426;v17483/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove170 v25238/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove197 v25238/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove214 v34806/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove230 v20290/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28805/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v32396/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38574/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v20290/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v32396/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v28805\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove36\
    4 v38574/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove376 v21211/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove389 v33626/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove402 v33626/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove415 v40439/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove430;v17486/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171 v25242/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v25243/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v34811/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v20292/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28807/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v324\
    00/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    275 v38580/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove299 v20293/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove324 v32399/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove349 v28809/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove364 v38581/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove376 v21214/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v33630/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v33632/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v40444/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430;v17485/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171 v25239/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v2\
    5241/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve214 v34808/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove230 v20284/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove245 v28788/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove260 v32390/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove275 v38557/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v20291/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v32382/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v28806/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v38566/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v21198/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v33599/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 \
    v33618/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move415 v40430/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove430"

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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v19921 v23567 v27676 v32311 v27676 v32311 v38831 v38874 v23589 v438\
    33 v32462 v43919 v32462 v43919 v40949 v44228;v19922 v23569 v27682 v32320 v27677 v32313 v38822 \
    v38865 v23587 v43827 v32458 v43907 v32452 v43895 v40951 v44215;v19912 v23556 v27665 v32290 v27\
    649 v32280 v38806 v38849 v23584 v43823 v32449 v43902 v32441 v43880 v40930 v44197;v19918 v2356\
    3 v27658 v32298 v27670 v32304 v38829 v38872 v23579 v43831 v32426 v43911 v32434 v43915 v40920 v\
    44221;v17487 v25244 v25244 v34812 v20295 v28811 v32398 v38576 v20295 v32398 v28811 v38576 v212\
    13 v33629 v33629 v40441;v17495 v25262 v25265 v34832 v20306 v28824 v32409 v38593 v20310 v32408 \
    v28833 v38594 v21223 v33648 v33650 v40456;v17492 v25252 v25257 v34820 v20289 v28794 v32392 v38\
    559 v20302 v32384 v28818 v38568 v21201 v33602 v33621 v40433"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v19921/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0001.maskMove163 v23567/EN.Certificate.ReplayGluingRows.Block073.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190 v27676/EN.Certificate.ReplayGluing\
      Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v32311/EN.Certificat\
      e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v27676\
      /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
      Move241 v32311/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0002.maskMove256 v38831/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0002.maskMove272 v38874/EN.Certificate.ReplayGluingRows.Block073.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v23589/EN.Certificate.ReplayGluingRows\
      .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v43833/EN.Certificate.Re\
      playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v32462/EN.\
      Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
      359 v43919/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0002.maskMove372 v32462/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0003.maskMove385 v43919/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v40949/EN.Certificate.ReplayGluingRows.Blo\
      ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v44228/EN.Certificate.Replay\
      GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426;v19922/EN.Cert\
      ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165 \
      v23569/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      1.maskMove192 v27682/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0001.maskMove210 v32320/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0001.maskMove226 v27677/EN.Certificate.ReplayGluingRows.Block07\
      3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v32313/EN.Certificate.ReplayGlui\
      ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v38822/EN.Certific\
      ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v388\
      65/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
      skMove296 v23587/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0002.maskMove316 v43827/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0002.maskMove342 v32458/EN.Certificate.ReplayGluingRows.Block073.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v43907/EN.Certificate.ReplayGluingRo\
      ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v32452/EN.Certificate.\
      ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v43895/E\
      N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
      ve398 v40951/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0003.maskMove411 v44215/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0003.maskMove426;v19912/EN.Certificate.ReplayGluingRows.Block073.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove165 v23556/EN.Certificate.ReplayGluingRows.B\
      lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192 v27665/EN.Certificate.Repl\
      ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v32290/EN.Ce\
      rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove22\
      6 v27649/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove241 v32280/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
      askMoves.Part0002.maskMove256 v38806/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
      b657caa4c1b7.MaskMoves.Part0002.maskMove272 v38849/EN.Certificate.ReplayGluingRows.Block\
      073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v23584/EN.Certificate.ReplayGl\
      uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v43823/EN.Certif\
      icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v3\
      2449/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
      maskMove359 v43902/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0002.maskMove372 v32441/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0003.maskMove385 v43880/EN.Certificate.ReplayGluingRows.Block073.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v40930/EN.Certificate.ReplayGluing\
      Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v44197/EN.Certificat\
      e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426;v19918\
      /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
      Move164 v23563/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0001.maskMove191 v27658/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0001.maskMove210 v32298/EN.Certificate.ReplayGluingRows.Block073.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v27670/EN.Certificate.ReplayGluingRows\
      .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v32304/EN.Certificate.Re\
      playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v38829/EN.\
      Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
      272 v38872/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0002.maskMove296 v23579/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0002.maskMove317 v43831/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v32426/EN.Certificate.ReplayGluingRows.Blo\
      ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v43911/EN.Certificate.Replay\
      GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v32434/EN.Cert\
      ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 \
      v43915/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      3.maskMove399 v40920/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0003.maskMove412 v44221/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0003.maskMove426;v17487/EN.Certificate.ReplayGluingRows.Block07\
      3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v25244/EN.Certificate.ReplayGlui\
      ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v25244/EN.Certific\
      ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v348\
      12/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
      skMove230 v20295/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0001.maskMove245 v28811/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0002.maskMove260 v32398/EN.Certificate.ReplayGluingRows.Block073.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38576/EN.Certificate.ReplayGluingRo\
      ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v20295/EN.Certificate.\
      ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v32398/E\
      N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
      ve348 v28811/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0002.maskMove364 v38576/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0002.maskMove376 v21213/EN.Certificate.ReplayGluingRows.Block073.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v33629/EN.Certificate.ReplayGluingRows.B\
      lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v33629/EN.Certificate.Repl\
      ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v40441/EN.Ce\
      rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove43\
      0;v17495/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove171 v25262/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove198 v25265/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
      b657caa4c1b7.MaskMoves.Part0001.maskMove214 v34832/EN.Certificate.ReplayGluingRows.Block\
      073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v20306/EN.Certificate.ReplayGl\
      uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28824/EN.Certif\
      icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v3\
      2409/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
      maskMove275 v38593/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0002.maskMove299 v20310/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0002.maskMove324 v32408/EN.Certificate.ReplayGluingRows.Block073.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v28833/EN.Certificate.ReplayGluing\
      Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v38594/EN.Certificat\
      e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v21223\
      /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
      Move389 v33648/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0003.maskMove402 v33650/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0003.maskMove415 v40456/EN.Certificate.ReplayGluingRows.Block073.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430;v17492/EN.Certificate.ReplayGluingRows\
      .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171 v25252/EN.Certificate.Re\
      playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v25257/EN.\
      Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
      214 v34820/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0001.maskMove230 v20289/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0001.maskMove245 v28794/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v32392/EN.Certificate.ReplayGluingRows.Blo\
      ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38559/EN.Certificate.Replay\
      GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v20302/EN.Cert\
      ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 \
      v32384/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      2.maskMove349 v28818/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0002.maskMove364 v38568/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0002.maskMove376 v21201/EN.Certificate.ReplayGluingRows.Block07\
      3.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v33602/EN.Certificate.ReplayGlui\
      ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v33621/EN.Certific\
      ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v404\
      33/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
      skMove430"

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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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

end EN.Certificate.ReplayGluingRows.Block073.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block073.Rows024From000

open EN.Certificate.ReplayGluingRows.Block073
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v19924 v23573 v27685 v32327 v27685 v32327 v38817 v38860 v23586 v43\
    825 v32451 v43892 v32451 v43892 v40953 v44209;v19914 v23559 v27666 v32292 v27652 v32285 v3880\
    1 v38844 v23583 v43821 v32445 v43891 v32440 v43877 v40932 v44191;v19919 v23565 v27659 v32300 v\
    27673 v32309 v38820 v38863 v23577 v43826 v32422 v43893 v32432 v43905 v40922 v44211;v17486 v252\
    42 v25242 v34809 v20293 v28808 v32399 v38577 v20293 v32399 v28808 v38577 v21215 v33631 v33631 \
    v40442;v17494 v25260 v25261 v34823 v20304 v28821 v32413 v38598 v20308 v32412 v28827 v38599 v21\
    227 v33653 v33657 v40459;v17491 v25250 v25255 v34815 v20287 v28791 v32393 v38560 v20300 v3238\
    6 v28815 v38569 v21204 v33604 v33623 v40434"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v19924/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove163 v23573/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove190 v27685/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v32327/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v27685/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v32327/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v38817/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v38860/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v2\
    3586/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve314 v43825/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove340 v32451/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove359 v43892/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove372 v32451/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove385 v43892/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v40953/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v44209/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426;v19914/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165 v23559/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192 v27666/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v32292/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 \
    v27652/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move241 v32285/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove256 v38801/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove272 v38844/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove296 v23583/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove316 v43821/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v32445/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v43891/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v32440/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v43877/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v40932/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v44191\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove42\
    6;v19919/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove164 v23565/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove191 v27659/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove210 v32300/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove226 v27673/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove241 v32309/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v38820/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v38863/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v23577/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v43826/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v32422/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v438\
    93/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    372 v32432/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove386 v43905/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove399 v40922/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove412 v44211/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove425;v17486/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove170 v25242/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v25242/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v34809/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v20293/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28808/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v32399/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v3\
    8577/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve299 v20293/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove323 v32399/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove348 v28808/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove364 v38577/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove376 v21215/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v33631/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v33631/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v40442/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430;v17494/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v25260/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v25261/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 \
    v34823/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move230 v20304/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove245 v28821/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove260 v32413/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove275 v38598/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove299 v20308/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v32412/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v28827/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v38599/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v21227/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v33653/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v33657\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove41\
    5 v40459/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove430;v17491/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove171 v25250/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove198 v25255/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove214 v34815/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove230 v20287/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28791/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v32393/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38560/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v20300/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v32386/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v288\
    15/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    364 v38569/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove376 v21204/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove389 v33604/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove402 v33623/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove415 v40434/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove430"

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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19910 v23554 v27647 v32277 v27647 v32277 v38799 v38842 v23581 v4\
    3820 v32438 v43876 v32438 v43876 v40924 v44189;v19911 v23555 v27646 v32278 v27663 v32288 v3880\
    4 v38847 v23576 v43822 v32420 v43878 v32430 v43900 v40914 v44193;v17485 v25239 v25239 v34800 v\
    20291 v28797 v32382 v38547 v20291 v32382 v28797 v38547 v21206 v33609 v33609 v40422;v17491 v252\
    50 v25251 v34804 v20298 v28799 v32387 v38553 v20300 v32386 v28801 v38554 v21209 v33613 v33615 \
    v40427;v17489 v25247 v25248 v34801 v20285 v28787 v32381 v38545 v20297 v32380 v28798 v38546 v21\
    197 v33597 v33608 v40421"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19910/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove163 v23554/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove190 v27647/EN.Certificate.ReplayGluingRows.Block073.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v32277/EN.Certificate.ReplayGluingRows.Bl\
    ock073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v27647/EN.Certificate.ReplayGluin\
    gRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v32277/EN.Certificate.Rep\
    layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v38799/EN.Certifi\
    cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v38842/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v\
    23581/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove314 v43820/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove340 v32438/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove359 v43876/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove372 v32438/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove385 v43876/EN.Certificate.ReplayGluingRows.Block073.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v40924/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v44189/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426;v19911/EN.Certificate.ReplayGlu\
    ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164 v23555/EN.Certificate.R\
    eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191 v27646/EN.Certi\
    ficate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v32278/\
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove22\
    6 v27663/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove241 v32288/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove256 v38804/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove271 v38847/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove295 v23576/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove317 v43822/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v32420/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v43878/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v32430/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v43900/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v40914/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v441\
    93/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    425;v17485/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove170 v25239/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove197 v25239/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove214 v34800/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove230 v20291/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove245 v28797/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v32382/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38547/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v20291/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v32382/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v28797/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v3\
    8547/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve376 v21206/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove389 v33609/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove402 v33609/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove415 v40422/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove430;v17491/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v25250/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v25251/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v34804/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v20298/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28799/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v32387/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 \
    v38553/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move299 v20300/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove323 v32386/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove348 v28801/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove364 v38554/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove376 v21209/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v33613/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v33615/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v40427/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430;v17489/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v25247/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v25248\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove21\
    4 v34801/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove230 v20285/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove245 v28787/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove260 v32381/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove275 v38545/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove299 v20297/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v32380/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v28798/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v38546/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v21197/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v33597/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v336\
    08/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    415 v40421/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove430"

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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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

end EN.Certificate.ReplayGluingRows.Block073.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block073.Rows024From000

open EN.Certificate.ReplayGluingRows.Block073
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19916 v23561 v27656 v32296 v27656 v32296 v38827 v38870 v23575 v\
    43829 v32419 v43909 v32419 v43909 v40912 v44217;v17484 v25240 v25240 v34807 v20277 v28778 v323\
    73 v38536 v20277 v32373 v28778 v38536 v21190 v33588 v33588 v40414;v17486 v25242 v25243 v34811 \
    v20279 v28780 v32377 v38542 v20280 v32376 v28782 v38543 v21193 v33592 v33594 v40419;v17485 v25\
    239 v25241 v34808 v20276 v28776 v32372 v38534 v20278 v32371 v28779 v38535 v21188 v33585 v3358\
    7 v40413"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19916/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove163 v23561/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove190 v27656/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v32296/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v27656/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v32296/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v38827/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v38870/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 \
    v23575/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move318 v43829/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove344 v32419/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove360 v43909/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove373 v32419/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove386 v43909/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v40912/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v44217/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426;v17484/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v25240/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v25240/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v34807\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove23\
    0 v20277/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove245 v28778/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove260 v32373/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove275 v38536/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove299 v20277/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove323 v32373/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v28778/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v38536/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v21190/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v33588/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v33588/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v404\
    14/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    430;v17486/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove172 v25242/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove199 v25243/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove215 v34811/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove231 v20279/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove245 v28780/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v32377/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38542/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v20280/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v32376/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v28782/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v3\
    8543/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve376 v21193/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove389 v33592/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove402 v33594/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove415 v40419/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove430;v17485/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove172 v25239/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v25241/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v34808/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v20276/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v28776/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v32372/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 \
    v38534/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move299 v20278/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove324 v32371/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove349 v28779/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove364 v38535/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove376 v21188/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v33585/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v33587/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v40413/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430"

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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16113 v17406 v17406 v19826 v17406 v19826 v24421 v27218 v17406 \
    v24421 v19826 v27218 v19826 v27218 v27218 v36973;v16114 v17407 v17408 v19828 v17407 v19827 v24\
    422 v27219 v17408 v24422 v19829 v27220 v19828 v27219 v27220 v36974;v16110 v17394 v17401 v1981\
    3 v17394 v19805 v24415 v27200 v17401 v24415 v19821 v27210 v19813 v27200 v27210 v36967"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16113/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove173 v17406/EN.Certificate.ReplayGluingRows.Block073.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v17406/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove216 v19826/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v17406/EN.Certificate.ReplayGlu\
    ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v19826/EN.Certificate.R\
    eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v24421/EN.Certi\
    ficate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v27218/\
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    0 v17406/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove325 v24421/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove351 v19826/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove365 v27218/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove377 v19826/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove390 v27218/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v27218/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v36973/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431;v16114/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175 v17407/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v17408/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v198\
    28/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    232 v17407/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove247 v19827/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove261 v24422/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove278 v27219/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove300 v17408/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove326 v24422/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v19829/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v27220/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v19828/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v27219/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v27220/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v3\
    6974/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve432;v16110/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove175 v17394/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove201 v17401/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove217 v19813/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove232 v17394/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v19805/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v24415/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v27200/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v17401/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v24415/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v19821/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 \
    v27210/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move378 v19813/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove390 v27200/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove403 v27210/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove417 v36967/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove432"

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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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

end EN.Certificate.ReplayGluingRows.Block073.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block073.Rows032From000

open EN.Certificate.ReplayGluingRows.Block073
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16116 v17411 v17412 v19832 v17412 v19832 v24425 v27224 v1741\
    5 v24426 v19837 v27226 v19837 v27226 v27231 v36978;v16112 v17396 v17402 v19814 v17397 v19807 v\
    24417 v27202 v17404 v24418 v19823 v27212 v19817 v27204 v27214 v36970"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16116/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove174 v17411/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v17412/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v19832/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v17412/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v19832/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v24425/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v27224\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    0 v17415/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove325 v24426/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove350 v19837/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove365 v27226/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove377 v19837/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove390 v27226/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v27231/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v36978/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431;v16112/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175 v17396/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v17402/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v198\
    14/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    232 v17397/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove247 v19807/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove261 v24417/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove278 v27202/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove300 v17404/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove326 v24418/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v19823/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v27212/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v19817/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v27204/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v27214/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v3\
    6970/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve432"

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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16109 v17392 v17393 v19803 v17393 v19803 v24413 v27197 v1740\
    0 v24414 v19812 v27199 v19812 v27199 v27209 v36966"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16109/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove174 v17392/EN.Certificate.ReplayGluingRows.Block073.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v17393/EN.Certificate.ReplayGluingRows.Block0\
    73.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v19803/EN.Certificate.ReplayGluingRow\
    s.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v17393/EN.Certificate.ReplayG\
    luingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v19803/EN.Certificate\
    .ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v24413/EN.Cer\
    tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v2719\
    7/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove3\
    00 v17400/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove325 v24414/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove350 v19812/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove365 v27199/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove377 v19812/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0003.maskMove390 v27199/EN.Certificate.ReplayGluingRows.Block073.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v27209/EN.Certificate.ReplayGluingRows.Bloc\
    k073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v36966/EN.Certificate.ReplayGluingR\
    ows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431"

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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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

end EN.Certificate.ReplayGluingRows.Block073.Rows032From000
end
end
end

/- ENReplay.Batches.GluingBlock073.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block073.Rows000From000

open EN.Certificate.ReplayGluingRows.Block073
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v01372 v02149;v01309 v02065;v01388 v02181;v02513 v02772;v02539 v02751;v02526 v02696;v0271\
      7 v03055;v02586 v02882;v02675 v02979;v02738 v03000;v02516 v02775;v05409 v06256 v07594 v0\
      7841;v02542 v02754;v05435 v06291 v07616 v07854;v02535 v02699;v05416 v06214 v07570 v07828\
      \x3bv05421 v06263 v07601 v07848;v02718 v03056;v08227 v08712 v10373 v10705;v02587 v02883;\
      v08246 v08733 v10387 v10670;v02676 v02980;v08260 v08740 v10392 v10691;v02739 v03003;v082\
      34 v08663 v10359 v10642;v08239 v08719 v10380 v10712;v09508 v12516 v12746 v13004;v09520 v\
      12528 v12789 v13017;v09527 v12538 v12773 v12991;v09513 v12521 v12759 v12972;v09520 v1252\
      8 v12753 v13011;v07564 v10307 v10307 v11230;v07581 v10326 v10333 v11236;v07570 v10281 v1\
      0314 v11209"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v01372/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove0 v02149/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove23;v01309/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove1 v02065/EN.Certificate.ReplayGluingRows.Block073.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove24;v01388/EN.Certificate.ReplayGluingRows.\
      Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1 v02181/EN.Certificate.Repla\
      yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove24;v02513/EN.Cert\
      ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7 v0\
      2772/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
      maskMove26;v02539/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove4 v02751/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0000.maskMove25;v02526/EN.Certificate.ReplayGluingRows.Block073.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7 v02696/EN.Certificate.ReplayGluingRows.B\
      lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25;v02717/EN.Certificate.Repla\
      yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v03055/EN.Cert\
      ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v\
      02586/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove11 v02882/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove27;v02675/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0000.maskMove12 v02979/EN.Certificate.ReplayGluingRows.Block073.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v02738/EN.Certificate.ReplayGluingRow\
      s.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v03000/EN.Certificate.Re\
      playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v02516/EN.C\
      ertificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
      2 v02775/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove25;v05409/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove39 v06256/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0000.maskMove65 v07594/EN.Certificate.ReplayGluingRows.Block073\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v07841/EN.Certificate.ReplayGluing\
      Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117;v02542/EN.Certificat\
      e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove2 v02754/E\
      N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
      ve25;v05435/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove39 v06291/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove65 v07616/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove88 v07854/EN.Certificate.ReplayGluingRows.Block\
      073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117;v02535/EN.Certificate.ReplayGl\
      uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7 v02699/EN.Certific\
      ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25;v0541\
      6/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove39 v06214/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove65 v07570/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove88 v07828/EN.Certificate.ReplayGluingRows.Block073.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove117;v05421/EN.Certificate.ReplayGluingRows.B\
      lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39 v06263/EN.Certificate.Repla\
      yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v07601/EN.Cert\
      ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v\
      07848/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove117;v02718/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove11 v03056/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove27;v08227/EN.Certificate.ReplayGluingRows.Block073.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41 v08712/EN.Certificate.ReplayGluingRo\
      ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v10373/EN.Certificate.R\
      eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v10705/EN.\
      Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
      119;v02587/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove11 v02883/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove27;v08246/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove41 v08733/EN.Certificate.ReplayGluingRows.Block0\
      73.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v10387/EN.Certificate.ReplayGlui\
      ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v10670/EN.Certifica\
      te.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119;v0267\
      6/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove12 v02980/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove27;v08260/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove41 v08740/EN.Certificate.ReplayGluingRows.Block073.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v10392/EN.Certificate.ReplayGluingRows.Bl\
      ock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v10691/EN.Certificate.Replay\
      GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119;v02739/EN.Cert\
      ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v\
      03003/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove28;v08234/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove41 v08663/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0000.maskMove66 v10359/EN.Certificate.ReplayGluingRows.Block073.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v10642/EN.Certificate.ReplayGluingRow\
      s.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119;v08239/EN.Certificate.R\
      eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41 v08719/EN.\
      Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
      66 v10380/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0000.maskMove92 v10712/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove119;v09508/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove44 v12516/EN.Certificate.ReplayGluingRows.Block0\
      73.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v12746/EN.Certificate.ReplayGlui\
      ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v13004/EN.Certifica\
      te.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120;v0952\
      0/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove43 v12528/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove67 v12789/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove94 v13017/EN.Certificate.ReplayGluingRows.Block073.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove120;v09527/EN.Certificate.ReplayGluingRows.B\
      lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v12538/EN.Certificate.Repla\
      yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v12773/EN.Cert\
      ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v\
      12991/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove120;v09513/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove44 v12521/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove68 v12759/EN.Certificate.ReplayGluingRows.Block073.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v12972/EN.Certificate.ReplayGluingRo\
      ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120;v09520/EN.Certificate.\
      ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v12528/EN\
      .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e68 v12753/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove94 v13011/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove120;v07564/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove46 v10307/EN.Certificate.ReplayGluingRows.Block\
      073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v10307/EN.Certificate.ReplayGlu\
      ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v11230/EN.Certific\
      ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122;v075\
      81/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove46 v10326/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove71 v10333/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove97 v11236/EN.Certificate.ReplayGluingRows.Block073.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122;v07570/EN.Certificate.ReplayGluingRows.\
      Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v10281/EN.Certificate.Repl\
      ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v10314/EN.Cer\
      tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 \
      v11209/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove122"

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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
    ";v01293 v02049;v01351 v02128;v02526 v02696;v02539 v02675;v02539 v02662;v02641 v03034;v02565 v0\
    2861;v02662 v02958;v02675 v02958;v02527 v02702;v05442 v06284 v07607 v07801;v02540 v02681;v0548\
    5 v06389 v07616 v07815;v02542 v02665;v05435 v06242 v07581 v07794;v05459 v06319 v07612 v07808;v\
    02642 v03035;v08253 v08747 v10293 v10516;v02566 v02862;v08301 v08852 v10293 v10502;v02663 v029\
    59;v08320 v08873 v10300 v10509;v02676 v02961;v08260 v08698 v10288 v10495;v08284 v08789 v10300 \
    v10523;v09513 v12521 v12780 v12908;v09541 v12549 v12789 v12922;v09560 v12559 v12773 v12901;v09\
    548 v12556 v12766 v12894;v09553 v12559 v12785 v12915;v07588 v10347 v10347 v11183;v07616 v1039\
    2 v10406 v11189;v07616 v10300 v10333 v11176"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v01293/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove0 v02049/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove23;v01351/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0000.maskMove0 v02128/EN.Certificate.ReplayGluingRows.Block073.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v02526/EN.Certificate.ReplayGluingRows\
      .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove2 v02696/EN.Certificate.Repl\
      ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove26;v02539/EN.Cer\
      tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove3 v\
      02675/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove26;v02539/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove8 v02662/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove26;v02641/EN.Certificate.ReplayGluingRows.Block073.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v03034/EN.Certificate.ReplayGluingRows\
      .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v02565/EN.Certificate.Rep\
      layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v02861/EN.Ce\
      rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27\
      \x3bv02662/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove11 v02958/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove27;v02675/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove11 v02958/EN.Certificate.ReplayGluingRows.Block0\
      73.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v02527/EN.Certificate.ReplayGlui\
      ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove3 v02702/EN.Certificat\
      e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove26;v05442/\
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
      ove39 v06284/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0000.maskMove65 v07607/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0000.maskMove88 v07801/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0000.maskMove117;v02540/EN.Certificate.ReplayGluingRows.Blo\
      ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove3 v02681/EN.Certificate.ReplayGl\
      uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove26;v05485/EN.Certifi\
      cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39 v063\
      89/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove65 v07616/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove89 v07815/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove117;v02542/EN.Certificate.ReplayGluingRows.Block073.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6 v02665/EN.Certificate.ReplayGluingRows.B\
      lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25;v05435/EN.Certificate.Repla\
      yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40 v06242/EN.Cert\
      ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v\
      07581/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove88 v07794/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove117;v05459/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove40 v06319/EN.Certificate.ReplayGluingRows.Block073.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v07612/EN.Certificate.ReplayGluingRo\
      ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v07808/EN.Certificate.R\
      eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117;v02642/EN\
      .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e11 v03035/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove27;v08253/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove41 v08747/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove66 v10293/EN.Certificate.ReplayGluingRows.Block0\
      73.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v10516/EN.Certificate.ReplayGlui\
      ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119;v02566/EN.Certific\
      ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v0286\
      2/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove27;v08301/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove41 v08852/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove66 v10293/EN.Certificate.ReplayGluingRows.Block073.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v10502/EN.Certificate.ReplayGluingRows.Bl\
      ock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119;v02663/EN.Certificate.Repla\
      yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v02959/EN.Cert\
      ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v\
      08320/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove41 v08873/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove66 v10300/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0000.maskMove93 v10509/EN.Certificate.ReplayGluingRows.Block073.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119;v02676/EN.Certificate.ReplayGluingRo\
      ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v02961/EN.Certificate.R\
      eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v08260/EN.\
      Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
      42 v08698/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0000.maskMove66 v10288/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove93 v10495/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0000.maskMove119;v08284/EN.Certificate.ReplayGluingRows.Block0\
      73.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41 v08789/EN.Certificate.ReplayGlui\
      ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v10300/EN.Certifica\
      te.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v10523\
      /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
      Move119;v09513/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove43 v12521/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove67 v12780/EN.Certificate.ReplayGluingRows.Block073.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v12908/EN.Certificate.ReplayGluingRows.Bl\
      ock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120;v09541/EN.Certificate.Repla\
      yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v12549/EN.Cert\
      ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v\
      12789/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove95 v12922/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove120;v09560/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove43 v12559/EN.Certificate.ReplayGluingRows.Block073.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v12773/EN.Certificate.ReplayGluingRo\
      ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v12901/EN.Certificate.R\
      eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120;v09548/EN\
      .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e44 v12556/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove70 v12766/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove95 v12894/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove120;v09553/EN.Certificate.ReplayGluingRows.Block\
      073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v12559/EN.Certificate.ReplayGlu\
      ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v12785/EN.Certific\
      ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v1291\
      5/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove120;v07588/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove46 v10347/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove71 v10347/EN.Certificate.ReplayGluingRows.Block073.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v11183/EN.Certificate.ReplayGluingRows.B\
      lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122;v07616/EN.Certificate.Repl\
      ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45 v10392/EN.Cer\
      tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 \
      v10406/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove97 v11189/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove122;v07616/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0000.maskMove46 v10300/EN.Certificate.ReplayGluingRows.Block073.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v10333/EN.Certificate.ReplayGluingR\
      ows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v11176/EN.Certificate.\
      ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122"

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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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

end EN.Certificate.ReplayGluingRows.Block073.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block073.Rows000From000

open EN.Certificate.ReplayGluingRows.Block073
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v01430 v02260;v02539 v02751;v02526 v02738;v02539 v02675;v02751 v03076;v02607 v02903;v02696 v\
    03000;v02751 v02979;v02546 v02757;v05428 v06277 v07581 v07768;v02530 v02741;v05471 v06375 v075\
    88 v07775;v02546 v02678;v05428 v06235 v07577 v07762;v05454 v06312 v07581 v07768;v02752 v03077;\
    v08267 v08754 v10326 v10607;v02608 v02904;v08308 v08859 v10340 v10593;v02697 v03001;v08325 v08\
    880 v10347 v10600;v02752 v02982;v08267 v08705 v10319 v10586;v08291 v08796 v10333 v10614;v0952\
    7 v12538 v12766 v12947;v09593 v12582 v12812 v12954;v09607 v12573 v12806 v12941;v09560 v12559 v\
    12802 v12935;v09586 v12578 v12766 v12947;v07577 v10319 v10319 v11102;v07570 v10359 v10366 v111\
    08;v07581 v10288 v10319 v11095"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v01430/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove0 v02260/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove23;v02539/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove5 v02751/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove26;v02526/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove5 v02738/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove26;v02539/EN.Certificate.ReplayGluingRows.Block073.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v02675/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25;v02751/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v03076/EN.Certificate.ReplayGluin\
    gRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v02607/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v02903/EN.Certifica\
    te.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v02696/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12 v0300\
    0/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove2\
    7;v02751/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove12 v02979/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove28;v02546/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove5 v02757/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove26;v05428/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove39 v06277/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove65 v07581/EN.Certificate.ReplayGluingRows.Block073.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v07768/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117;v02530/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4 v02741/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25;v05471/EN.Certificate.R\
    eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39 v06375/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v07588/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v0\
    7775/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve117;v02546/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove10 v02678/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove25;v05428/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove40 v06235/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove65 v07577/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove88 v07762/EN.Certificate.ReplayGluingRows.Block073.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117;v05454/EN.Certificate.ReplayGluingRows.Block0\
    73.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39 v06312/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v07581/EN.Certificate.ReplayGlu\
    ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove91 v07768/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118;v02752/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v03077/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v0\
    8267/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve41 v08754/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove66 v10326/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove92 v10607/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove119;v02608/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove11 v02904/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove27;v08308/EN.Certificate.ReplayGluingRows.Block073.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41 v08859/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v10340/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v10593/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119;v02697/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12 v03001/EN.Certifi\
    cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v08325/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42 v08\
    880/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e66 v10347/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove92 v10600/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove119;v02752/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove12 v02982/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove28;v08267/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove42 v08705/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v10319/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v10586/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119;v08291/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41 v08796/EN.Certificate.Rep\
    layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v10333/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v10614/EN.C\
    ertificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119;v09\
    527/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e44 v12538/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove68 v12766/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove94 v12947/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove120;v09593/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove43 v12582/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove70 v12812/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v12954/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120;v09607/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v12573/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v12806/EN.Certificate.Rep\
    layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v12941/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120;v09560/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44 v12\
    559/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e69 v12802/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove94 v12935/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove120;v09586/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove44 v12578/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove70 v12766/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove96 v12947/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove121;v07577/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45 v10319/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v10319/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v11102/EN.Certificate.Rep\
    layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122;v07570/EN.Certifi\
    cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45 v10359/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v10\
    366/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e97 v11108/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove122;v07581/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove45 v10288/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove72 v10319/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove98 v11095/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove122"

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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
    ";;;v01372 v02149;v01388 v02181;v01309 v02065;v02717 v03055;v02738 v03000;v02675 v02979;v02586 \
    v02882;v01383 v02160;v04098 v04596 v05616 v06550;v01403 v02196;v04109 v04613 v05637 v06578;v01\
    324 v02080;v04079 v04571 v05553 v06473;v04104 v04602 v05588 v06515;v02732 v03065;v05581 v0650\
    8 v09666 v10247;v02745 v03006;v05602 v06536 v09699 v10271;v02685 v02989;v05595 v06529 v09692 v\
    10264;v02601 v02892;v05504 v06417 v09631 v10233;v05588 v06515 v09673 v10254;v07215 v12335 v099\
    46 v12710;v07240 v12353 v09960 v12717;v07233 v12365 v09974 v12728;v07226 v12341 v09911 v12678;\
    v07221 v12348 v09820 v12607;v04349 v06741 v06741 v09272;v04354 v06747 v06754 v09291;v04330 v06\
    675 v06716 v09230"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;v01372/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove13 v02149/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove29;v01388/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove14 v02181/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove30;v01309/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove14 v02065/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove30;v02717/EN.Certificate.ReplayGluingRows.Block073.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v03055/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v02738/EN.Certificate.ReplayGluingR\
    ows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v03000/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v02675/EN.Certificate\
    .ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v02979/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v02586/\
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 \
    v02882/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move34;v01383/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove13 v02160/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove29;v04098/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove47 v04596/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove73 v05616/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove99 v06550/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123;v01403/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove14 v02196/EN.Certificate.ReplayGluingRow\
    s.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30;v04109/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v04613/EN.Certificate.R\
    eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74 v05637/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v06578/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123;v\
    01324/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove14 v02080/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove30;v04079/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove48 v04571/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove74 v05553/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove99 v06473/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove123;v04104/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v04602/EN.Certificate.ReplayGluingRows.Block0\
    73.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v05588/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v06515/EN.Certificate.ReplayGlu\
    ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123;v02732/EN.Certificate.R\
    eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v03065/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v05581/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v0\
    6508/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve77 v09666/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove104 v10247/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove127;v02745/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove18 v03006/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove33;v05602/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove51 v06536/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v09699/EN.Certificate.ReplayGluingRows.Block0\
    73.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v10271/EN.Certificate.ReplayGluingRow\
    s.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128;v02685/EN.Certificate.ReplayG\
    luingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v02989/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v05595/EN.Certi\
    ficate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v06529/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v\
    09692/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove104 v10264/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove130;v02601/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove17 v02892/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove34;v05504/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove51 v06417/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove77 v09631/EN.Certificate.ReplayGluingRows.Block073.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove105 v10233/EN.Certificate.ReplayGluingRows.Bloc\
    k073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129;v05588/EN.Certificate.ReplayGluingR\
    ows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v06515/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v09673/EN.Certificate\
    .ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove105 v10254/EN.Cer\
    tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129;v0721\
    5/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    4 v12335/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove80 v09946/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove107 v12710/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove134;v07240/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove54 v12353/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove80 v09960/EN.Certificate.ReplayGluingRows.Block073.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v12717/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134;v07233/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v12365/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09974/EN.Certificate.Rep\
    layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v12728/EN.Certifi\
    cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134;v07226/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v1\
    2341/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve81 v09911/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove107 v12678/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove134;v07221/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove54 v12348/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove80 v09820/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove107 v12607/EN.Certificate.ReplayGluingRows.Block073.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134;v04349/EN.Certificate.ReplayGluingRows.Bloc\
    k073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v06741/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v06741/EN.Certificate.ReplayG\
    luingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v09272/EN.Certificate\
    .ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137;v04354/EN.Cer\
    tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v06747\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8\
    6 v06754/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove115 v09291/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove137;v04330/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove63 v06675/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove86 v06716/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove115 v09230/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove137"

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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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

end EN.Certificate.ReplayGluingRows.Block073.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block073.Rows000From000

open EN.Certificate.ReplayGluingRows.Block073
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v01430 v02260;v01351 v02128;v02751 v03076;v02751 v02979;v02696 v03000;v02607 v02903;v0140\
    3 v02196;v04109 v04613 v05623 v06564;v01441 v02271;v04122 v04637 v05658 v06627;v01366 v02143;v\
    04092 v04590 v05560 v06487;v04109 v04613 v05595 v06529;v02766 v03080;v05609 v06543 v09678 v102\
    59;v02761 v02985;v05672 v06641 v09725 v10264;v02706 v03010;v05658 v06627 v09720 v10271;v02614 \
    v02913;v05532 v06452 v09652 v10240;v05637 v06578 v09692 v10264;v07233 v12365 v09967 v12724;v07\
    286 v12417 v10016 v12728;v07281 v12440 v10037 v12717;v07263 v12401 v09932 v12696;v07233 v1236\
    5 v09841 v12632;v04354 v06747 v06747 v09278;v04366 v06773 v06779 v09311;v04342 v06689 v06722 v\
    09237"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v01430/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0000.maskMove13 v02260/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove29;v01351/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0000.maskMove14 v02128/EN.Certificate.ReplayGluingRows.Block07\
      3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30;v02751/EN.Certificate.ReplayGluin\
      gRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v03076/EN.Certificat\
      e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v02751/\
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
      ove18 v02979/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0000.maskMove33;v02696/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0000.maskMove18 v03000/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v02607/EN.Certificate.ReplayGluingRows.Bloc\
      k073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v02903/EN.Certificate.ReplayGl\
      uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v01403/EN.Certifi\
      cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v021\
      96/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove29;v04109/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove47 v04613/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove73 v05623/EN.Certificate.ReplayGluingRows.Block073.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v06564/EN.Certificate.ReplayGluingRows.B\
      lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123;v01441/EN.Certificate.Repl\
      ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02271/EN.Cer\
      tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;\
      v04122/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove47 v04637/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove73 v05658/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove99 v06627/EN.Certificate.ReplayGluingRows.Block073.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123;v01366/EN.Certificate.ReplayGluingR\
      ows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove14 v02143/EN.Certificate.\
      ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30;v04092/EN\
      .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e48 v04590/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove74 v05560/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove99 v06487/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove123;v04109/EN.Certificate.ReplayGluingRows.Block\
      073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49 v04613/EN.Certificate.ReplayGlu\
      ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75 v05595/EN.Certific\
      ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v0652\
      9/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove123;v02766/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove17 v03080/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove33;v05609/EN.Certificate.ReplayGluingRows.Block073.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v06543/EN.Certificate.ReplayGluingRows.B\
      lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v09678/EN.Certificate.Repla\
      yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v10259/EN.Cer\
      tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126\
      \x3bv02761/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove18 v02985/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove33;v05672/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove51 v06641/EN.Certificate.ReplayGluingRows.Block0\
      73.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v09725/EN.Certificate.ReplayGlui\
      ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v10264/EN.Certific\
      ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128;v027\
      06/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove18 v03010/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove34;v05658/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove51 v06627/EN.Certificate.ReplayGluingRows.Block073.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v09720/EN.Certificate.ReplayGluingRows.B\
      lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove105 v10271/EN.Certificate.Repl\
      ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130;v02614/EN.Ce\
      rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
      8 v02913/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove34;v05532/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove51 v06452/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0000.maskMove77 v09652/EN.Certificate.ReplayGluingRows.Block073\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove105 v10240/EN.Certificate.ReplayGluin\
      gRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129;v05637/EN.Certifica\
      te.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v06578\
      /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
      Move77 v09692/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0000.maskMove105 v10264/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove126;v07233/EN.Certificate.ReplayGluingRows.Block073.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v12365/EN.Certificate.ReplayGluingRows.B\
      lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v09967/EN.Certificate.Repla\
      yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v12724/EN.Cer\
      tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133\
      \x3bv07286/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove54 v12417/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove80 v10016/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove107 v12728/EN.Certificate.ReplayGluingRows.Block\
      073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133;v07281/EN.Certificate.ReplayGl\
      uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v12440/EN.Certifi\
      cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v100\
      37/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove107 v12717/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0001.maskMove133;v07263/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove55 v12401/EN.Certificate.ReplayGluingRows.Block073.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09932/EN.Certificate.ReplayGluingRows\
      .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v12696/EN.Certificate.Re\
      playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134;v07233/EN.\
      Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
      56 v12365/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0000.maskMove82 v09841/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove107 v12632/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
      b657caa4c1b7.MaskMoves.Part0001.maskMove134;v04354/EN.Certificate.ReplayGluingRows.Block\
      073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v06747/EN.Certificate.ReplayGlu\
      ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v06747/EN.Certific\
      ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v092\
      78/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
      skMove137;v04366/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0000.maskMove62 v06773/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0000.maskMove85 v06779/EN.Certificate.ReplayGluingRows.Block073.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v09311/EN.Certificate.ReplayGluingRows\
      .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137;v04342/EN.Certificate.Re\
      playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v06689/EN.C\
      ertificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8\
      6 v06722/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove115 v09237/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove137"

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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
    ";;;;;v01293 v02049;v02641 v03034;v02675 v02958;v02662 v02958;v02565 v02861;v01324 v02080;\
      v04079 v04571 v05511 v06424;v01366 v02143;v04092 v04590 v05532 v06452;v01304 v02060;v040\
      74 v04566 v05497 v06410;v04079 v04571 v05504 v06417;v02656 v03044;v05546 v06466 v09624 v\
      10226;v02690 v02964;v05567 v06494 v09659 v10240;v02669 v02968;v05560 v06487 v09652 v1024\
      0;v02580 v02871;v05497 v06410 v09619 v10221;v05553 v06473 v09631 v10233;v07226 v12341 v0\
      9869 v12657;v07269 v12383 v09883 v12664;v07263 v12401 v09897 v12664;v07252 v12378 v0986\
      2 v12650;v07226 v12341 v09806 v12593;v04330 v06675 v06675 v09191;v04342 v06689 v06696 v0\
      9210;v04324 v06662 v06668 v09184"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v01293/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove13 v02049/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove29;v02641/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove17 v03034/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove34;v02675/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove17 v02958/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v02662/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v02958/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v02565/EN.Certificate.ReplayGluin\
    gRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v02861/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v01324/EN.Certifica\
    te.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02080/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;v0407\
    9/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4\
    7 v04571/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove73 v05511/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove99 v06424/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove123;v01366/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove13 v02143/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove29;v04092/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v04590/EN.Certificate.ReplayGluingRows.Block073.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v05532/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v06452/EN.Certificate.ReplayGluingR\
    ows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123;v01304/EN.Certificate.Repla\
    yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02060/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;v04074/EN.Cer\
    tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v04566\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7\
    3 v05497/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove99 v06410/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove123;v04079/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove49 v04571/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove75 v05504/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove99 v06417/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove123;v02656/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v03044/EN.Certificate.ReplayGluingRows.Bl\
    ock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v05546/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v06466/EN.Certificate.Repla\
    yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v09624/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v10226/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127;v026\
    90/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    17 v02964/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove33;v05567/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove51 v06494/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove77 v09659/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove104 v10240/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove126;v02669/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v02968/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v05560/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v06487/EN.Certificate.ReplayGluin\
    gRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v09652/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v10240/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127;v02580/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v02\
    871/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e34;v05497/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove51 v06410/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove77 v09619/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove105 v10221/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove129;v05553/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove51 v06473/EN.Certificate.ReplayGluingRows.Block073.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v09631/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v10233/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127;v07226/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v12341/EN.Certificate.R\
    eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v09869/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v12657/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134;\
    v07269/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move54 v12383/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove80 v09883/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove107 v12664/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove134;v07263/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove54 v12401/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove80 v09897/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v12664/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133;v07252/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v12378/EN.Certificate.Repla\
    yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v09862/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v12650/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134;v072\
    26/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    56 v12341/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove82 v09806/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove107 v12593/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove134;v04330/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove62 v06675/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove85 v06675/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v09191/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137;v04342/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v06689/EN.Certificate.ReplayGlu\
    ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v06696/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v09210/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137;v04324/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v\
    06662/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove85 v06668/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove115 v09184/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove137"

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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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

end EN.Certificate.ReplayGluingRows.Block073.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block073.Rows000From000

open EN.Certificate.ReplayGluingRows.Block073
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v03262 v03508;v03197 v03443;v03246 v03492;v03197 v03443;v02732 v03065;v05581 v06508 v076\
    78 v08041;v02766 v03080;v05609 v06543 v07700 v08054;v02656 v03044;v05546 v06466 v07654 v08028;\
    v05588 v06515 v07685 v08048;v03265 v03511;v08392 v08970 v10656 v10891;v03200 v03446;v08404 v08\
    988 v10670 v10905;v03249 v03495;v08411 v08995 v10677 v10910;v03203 v03449;v08350 v08921 v1062\
    8 v10877;v08398 v08976 v10663 v10898;v09799 v12586 v13055 v13363;v09834 v12621 v13098 v13376;v\
    09848 v12639 v13082 v13350;v09813 v12600 v13068 v13331;v09820 v12607 v13062 v13370;v07749 v105\
    79 v10579 v11455;v07768 v10607 v10614 v11461;v07755 v10488 v10537 v11434"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v03262/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove19 v03508/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove35;v03197/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove20 v03443/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove36;v03246/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove20 v03492/EN.Certificate.ReplayGluingRows.Block073.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36;v03197/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v03443/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38;v02732/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v03065/EN.Certificate.Rep\
    layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v05581/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v06508/EN.C\
    ertificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v076\
    78/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    100 v08041/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove124;v02766/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove15 v03080/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove31;v05609/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove50 v06543/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove76 v07700/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v08054/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124;v02656/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v03044/EN.Certificate.ReplayGlu\
    ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v05546/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v06466/EN.Certifi\
    cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v07654/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v0\
    8028/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve124;v05588/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove50 v06515/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove76 v07685/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove100 v08048/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove124;v03265/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove19 v03511/EN.Certificate.ReplayGluingRows.Block073.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v08392/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v08970/EN.Certificate.ReplayGluingRow\
    s.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v10656/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v10891/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v03200/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove20 v03446/\
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36;\
    v08404/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move53 v08988/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove79 v10670/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove106 v10905/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove132;v03249/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove20 v03495/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove36;v08411/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v08995/EN.Certificate.ReplayGluingRows.Bloc\
    k073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v10677/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v10910/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v03203/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v03449/EN.Cer\
    tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38;v08350\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    3 v08921/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove79 v10628/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove106 v10877/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove131;v08398/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove52 v08976/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove78 v10663/EN.Certificate.ReplayGluingRows.Block073.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v10898/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v09799/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12586/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v13055/EN.Certificate.Rep\
    layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v13363/EN.Certifi\
    cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135;v09834/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v1\
    2621/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve83 v13098/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove108 v13376/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove135;v09848/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove57 v12639/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove83 v13082/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove108 v13350/EN.Certificate.ReplayGluingRows.Block073.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135;v09813/EN.Certificate.ReplayGluingRows.Bloc\
    k073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12600/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v13068/EN.Certificate.ReplayG\
    luingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v13331/EN.Certificate\
    .ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135;v09820/EN.Cer\
    tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12607\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8\
    3 v13062/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove108 v13370/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove135;v07749/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove64 v10579/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove87 v10579/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove116 v11455/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove138;v07768/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v10607/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v10614/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v11461/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138;v07755/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v10488/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v1\
    0537/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve116 v11434/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove138"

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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
    ";;;;;;;v03147 v03393;v03176 v03422;v03163 v03409;v02745 v03006;v05602 v06536 v07691 v08001;v02\
    761 v02985;v05672 v06641 v07700 v08015;v02690 v02964;v05567 v06494 v07665 v07994;v05630 v0657\
    1 v07696 v08008;v03200 v03446;v08404 v08988 v10502 v10811;v03150 v03396;v08452 v09062 v10516 v\
    10811;v03179 v03425;v08458 v09068 v10523 v10818;v03166 v03412;v08378 v08956 v10495 v10806;v084\
    24 v09014 v10509 v10818;v09827 v12614 v13089 v13267;v09988 v12703 v13098 v13281;v10002 v12689 \
    v13082 v13260;v09918 v12685 v13075 v13253;v09953 v12696 v13094 v13274;v07775 v10600 v10600 v11\
    408;v07854 v10691 v10698 v11414;v07815 v10509 v10558 v11401"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v03147/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove19 v03393/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove35;v03176/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove19 v03422/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove35;v03163/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove19 v03409/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v02745/EN.Certificate.ReplayGluingRows.Block0\
    73.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v03006/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v05602/EN.Certificate.ReplayGlu\
    ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v06536/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v07691/EN.Certifi\
    cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v08001/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124;v\
    02761/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove16 v02985/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove31;v05672/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove50 v06641/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove76 v07700/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove101 v08015/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove124;v02690/EN.Certificate.ReplayGluingRows.Block073.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v02964/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v05567/EN.Certificate.ReplayGluingRow\
    s.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v06494/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v07665/EN.Certificate.R\
    eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v07994/EN.Certi\
    ficate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124;v05630/\
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 \
    v06571/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move76 v07696/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove101 v08008/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove124;v03200/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove19 v03446/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove35;v08404/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove52 v08988/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v10502/EN.Certificate.ReplayGluingRows.Bloc\
    k073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v10811/EN.Certificate.ReplayGluingR\
    ows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v03150/EN.Certificate.Repla\
    yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 v03396/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v08452/EN.Cer\
    tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v09062\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7\
    8 v10516/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove106 v10811/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove132;v03179/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove19 v03425/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove35;v08458/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove52 v09068/EN.Certificate.ReplayGluingRows.Block073.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v10523/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v10818/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132;v03166/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 v03412/EN.Certificate.Rep\
    layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v08378/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v08956/EN.C\
    ertificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v104\
    95/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    106 v10806/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove132;v08424/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove52 v09014/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove78 v10509/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove106 v10818/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove131;v09827/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12614/EN.Certificate.ReplayGluingRows.Block0\
    73.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v13089/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v13267/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135;v09988/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12703/EN.Certi\
    ficate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v13098/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 \
    v13281/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move135;v10002/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove57 v12689/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove84 v13082/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove109 v13260/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove135;v09918/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12685/EN.Certificate.ReplayGluingRows.Block073.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v13075/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v13253/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135;v09953/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12696/EN.Certifica\
    te.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v13094/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v132\
    74/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    135;v07775/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove64 v10600/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove87 v10600/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove116 v11408/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove138;v07854/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove64 v10691/EN.Certificate.ReplayGluingRows.Block073.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v10698/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v11414/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138;v07815/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v10509/EN.Certificate.R\
    eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v10558/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v11401/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138"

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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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

end EN.Certificate.ReplayGluingRows.Block073.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block073.Rows008From000

open EN.Certificate.ReplayGluingRows.Block073
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v03234 v03480;v03176 v03422;v02685 v02989;v05595 v06529 v07665 v07968;v02706 v03010;v0\
    5658 v06627 v07672 v07975;v02669 v02968;v05560 v06487 v07661 v07962;v05623 v06564 v07665 v0796\
    8;v03249 v03495;v08411 v08995 v10551 v10844;v03179 v03425;v08458 v09068 v10565 v10858;v03237 v\
    03483;v08472 v09082 v10572 v10865;v03182 v03428;v08385 v08963 v10544 v10837;v08431 v09021 v105\
    58 v10851;v09841 v12632 v13075 v13306;v10016 v12728 v13121 v13313;v10037 v12717 v13115 v13300;\
    v09932 v12696 v13111 v13294;v09967 v12724 v13075 v13306;v07762 v10586 v10586 v11327;v07828 v10\
    642 v10649 v11333;v07794 v10495 v10544 v11320"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v03234/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove19 v03480/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove35;v03176/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove22 v03422/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove38;v02685/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove16 v02989/EN.Certificate.ReplayGluingRows.Block073.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v05595/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v06529/EN.Certificate.ReplayGluingRow\
    s.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v07665/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v07968/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124;v02706/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v03010/\
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;\
    v05658/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move50 v06627/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove76 v07672/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove101 v07975/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove124;v02669/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove16 v02968/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove32;v05560/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v06487/EN.Certificate.ReplayGluingRows.Bloc\
    k073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v07661/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v07962/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124;v05623/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v06564/EN.Cer\
    tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v07665\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10\
    3 v07968/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove125;v03249/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove19 v03495/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove35;v08411/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove52 v08995/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove78 v10551/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v10844/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v03179/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove20 v03425/EN.Certificate.ReplayGluin\
    gRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36;v08458/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v09068/EN.Certifica\
    te.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v10565/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v108\
    58/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    131;v03237/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove19 v03483/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove35;v08472/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove52 v09082/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove78 v10572/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove106 v10865/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v03182/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v03428/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38;v08385/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v08963/EN.Certificate.Rep\
    layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v10544/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v10837/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v0\
    8431/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve52 v09021/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove78 v10558/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove106 v10851/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove131;v09841/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove57 v12632/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove83 v13075/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v13306/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135;v10016/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12728/EN.Certificate.ReplayG\
    luingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v13121/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v13313/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135;v10037\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    7 v12717/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove84 v13115/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove109 v13300/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove135;v09932/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove57 v12696/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove83 v13111/EN.Certificate.ReplayGluingRows.Block073.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v13294/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135;v09967/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12724/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v13075/EN.Certificate.Rep\
    layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v13306/EN.Certifi\
    cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove136;v07762/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v1\
    0586/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve87 v10586/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove116 v11327/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove138;v07828/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove64 v10642/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove87 v10649/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove116 v11333/EN.Certificate.ReplayGluingRows.Block073.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138;v07794/EN.Certificate.ReplayGluingRows.Bloc\
    k073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v10495/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v10544/EN.Certificate.ReplayG\
    luingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v11320/EN.Certificate\
    .ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138"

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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
    ";;;;;;;;;v03147 v03393;v02601 v02892;v05504 v06417 v07637 v07898;v02614 v02913;v05532 v06452 v\
    07644 v07905;v02580 v02871;v05497 v06410 v07631 v07892;v05511 v06424 v07637 v07898;v03203 v034\
    49;v08350 v08921 v10446 v10766;v03166 v03412;v08378 v08956 v10460 v10780;v03182 v03428;v08385 \
    v08963 v10467 v10787;v03153 v03399;v08344 v08915 v10439 v10759;v08357 v08928 v10453 v10773;v09\
    806 v12593 v13034 v13220;v09883 v12664 v13051 v13227;v09897 v12664 v13047 v13214;v09862 v1265\
    0 v13041 v13208;v09869 v12657 v13034 v13220;v07717 v10432 v10432 v11288;v07736 v10460 v10467 v\
    11294;v07723 v10418 v10425 v11281"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v03147/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove21 v03393/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove37;v02601/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove15 v02892/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove32;v05504/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove50 v06417/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v07637/EN.Certificate.ReplayGluingRows.Bloc\
    k073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v07898/EN.Certificate.ReplayGluingR\
    ows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124;v02614/EN.Certificate.Repla\
    yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v02913/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v05532/EN.Cer\
    tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v06452\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7\
    6 v07644/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove101 v07905/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove124;v02580/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove15 v02871/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove32;v05497/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove50 v06410/EN.Certificate.ReplayGluingRows.Block073.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v07631/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v07892/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124;v05511/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v06424/EN.Certificate.Rep\
    layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v07637/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v07898/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125;v0\
    3203/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve21 v03449/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove37;v08350/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove52 v08921/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove78 v10446/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove106 v10766/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove131;v03166/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove20 v03412/EN.Certificate.ReplayGluingRows.Block0\
    73.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36;v08378/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v08956/EN.Certificate.ReplayGlu\
    ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v10460/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v10780/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v03182/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove21 v\
    03428/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove37;v08385/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove52 v08963/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove78 v10467/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove106 v10787/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove131;v03153/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove21 v03399/EN.Certificate.ReplayGluingRows.Block073.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37;v08344/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v08915/EN.Certificate.ReplayGluingRow\
    s.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v10439/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v10759/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v08357/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v08928/\
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 \
    v10453/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move106 v10773/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove131;v09806/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove57 v12593/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove83 v13034/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove108 v13220/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove135;v09883/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12664/EN.Certificate.ReplayGluingRows.Bl\
    ock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v13051/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v13227/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135;v09897/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12664/EN.C\
    ertificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v130\
    47/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    109 v13214/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove135;v09862/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove57 v12650/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove83 v13041/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove108 v13208/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove135;v09869/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12657/EN.Certificate.ReplayGluingRows.Block0\
    73.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v13034/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v13220/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove136;v07717/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v10432/EN.Certi\
    ficate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v10432/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 \
    v11288/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move138;v07736/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove64 v10460/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove87 v10467/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove116 v11294/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove138;v07723/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v10418/EN.Certificate.ReplayGluingRows.Block073.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v10425/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v11281/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138"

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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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

end EN.Certificate.ReplayGluingRows.Block073.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block073.Rows008From000

open EN.Certificate.ReplayGluingRows.Block073
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v01387 v02164;v04103 v04601 v05622 v06556;v01408 v02201;v04115 v04619 v05643 v06584;\
    v01329 v02085;v04085 v04577 v05559 v06479;v04108 v04606 v05594 v06521;v02737 v03069;v05587 v06\
    514 v09672 v10253;v02749 v03009;v05608 v06542 v09705 v10274;v02689 v02993;v05601 v06535 v0969\
    8 v10269;v02606 v02896;v05510 v06423 v09637 v10239;v05594 v06521 v09677 v10258;v07220 v12340 v\
    09952 v12716;v07245 v12358 v09966 v12723;v07239 v12371 v09980 v12734;v07232 v12347 v09917 v126\
    84;v07225 v12352 v09826 v12613;v04353 v06746 v06746 v09277;v04359 v06753 v06759 v09297;v04335 \
    v06681 v06721 v09236"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;v01387/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove13 v02164/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove29;v04103/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove47 v04601/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove73 v05622/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v06556/EN.Certificate.ReplayGluingRows.Block073.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123;v01408/EN.Certificate.ReplayGluingRows.Bl\
    ock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove14 v02201/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30;v04115/EN.Certificate.Repla\
    yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v04619/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74 v05643/EN.Cer\
    tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v06584\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12\
    3;v01329/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove14 v02085/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove30;v04085/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove48 v04577/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove74 v05559/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove99 v06479/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove123;v04108/EN.Certificate.ReplayGluingRows.Block073.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v04606/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v05594/EN.Certificate.ReplayGluingR\
    ows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v06521/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123;v02737/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v03069/EN.Cer\
    tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v05587\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    1 v06514/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove77 v09672/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove104 v10253/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove127;v02749/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove18 v03009/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove33;v05608/EN.Certificate.ReplayGluingRows.Block073.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v06542/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v09705/EN.Certificate.ReplayGluingRows.Bl\
    ock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v10274/EN.Certificate.ReplayGluin\
    gRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128;v02689/EN.Certificate.Rep\
    layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v02993/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v05601/EN.C\
    ertificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v065\
    35/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    77 v09698/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove104 v10269/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove130;v02606/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove17 v02896/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove34;v05510/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove51 v06423/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v09637/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove105 v10239/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129;v05594/EN.Certificate.ReplayGlu\
    ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v06521/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v09677/EN.Certifi\
    cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove105 v10258/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129;v\
    07220/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove54 v12340/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove80 v09952/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove107 v12716/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove134;v07245/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove54 v12358/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove80 v09966/EN.Certificate.ReplayGluingRows.Block073.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v12723/EN.Certificate.ReplayGluingRows.Bloc\
    k073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134;v07239/EN.Certificate.ReplayGluingR\
    ows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v12371/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09980/EN.Certificate\
    .ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v12734/EN.Cer\
    tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134;v0723\
    2/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    5 v12347/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove81 v09917/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove107 v12684/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove134;v07225/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove54 v12352/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove80 v09826/EN.Certificate.ReplayGluingRows.Block073.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v12613/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134;v04353/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v06746/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v06746/EN.Certificate.Rep\
    layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v09277/EN.Certifi\
    cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137;v04359/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v0\
    6753/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve86 v06759/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove115 v09297/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove137;v04335/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove63 v06681/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove86 v06721/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove115 v09236/EN.Certificate.ReplayGluingRows.Block073.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137"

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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
    ";;;;;;;;;;;v15996 v16158 v16365 v16600 v16365 v16600 v18268 v18696 v16827 v21722 v18328 v\
      22305 v18328 v22305 v25713 v25940;v04115 v04619 v05629 v06570;v15998 v16161 v16369 v1660\
      5 v16367 v16603 v18269 v18698 v16828 v21725 v18332 v22310 v18331 v22309 v25715 v25943;v0\
      4085 v04577 v05517 v06430;v15993 v16154 v16356 v16589 v16350 v16582 v18256 v18682 v1682\
      3 v21717 v18317 v22292 v18310 v22284 v25699 v25924;v15997 v16159 v16361 v16595 v16366 v1\
      6601 v18263 v18690 v16818 v21711 v18302 v22275 v18323 v22299 v25707 v25933;v05587 v0651\
      4 v07684 v08046;v16360 v16594 v18261 v18688 v17148 v17367 v20187 v20455 v24584 v25217 v2\
      7589 v28405 v24965 v25422 v29193 v29337;v05608 v06542 v07695 v08006;v16363 v16598 v1826\
      7 v18695 v17152 v17372 v20190 v20457 v24586 v25220 v27591 v28408 v24968 v25423 v29171 v2\
      9315;v05601 v06535 v07670 v07973;v16362 v16597 v18266 v18694 v17151 v17371 v20189 v2045\
      2 v24585 v25219 v27590 v28407 v24967 v25419 v29163 v29307;v05510 v06423 v07643 v07903;v1\
      6349 v16581 v18255 v18681 v17137 v17354 v20169 v20439 v24565 v25195 v27559 v28371 v2493\
      5 v25396 v29144 v29277;v16361 v16595 v18262 v18689 v17150 v17369 v20182 v20450 v24573 v2\
      5204 v27568 v28381 v24959 v25417 v29184 v29328;v16815 v21708 v18322 v22298 v24570 v2520\
      1 v27582 v28397 v19915 v23560 v20257 v23752 v27669 v32303 v29792 v33269;v16820 v21712 v1\
      8325 v22301 v24577 v25208 v27587 v28403 v19917 v23562 v20260 v23755 v27671 v32305 v2979\
      5 v33272;v16819 v21714 v18327 v22304 v24574 v25206 v27584 v28400 v19919 v23565 v20263 v2\
      3759 v27672 v32307 v29796 v33274;v16817 v21709 v18316 v22291 v24563 v25193 v27558 v2837\
      0 v19911 v23555 v20252 v23746 v27648 v32279 v29768 v33242;v16816 v21710 v18301 v22274 v2\
      4571 v25203 v27567 v28380 v19906 v23549 v20239 v23731 v27639 v32269 v29758 v33231;v1607\
      0 v16629 v16629 v17881 v17186 v18770 v22380 v23048 v17186 v22380 v18770 v23048 v19280 v2\
      6354 v26354 v30610;v16072 v16631 v16632 v17885 v17187 v18771 v22381 v23050 v17188 v2238\
      3 v18775 v23054 v19281 v26355 v26358 v30612;v16067 v16619 v16625 v17875 v17169 v18740 v2\
      2360 v23014 v17181 v22368 v18757 v23033 v19269 v26320 v26330 v30589"

/-- Consecutive entries of Row011From000Witnesses, part 0. -/
noncomputable def Row011From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;v15996/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
    s.Pa\
    rt0001.maskMove149 v16158/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove176 v16365/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove202 v16600/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove218 v16365/EN.Certificate.ReplayGluingRows.Block073.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v16600/EN.Certificate.ReplayGluingRows.Bloc\
    k073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v18268/EN.Certificate.ReplayGluingR\
    ows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v18696/EN.Certificate.Repla\
    yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v16827/EN.Certifica\
    te.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v21722/EN.C\
    ertificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v18\
    328/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e353 v22305/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove366 v18328/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove379 v22305/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove391 v25713/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove405 v25940/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove419;v04115/EN.Certificate.ReplayGluingRows.Block073.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v04619/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v05629/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v06570/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145;v15998/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v16161/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178 v1\
    6369/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve202 v16605/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove218 v16367/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove233 v16603/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove248 v18269/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove263 v18698/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v16828/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v21725/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v18332/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v22310/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v18331/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v22309/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 \
    v25715/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move405 v25943/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove419;v04085/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove58 v04577/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove111 v05517/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove139 v06430/EN.Certificate.ReplayGluingRows.Block073.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove145;v15993/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v16154/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178 v16356/EN.Certificate.ReplayGlu\
    ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v16589/EN.Certificate.R\
    eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v16350/EN.Certi\
    ficate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v16582/\
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove24\
    8 v18256/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove263 v18682/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove280 v16823/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove303 v21717/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove329 v18317/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove353 v22292/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v18310/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v22284/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v25699/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v25924/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419;v15997/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150 v161\
    59/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    177 v16361/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove202 v16595/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove218 v16366/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove233 v16601/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove248 v18263/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove263 v18690/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v16818/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v21711/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v18302/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v22275/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v18323/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v2\
    2299/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve391 v25707/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove405 v25933/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove419;v05587/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove59 v06514/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove112 v07684/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove140 v08046/EN.Certificate.ReplayGluingRows.Block073.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v16360/EN.Certificate.ReplayGluingRows.Bl\
    ock073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154 v16594/EN.Certificate.ReplayGluin\
    gRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181 v18261/EN.Certificate.Rep\
    layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v18688/EN.Certifi\
    cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v17148/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v\
    17367/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove250 v20187/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove264 v20455/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove281 v24584/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove304 v25217/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove330 v27589/EN.Certificate.ReplayGluingRows.Block073.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v28405/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v24965/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v25422/EN.Certificate.ReplayGlu\
    ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v29193/EN.Certificate.R\
    eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v29337/EN.Certi\
    ficate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420;v05608/\
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 \
    v06542/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move112 v07695/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove141 v08006/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove146;v16363/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove154 v16598/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove181 v18267/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v18695/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v17152/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v17372/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v20190/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v20457/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v24586\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    4 v25220/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove330 v27591/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove354 v28408/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove367 v24968/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove380 v25423/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove393 v29171/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v29315/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420;v05601/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v06535/EN.Certificate.ReplayG\
    luingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v07670/EN.Certificate\
    .ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v07973/EN.Cer\
    tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v1636\
    2/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    54 v16597/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove181 v18266/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove204 v18694/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove220 v17151/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove235 v17371/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove250 v20189/EN.Certificate.ReplayGluingRows.Block073.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v20452/EN.Certificate.ReplayGluingRows.Bloc\
    k073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v24585/EN.Certificate.ReplayGluingR\
    ows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v25219/EN.Certificate.Repla\
    yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v27590/EN.Certifica\
    te.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v28407/EN.C\
    ertificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v24\
    967/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e380 v25419/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove393 v29163/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove406 v29307/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove420;v05510/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove59 v06423/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove112 v07643/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140 v07903/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v16349/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154 v16581/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181 v18255/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v18681/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v1\
    7137/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve235 v17354/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove250 v20169/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove264 v20439/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove281 v24565/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove304 v25195/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v27559/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v28371/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v24935/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v25396/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v29144/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v29277/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420;\
    v16361/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move155 v16595/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove182 v18262/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove205 v18689/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove221 v17150/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove235 v17369/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v20182/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v20450/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v24573/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v25204/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v27568/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v28381\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove36\
    7 v24959/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove380 v25417/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove392 v29184/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove406 v29328/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove420"

/-- Consecutive entries of Row011From000Witnesses, part 1. -/
noncomputable def Row011From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v16815/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove159 v21708/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186 v18322/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v22298/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v24570/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v25201/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v27582/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v283\
    97/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    291 v19915/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove309 v23560/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove335 v20257/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove356 v23752/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove369 v27669/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove382 v32303/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v29792/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v33269/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423;v16820/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159 v21712/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186 v18325/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v2\
    2301/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve223 v24577/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove238 v25208/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove253 v27587/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove268 v28403/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove291 v19917/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v23562/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v20260/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v23755/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v27671/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v32305/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v29795/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 \
    v33272/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move423;v16819/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove160 v21714/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove187 v18327/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove207 v22304/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove223 v24574/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v25206/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v27584/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v28400/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v19919/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v23565/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v20263\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove35\
    6 v23759/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove369 v27672/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove382 v32307/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove395 v29796/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove409 v33274/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove423;v16817/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160 v21709/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187 v18316/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v22291/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v24563/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v25193/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v275\
    58/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    268 v28370/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove291 v19911/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove310 v23555/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove336 v20252/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove356 v23746/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove369 v27648/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v32279/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v29768/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v33242/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423;v16816/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159 v21710/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186 v1\
    8301/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve207 v22274/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove223 v24571/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove238 v25203/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove253 v27567/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove268 v28380/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v19906/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v23549/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v20239/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v23731/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v27639/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v32269/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 \
    v29758/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move409 v33231/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove423;v16070/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove166 v16629/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove193 v16629/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove211 v17881/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v17186/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v18770/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v22380/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v23048/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v17186/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v22380\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    5 v18770/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove361 v23048/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove374 v19280/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove387 v26354/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove400 v26354/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove413 v30610/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427;v16072/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v16631/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v16632/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v17885/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v17187/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v187\
    71/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    257 v22381/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove273 v23050/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove297 v17188/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove320 v22383/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove346 v18775/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove361 v23054/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v19281/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v26355/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v26358/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v30612/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427;v16067/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v1\
    6619/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve194 v16625/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove211 v17875/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove227 v17169/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove242 v18740/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove257 v22360/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v23014/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v17181/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v22368/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v18757/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v23033/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v19269/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 \
    v26320/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move400 v26330/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove413 v30589/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove427"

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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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

end EN.Certificate.ReplayGluingRows.Block073.Rows008From000
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block073 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block073



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block073.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block073.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block073.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block073.Rows032From000.Row033From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block073.Rows032From000.Row033From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block073.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block073.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block073.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block073.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block073
end
end
