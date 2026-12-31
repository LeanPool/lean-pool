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
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P071

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block058.Rows016From000

open EN.Certificate.ReplayGluingRows.Block058
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v18273 v18705 v19191 v19719 v19191 v19719 v20881 v21025 v25723 v25955 v2\
    6271 v26975 v26271 v26975 v30394 v30862;v18274 v18706 v19190 v19718 v19194 v19722 v20879 v2102\
    3 v25720 v25952 v26269 v26974 v26275 v26971 v30391 v30859;v28274 v28358 v31320 v31662 v28579 v\
    28832 v32890 v33006 v37218 v37303 v38900 v39014 v37304 v37431 v39496 v39678;v28274 v28343 v313\
    36 v31685 v28564 v28817 v32875 v32991 v37218 v37285 v38899 v38993 v37286 v37420 v39475 v39657;\
    v28262 v28319 v31334 v31683 v28540 v28783 v32859 v32975 v37213 v37277 v38892 v38984 v37269 v37\
    414 v39466 v39648;v28278 v28362 v31337 v31686 v28583 v28836 v32896 v33012 v37221 v37312 v3890\
    7 v39028 v37314 v37438 v39510 v39692;v28269 v28336 v31335 v31684 v28557 v28810 v32860 v32976 v\
    37212 v37268 v38883 v38974 v37278 v37413 v39445 v39627;v22206 v22783 v22938 v23306 v25896 v268\
    08 v30471 v30957 v26300 v30551 v27087 v31053 v30555 v36840 v36887 v37949;v22193 v22768 v22927 \
    v23293 v25872 v26781 v30462 v30946 v26295 v30534 v27070 v31034 v30538 v36823 v36874 v37934;v22\
    213 v22796 v22946 v23318 v25902 v26815 v30477 v30967 v26308 v30569 v27114 v31079 v30577 v3685\
    4 v36908 v37973;v22214 v22798 v22945 v23320 v25915 v26834 v30480 v30970 v26304 v30567 v27100 v\
    31077 v30580 v36861 v36902 v37975;v22215 v22797 v22947 v23319 v25911 v26830 v30478 v30968 v263\
    10 v30566 v27105 v31076 v30583 v36853 v36895 v37963"

/-- Consecutive entries of Row022From000Witnesses, part 0. -/
noncomputable def Row022From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v18273/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.M\
    askMoves.Part0001.maskMove192 v18705/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove226 v19191/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v19719/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v19191/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v19719/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v20881/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v21025/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v25723/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463 \
    v25955/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move493 v26271/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove517 v26975/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove541 v26271/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove564 v26975/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove583 v30394/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove617 v30862/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove665;v18274/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192 v18706/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v19190/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v19718/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v19194\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    5 v19722/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove335 v20879/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove369 v21023/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove422 v25720/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove464 v25952/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove494 v26269/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove517 v26974/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v26275/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove564 v26971/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583 v30391/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove620 v30859/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove668;v282\
    74/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    198 v28358/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove230 v31320/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove258 v31662/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove288 v28579/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove319 v28832/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove339 v32890/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v33006/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v37218/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v37303/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v38900/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v39014/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v3\
    7304/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve567 v37431/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove588 v39496/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove624 v39678/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove673;v28274/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove199 v28343/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v31336/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v31685/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v28564/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v28817/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v32875/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v32991/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 \
    v37218/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move471 v37285/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove498 v38899/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove521 v38993/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove546 v37286/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove567 v37420/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v39475/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v39657/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove673;v28262/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v28319/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v31334/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v31683\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    8 v28540/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove319 v28783/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove339 v32859/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove378 v32975/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove431 v37213/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove470 v37277/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v38892/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v38984/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v37269/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove567 v37414/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove587 v39466/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v396\
    48/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    673;v28278/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove199 v28362/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove230 v31337/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove258 v31686/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove288 v28583/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove319 v28836/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v32896/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v33012/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v37221/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468 v37312/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v38907/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v3\
    9028/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve546 v37314/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove567 v37438/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove588 v39510/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove624 v39692/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove673;v28269/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v28336/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v31335/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v31684/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v28557/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v28810/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v32860/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 \
    v32976/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move432 v37212/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove471 v37268/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove498 v38883/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove521 v38974/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove546 v37278/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove567 v37413/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v39445/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v39627/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove673;v22206/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v22783/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v22938\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove26\
    8 v23306/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove298 v25896/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove322 v26808/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove342 v30471/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove384 v30957/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove437 v26300/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v30551/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v27087/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v31053/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v30555/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v36840/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove593 v368\
    87/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    627 v37949/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove677;v22193/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove206 v22768/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove234 v22927/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove268 v23293/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove298 v25872/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v26781/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v30462/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v30946/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v26295/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v30534/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v2\
    7070/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve524 v31034/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove550 v30538/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove570 v36823/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove593 v36874/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove628 v37934/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove678;v22213/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v22796/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v22946/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v23318/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v25902/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v26815/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 \
    v30477/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move384 v30967/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove437 v26308/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove475 v30569/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove502 v27114/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove524 v31079/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v30577/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v36854/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove592 v36908/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove627 v37973/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove677"

/-- Consecutive entries of Row022From000Witnesses, part 1. -/
noncomputable def Row022From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v22214/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v22798\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove23\
    4 v22945/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove268 v23320/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove298 v25915/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove322 v26834/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove342 v30480/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove384 v30970/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v26304/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v30567/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v27100/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v31077/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v30580/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v368\
    61/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    593 v36902/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove627 v37975/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove677;v22215/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove206 v22797/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove234 v22947/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove268 v23319/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v25911/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v26830/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v30478/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v30968/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v26310/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v3\
    0566/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve502 v27105/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove524 v31076/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove550 v30583/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove570 v36853/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove593 v36895/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove628 v37963/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove678"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
    ";;;;;;;;;;;;;;;;;;;;;;;v18276 v18708 v19193 v19721 v19193 v19721 v20878 v21022 v25719 v25\
      951 v26273 v26970 v26273 v26970 v30390 v30858;v28275 v28360 v31321 v31663 v28581 v28834 \
      v32891 v33007 v37219 v37302 v38901 v39013 v37302 v37430 v39495 v39677;v28276 v28345 v313\
      40 v31689 v28566 v28819 v32876 v32992 v37217 v37284 v38898 v38992 v37284 v37419 v39474 v\
      39656;v28264 v28321 v31339 v31688 v28542 v28785 v32861 v32977 v37211 v37276 v38891 v3898\
      3 v37267 v37412 v39465 v39647;v28280 v28365 v31341 v31690 v28586 v28839 v32898 v33014 v3\
      7222 v37309 v38908 v39025 v37309 v37435 v39507 v39689;v28271 v28338 v31339 v31688 v2855\
      9 v28812 v32861 v32977 v37211 v37267 v38882 v38973 v37276 v37412 v39444 v39626;v22207 v2\
      2784 v22939 v23307 v25898 v26810 v30472 v30958 v26302 v30552 v27088 v31054 v30552 v3683\
      9 v36886 v37948;v22194 v22769 v22928 v23294 v25874 v26783 v30463 v30947 v26297 v30535 v2\
      7071 v31035 v30535 v36822 v36873 v37933;v22217 v22800 v22950 v23322 v25904 v26817 v3047\
      9 v30969 v26314 v30574 v27116 v31084 v30571 v36852 v36906 v37969;v22218 v22802 v22949 v2\
      3323 v25918 v26837 v30483 v30973 v26306 v30572 v27101 v31082 v30572 v36858 v36901 v37971\
      \x3bv22219 v22801 v22950 v23322 v25913 v26832 v30479 v30969 v26314 v30571 v27106 v31081 \
      v30574 v36852 v36894 v37962"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v18276/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove192 v18708/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove226 v19193/EN.Certificate.ReplayGluingRows.Block058.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v19721/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v19193/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v19721/EN.Certificate.ReplayGlu\
    ingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v20878/EN.Certificate.R\
    eplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v21022/EN.Certi\
    ficate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v25719/\
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove46\
    3 v25951/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove493 v26273/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove517 v26970/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove541 v26273/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove564 v26970/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove583 v30390/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove617 v30858/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove665;v28275/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v28360/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v31321/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v31663/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v285\
    81/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    319 v28834/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove339 v32891/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove378 v33007/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove431 v37219/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove468 v37302/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove498 v38901/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v39013/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v37302/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove567 v37430/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v39495/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v39677/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove673;v2\
    8276/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve199 v28345/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove230 v31340/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove258 v31689/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove288 v28566/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove319 v28819/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v32876/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v32992/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v37217/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove470 v37284/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v38898/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 v38992/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 \
    v37284/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move567 v37419/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove588 v39474/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove624 v39656/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove673;v28264/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove199 v28321/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v31339/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v31688/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v28542/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v28785/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v32861/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v32977\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove43\
    1 v37211/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove470 v37276/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove498 v38891/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove521 v38983/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove546 v37267/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove567 v37412/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove587 v39465/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v39647/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove673;v28280/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v28365/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v31341/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v316\
    90/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    288 v28586/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove319 v28839/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove339 v32898/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove378 v33014/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove431 v37222/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove468 v37309/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v38908/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove520 v39025/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v37309/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove567 v37435/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove588 v39507/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove624 v3\
    9689/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve673;v28271/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove199 v28338/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove230 v31339/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove259 v31688/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove289 v28559/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v28812/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v32861/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v32977/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v37211/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471 v37267/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v38882/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove521 \
    v38973/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move546 v37276/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove567 v37412/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove588 v39444/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove624 v39626/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove673;v22207/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v22784/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v22939/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v23307/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v25898/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v26810/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v30472\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove38\
    4 v30958/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove437 v26302/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove475 v30552/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove502 v27088/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove524 v31054/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove550 v30552/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v36839/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove593 v36886/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove627 v37948/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove677;v22194/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v22769/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v229\
    28/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    268 v23294/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove298 v25874/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove322 v26783/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove342 v30463/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove385 v30947/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove438 v26297/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v30535/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v27071/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v31035/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v30535/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v36822/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove593 v3\
    6873/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve628 v37933/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove678;v22217/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove206 v22800/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove234 v22950/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove268 v23322/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v25904/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v26817/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v30479/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v30969/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v26314/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475 v30574/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 \
    v27116/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move524 v31084/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove550 v30571/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove570 v36852/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove592 v36906/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove627 v37969/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove677;v22218/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v22802/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v22949/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v23323/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v25918/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v26837\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    2 v30483/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove384 v30973/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove437 v26306/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove475 v30572/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove502 v27101/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove524 v31082/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v30572/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v36858/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove593 v36901/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove627 v37971/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove677;v22219/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v228\
    01/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    234 v22950/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove269 v23322/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove299 v25913/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove322 v26832/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove342 v30479/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove387 v30969/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v26314/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476 v30571/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v27106/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v31081/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v30574/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v3\
    6852/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve593 v36894/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove628 v37962/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove678"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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

end EN.Certificate.ReplayGluingRows.Block058.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block058.Rows024From000

open EN.Certificate.ReplayGluingRows.Block058
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v24221 v26438 v26616 v28253 v26616 v28253 v35162 v35193 v26993 v36790 \
    v30990 v37890 v30990 v37890 v38016 v43665;v24214 v26430 v26608 v28251 v26599 v28209 v35151 v35\
    182 v26985 v36781 v30984 v37883 v30977 v37875 v38012 v43660;v24222 v26439 v26619 v28239 v2661\
    7 v28199 v35145 v35176 v26995 v36791 v30994 v37895 v30992 v37891 v38018 v43667;v24223 v26440 v\
    26618 v28244 v26620 v28248 v35161 v35192 v26994 v36792 v30991 v37894 v30993 v37896 v38017 v436\
    68;v24224 v26442 v26623 v28254 v26622 v28233 v35158 v35189 v26997 v36794 v30994 v37895 v30995 \
    v37893 v38018 v43667;v27443 v27756 v28530 v28772 v28530 v28772 v35218 v35249 v38280 v38525 v38\
    382 v38648 v38382 v38648 v44046 v44102;v27439 v27752 v28528 v28770 v28503 v28745 v35207 v3523\
    8 v38276 v38521 v38378 v38644 v38373 v38639 v44044 v44100;v27427 v27735 v28516 v28758 v28486 v\
    28718 v35201 v35232 v38260 v38499 v38384 v38650 v38358 v38616 v44037 v44093;v27434 v27743 v285\
    21 v28763 v28525 v28767 v35217 v35248 v38281 v38526 v38383 v38649 v38385 v38651 v44047 v44103;\
    v27442 v27755 v28531 v28773 v28510 v28752 v35214 v35245 v38269 v38514 v38384 v38650 v38367 v38\
    633 v44037 v44093"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v24221/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove207 v26438/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove235 v26616/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v28253/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v26616/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v28253/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v35162/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v35193/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v26993\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove47\
    8 v36790/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove503 v30990/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove525 v37890/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove551 v30990/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove571 v37890/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove594 v38016/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove629 v43665/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove679;v24214/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v26430/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v26608/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v28251/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v265\
    99/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    323 v28209/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove343 v35151/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove390 v35182/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove443 v26985/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove478 v36781/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove504 v30984/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v37883/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove551 v30977/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v37875/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove594 v38012/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove631 v43660/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove681;v2\
    4222/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve208 v26439/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove236 v26619/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove270 v28239/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove300 v26617/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove323 v28199/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v35145/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v35176/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443 v26995/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v36791/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove504 v30994/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v37895/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove551 \
    v30992/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move571 v37891/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove594 v38018/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove631 v43667/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove681;v24223/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove207 v26440/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v26618/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v28244/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v26620/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v28248/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v35161/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v35192\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove44\
    2 v26994/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove477 v36792/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove503 v30991/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove525 v37894/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove551 v30993/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove571 v37896/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove594 v38017/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove630 v43668/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove680;v24224/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v26442/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v26623/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v282\
    54/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    300 v26622/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove323 v28233/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove343 v35158/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove391 v35189/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove444 v26997/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove477 v36794/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove504 v30994/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v37895/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove552 v30995/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v37893/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove594 v38018/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove633 v4\
    3667/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve683;v27443/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove210 v27756/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove238 v28530/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove271 v28772/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove301 v28530/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v28772/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v35218/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v35249/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v38280/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v38525/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v38382/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 \
    v38648/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move553 v38382/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove573 v38648/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove596 v44046/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove635 v44102/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove685;v27439/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v27752/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v28528/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v28770/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v28503/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v28745/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v35207\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    2 v35238/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove445 v38276/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove479 v38521/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove505 v38378/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove527 v38644/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove553 v38373/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove573 v38639/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v44044/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove635 v44100/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove685;v27427/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v27735/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v285\
    16/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    271 v28758/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove301 v28486/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove324 v28718/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove344 v35201/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove392 v35232/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove445 v38260/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v38499/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v38384/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v38650/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v38358/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove573 v38616/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v4\
    4037/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve635 v44093/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove685;v27434/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove210 v27743/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove238 v28521/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove271 v28763/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v28525/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v28767/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v35217/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v35248/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v38281/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v38526/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 \
    v38383/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move527 v38649/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove553 v38385/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove573 v38651/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove596 v44047/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove636 v44103/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove686;v27442/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v27755/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v28531/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v28773/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v28510/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v28752\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    4 v35214/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove393 v35245/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove446 v38269/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove479 v38514/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove505 v38384/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove528 v38650/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove554 v38367/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove573 v38633/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v44037/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove637 v44093/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove687"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;v24213 v26429 v26598 v28208 v26598 v28208 v35148 v35179 v26984 v3678\
    0 v30976 v37874 v30976 v37874 v38011 v43659;v24216 v26432 v26602 v28205 v26609 v28198 v35142 v\
    35173 v26989 v36784 v30981 v37880 v30986 v37884 v38015 v43663;v24217 v26433 v26601 v28206 v266\
    12 v28247 v35150 v35181 v26986 v36783 v30978 v37879 v30987 v37889 v38013 v43664;v24220 v26437 \
    v26606 v28210 v26614 v28232 v35149 v35180 v26991 v36788 v30981 v37880 v30989 v37886 v38015 v43\
    663;v27439 v27752 v28503 v28745 v28528 v28770 v35207 v35238 v38276 v38521 v38373 v38639 v3837\
    8 v38644 v44044 v44100;v27437 v27750 v28502 v28744 v28502 v28744 v35204 v35235 v38275 v38520 v\
    38372 v38638 v38372 v38638 v44043 v44099;v27425 v27733 v28499 v28741 v28485 v28717 v35198 v352\
    29 v38259 v38498 v38375 v38641 v38357 v38615 v44036 v44092;v27430 v27739 v28500 v28742 v28524 \
    v28766 v35206 v35237 v38277 v38522 v38374 v38640 v38381 v38647 v44045 v44101;v27438 v27751 v28\
    504 v28746 v28509 v28751 v35205 v35236 v38268 v38513 v38375 v38641 v38366 v38632 v44036 v44092"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v24213/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove207 v26429/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove235 v26598/EN.Certificate.ReplayGluingRows.Block058.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v28208/EN.Certificate.ReplayGluingRows.Block0\
    58.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v26598/EN.Certificate.ReplayGluingRow\
    s.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v28208/EN.Certificate.ReplayG\
    luingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v35148/EN.Certificate\
    .ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v35179/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v2698\
    4/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove4\
    78 v36780/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.m\
    askMove503 v30976/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0004.maskMove525 v37874/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0004.maskMove551 v30976/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0004.maskMove571 v37874/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0004.maskMove594 v38011/EN.Certificate.ReplayGluingRows.Block058.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0004.maskMove629 v43659/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove679;v24216/EN.Certificate.ReplayGluingR\
    ows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v26432/EN.Certificate.Repla\
    yGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v26602/EN.Certifica\
    te.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v28205/EN.C\
    ertificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v26\
    609/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e323 v28198/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove343 v35142/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove390 v35173/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove443 v26989/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove477 v36784/EN.Certificate.ReplayGluingRows.Block058.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove503 v30981/EN.Certificate.ReplayGluingRows.Block058.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v37880/EN.Certificate.ReplayGluingRows.Bl\
    ock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove551 v30986/EN.Certificate.ReplayGluin\
    gRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v37884/EN.Certificate.Rep\
    layGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove594 v38015/EN.Certifi\
    cate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove629 v43663/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove679;v\
    24217/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove207 v26433/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove235 v26601/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove270 v28206/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove300 v26612/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove323 v28247/EN.Certificate.ReplayGluingRows.Block058.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v35150/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v35181/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v26986/EN.Certificate.ReplayGlu\
    ingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove477 v36783/EN.Certificate.R\
    eplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v30978/EN.Certi\
    ficate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v37879/\
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove55\
    1 v30987/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove571 v37889/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove594 v38013/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove630 v43664/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove680;v24220/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove207 v26437/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v26606/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v28210/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v26614/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v28232/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v35149/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v351\
    80/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    442 v26991/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove477 v36788/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove503 v30981/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove526 v37880/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove552 v30989/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove571 v37886/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove594 v38015/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove632 v43663/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove682;v27439/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v27752/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v28503/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v2\
    8745/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve301 v28528/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove324 v28770/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove344 v35207/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove394 v35238/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove447 v38276/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v38521/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v38373/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v38639/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v38378/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove573 v38644/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v44044/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove639 \
    v44100/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move689;v27437/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove210 v27750/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove238 v28502/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove271 v28744/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove301 v28502/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v28744/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v35204/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v35235/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v38275/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v38520/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v38372\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove52\
    7 v38638/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove553 v38372/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove573 v38638/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove596 v44043/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove635 v44099/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove685;v27425/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v27733/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v28499/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v28741/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v28485/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v28717/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v351\
    98/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    392 v35229/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove445 v38259/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove479 v38498/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove505 v38375/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove527 v38641/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove553 v38357/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove573 v38615/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v44036/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove635 v44092/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove685;v27430/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v27739/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v2\
    8500/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve271 v28742/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove301 v28524/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove324 v28766/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove344 v35206/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove395 v35237/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v38277/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v38522/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v38374/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v38640/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v38381/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove573 v38647/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 \
    v44045/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move640 v44101/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove690;v27438/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove210 v27751/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove238 v28504/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove271 v28746/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v28509/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v28751/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v35205/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v35236/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v38268/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v38513\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove50\
    5 v38375/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove528 v38641/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove554 v38366/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove573 v38632/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove596 v44036/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove637 v44092/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove687"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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

end EN.Certificate.ReplayGluingRows.Block058.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block058.Rows024From000

open EN.Certificate.ReplayGluingRows.Block058
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v24226 v26444 v26626 v28195 v26626 v28195 v35141 v35172 v27006 v3679\
    8 v31003 v37902 v31003 v37902 v38024 v43674;v24227 v26445 v26625 v28196 v26638 v28237 v35144 v\
    35175 v27000 v36797 v30997 v37901 v31009 v37919 v38021 v43676;v24230 v26449 v26630 v28200 v266\
    40 v28229 v35143 v35174 v27008 v36802 v31006 v37904 v31015 v37913 v38026 v43675;v27427 v27735 \
    v28486 v28718 v28516 v28758 v35201 v35232 v38260 v38499 v38358 v38616 v38384 v38650 v44037 v44\
    093;v27425 v27733 v28485 v28717 v28499 v28741 v35198 v35229 v38259 v38498 v38357 v38615 v3837\
    5 v38641 v44036 v44092;v27420 v27727 v28482 v28714 v28482 v28714 v35197 v35228 v38262 v38501 v\
    38360 v38618 v38360 v38618 v44038 v44094;v27421 v27728 v28483 v28715 v28514 v28756 v35200 v352\
    31 v38261 v38500 v38359 v38617 v38390 v38656 v44040 v44096;v27426 v27734 v28487 v28719 v28506 \
    v28748 v35199 v35230 v38264 v38503 v38362 v38620 v38369 v38635 v44039 v44095"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v24226/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove207 v26444/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove235 v26626/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v28195/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v26626/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v28195/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v35141/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v35172/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v270\
    06/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    478 v36798/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove503 v31003/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove525 v37902/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove551 v31003/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove571 v37902/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove594 v38024/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove629 v43674/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove679;v24227/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v26445/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v26625/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v28196/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v2\
    6638/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve323 v28237/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove343 v35144/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove389 v35175/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove442 v27000/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove477 v36797/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v30997/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v37901/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove551 v31009/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v37919/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove594 v38021/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove630 v43676/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove680;\
    v24230/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move207 v26449/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove235 v26630/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove270 v28200/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove300 v26640/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove323 v28229/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v35143/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v35174/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v27008/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove477 v36802/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v31006/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v37904\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove55\
    1 v31015/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove571 v37913/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove594 v38026/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove630 v43675/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove680;v27427/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove210 v27735/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v28486/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v28718/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v28516/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v28758/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v35201/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v352\
    32/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    447 v38260/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove480 v38499/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove506 v38358/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove527 v38616/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove553 v38384/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove573 v38650/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v44037/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove639 v44093/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove689;v27425/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v27733/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v28485/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v2\
    8717/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve301 v28499/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove324 v28741/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove344 v35198/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove394 v35229/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove447 v38259/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v38498/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v38357/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v38615/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v38375/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove573 v38641/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v44036/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove639 \
    v44092/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move689;v27420/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove210 v27727/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove238 v28482/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove271 v28714/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove301 v28482/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v28714/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v35197/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v35228/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v38262/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v38501/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v38360\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove52\
    7 v38618/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove553 v38360/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove573 v38618/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove596 v44038/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove635 v44094/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove685;v27421/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v27728/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v28483/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v28715/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v28514/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v28756/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v352\
    00/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    395 v35231/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove448 v38261/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove480 v38500/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove506 v38359/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove527 v38617/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove553 v38390/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove573 v38656/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v44040/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove640 v44096/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove690;v27426/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v27734/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v2\
    8487/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve271 v28719/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove301 v28506/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove324 v28748/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove344 v35199/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove395 v35230/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v38264/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v38503/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v38362/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v38620/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v38369/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove573 v38635/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 \
    v44039/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move637 v44095/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove687"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v24232 v26451 v26633 v28242 v26633 v28242 v35160 v35191 v26999 v368\
    05 v30998 v37917 v30998 v37917 v38020 v43679;v24233 v26453 v26645 v28249 v26635 v28230 v35157 \
    v35188 v27004 v36807 v31011 v37921 v31000 v37912 v38022 v43677;v27434 v27743 v28525 v28767 v28\
    521 v28763 v35217 v35248 v38281 v38526 v38385 v38651 v38383 v38649 v44047 v44103;v27430 v2773\
    9 v28524 v28766 v28500 v28742 v35206 v35237 v38277 v38522 v38381 v38647 v38374 v38640 v44045 v\
    44101;v27421 v27728 v28514 v28756 v28483 v28715 v35200 v35231 v38261 v38500 v38390 v38656 v383\
    59 v38617 v44040 v44096;v27429 v27737 v28519 v28761 v28519 v28761 v35216 v35247 v38284 v38529 \
    v38388 v38654 v38388 v38654 v44049 v44105;v27431 v27740 v28526 v28768 v28507 v28749 v35213 v35\
    244 v38270 v38515 v38392 v38658 v38368 v38634 v44041 v44097"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v24232/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0001.maskMove207 v26451/EN.Certificate.ReplayGluingRows.Block058.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v26633/EN.Certificate.ReplayGluing\
      Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v28242/EN.Certificat\
      e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v26633\
      /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
      Move323 v28242/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0002.maskMove343 v35160/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0003.maskMove388 v35191/EN.Certificate.ReplayGluingRows.Block058.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v26999/EN.Certificate.ReplayGluingRows\
      .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v36805/EN.Certificate.Re\
      playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v30998/EN.\
      Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
      525 v37917/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0004.maskMove551 v30998/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0004.maskMove571 v37917/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0004.maskMove594 v38020/EN.Certificate.ReplayGluingRows.Blo\
      ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove629 v43679/EN.Certificate.Replay\
      GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove679;v24233/EN.Cert\
      ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 \
      v26453/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      1.maskMove236 v26645/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0002.maskMove270 v28249/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0002.maskMove300 v26635/EN.Certificate.ReplayGluingRows.Block05\
      8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v28230/EN.Certificate.ReplayGlui\
      ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v35157/EN.Certific\
      ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v351\
      88/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
      skMove444 v27004/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0003.maskMove478 v36807/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0003.maskMove504 v31011/EN.Certificate.ReplayGluingRows.Block058.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v37921/EN.Certificate.ReplayGluingRo\
      ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove552 v31000/EN.Certificate.\
      ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v37912/E\
      N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
      ve594 v38022/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0004.maskMove631 v43677/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0005.maskMove683;v27434/EN.Certificate.ReplayGluingRows.Block058.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v27743/EN.Certificate.ReplayGluingRows.B\
      lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v28525/EN.Certificate.Repl\
      ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v28767/EN.Ce\
      rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
      1 v28521/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      002.maskMove324 v28763/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
      askMoves.Part0002.maskMove344 v35217/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
      b657caa4c1b7.MaskMoves.Part0003.maskMove392 v35248/EN.Certificate.ReplayGluingRows.Block\
      058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v38281/EN.Certificate.ReplayGl\
      uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v38526/EN.Certif\
      icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v3\
      8385/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
      maskMove527 v38651/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0004.maskMove553 v38383/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0004.maskMove573 v38649/EN.Certificate.ReplayGluingRows.Block058.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v44047/EN.Certificate.ReplayGluing\
      Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove635 v44103/EN.Certificat\
      e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove685;v27430\
      /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
      Move209 v27739/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0001.maskMove237 v28524/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0002.maskMove271 v28766/EN.Certificate.ReplayGluingRows.Block058.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v28500/EN.Certificate.ReplayGluingRows\
      .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v28742/EN.Certificate.Re\
      playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v35206/EN.\
      Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
      392 v35237/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0003.maskMove445 v38277/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0003.maskMove479 v38522/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v38381/EN.Certificate.ReplayGluingRows.Blo\
      ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v38647/EN.Certificate.Replay\
      GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v38374/EN.Cert\
      ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove573 \
      v38640/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      4.maskMove596 v44045/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0004.maskMove635 v44101/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0005.maskMove685;v27421/EN.Certificate.ReplayGluingRows.Block05\
      8.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v27728/EN.Certificate.ReplayGlui\
      ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v28514/EN.Certific\
      ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v287\
      56/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
      skMove301 v28483/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0002.maskMove324 v28715/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0002.maskMove344 v35200/EN.Certificate.ReplayGluingRows.Block058.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v35231/EN.Certificate.ReplayGluingRo\
      ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v38261/EN.Certificate.\
      ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 v38500/E\
      N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
      ve505 v38390/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0004.maskMove527 v38656/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0004.maskMove553 v38359/EN.Certificate.ReplayGluingRows.Block058.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove573 v38617/EN.Certificate.ReplayGluingRows.B\
      lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v44040/EN.Certificate.Repl\
      ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove635 v44096/EN.Ce\
      rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove68\
      5;v27429/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove210 v27737/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove238 v28519/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
      b657caa4c1b7.MaskMoves.Part0002.maskMove271 v28761/EN.Certificate.ReplayGluingRows.Block\
      058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v28519/EN.Certificate.ReplayGl\
      uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v28761/EN.Certif\
      icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v3\
      5216/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
      maskMove392 v35247/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0003.maskMove445 v38284/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0003.maskMove480 v38529/EN.Certificate.ReplayGluingRows.Block058.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v38388/EN.Certificate.ReplayGluing\
      Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v38654/EN.Certificat\
      e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v38388\
      /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
      Move573 v38654/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0004.maskMove596 v44049/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0004.maskMove635 v44105/EN.Certificate.ReplayGluingRows.Block058.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove685;v27431/EN.Certificate.ReplayGluingRows\
      .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v27740/EN.Certificate.Re\
      playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v28526/EN.\
      Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
      271 v28768/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0002.maskMove301 v28507/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0002.maskMove324 v28749/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v35213/EN.Certificate.ReplayGluingRows.Blo\
      ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v35244/EN.Certificate.Replay\
      GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v38270/EN.Cert\
      ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove479 \
      v38515/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      3.maskMove505 v38392/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0004.maskMove528 v38658/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0004.maskMove554 v38368/EN.Certificate.ReplayGluingRows.Block05\
      8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove573 v38634/EN.Certificate.ReplayGlui\
      ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v44041/EN.Certific\
      ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove637 v440\
      97/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
      skMove687"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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

end EN.Certificate.ReplayGluingRows.Block058.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block058.Rows024From000

open EN.Certificate.ReplayGluingRows.Block058
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v24236 v26458 v26650 v28234 v26650 v28234 v35155 v35186 v27013 v36\
    814 v31015 v37913 v31015 v37913 v38026 v43675;v27442 v27755 v28510 v28752 v28531 v28773 v3521\
    4 v35245 v38269 v38514 v38367 v38633 v38384 v38650 v44037 v44093;v27438 v27751 v28509 v28751 v\
    28504 v28746 v35205 v35236 v38268 v38513 v38366 v38632 v38375 v38641 v44036 v44092;v27426 v277\
    34 v28506 v28748 v28487 v28719 v35199 v35230 v38264 v38503 v38369 v38635 v38362 v38620 v44039 \
    v44095;v27431 v27740 v28507 v28749 v28526 v28768 v35213 v35244 v38270 v38515 v38368 v38634 v38\
    392 v38658 v44041 v44097;v27441 v27754 v28511 v28753 v28511 v28753 v35211 v35242 v38272 v3851\
    7 v38369 v38635 v38369 v38635 v44039 v44095"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v24236/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove207 v26458/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove235 v26650/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v28234/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v26650/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v28234/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v35155/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v35186/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v2\
    7013/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve478 v36814/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove503 v31015/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove526 v37913/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove552 v31015/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove572 v37913/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove595 v38026/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove634 v43675/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove684;v27442/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v27755/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v28510/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v28752/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 \
    v28531/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move324 v28773/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove344 v35214/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove394 v35245/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove447 v38269/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove480 v38514/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v38367/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v38633/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v38384/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 v38650/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597 v44037/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove641 v44093\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove69\
    1;v27438/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove209 v27751/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove237 v28509/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove271 v28751/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove301 v28504/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove324 v28746/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v35205/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v35236/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v38268/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v38513/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v38366/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v386\
    32/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    553 v38375/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove574 v38641/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove597 v44036/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove641 v44092/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove691;v27426/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove209 v27734/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v28506/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v28748/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v28487/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v28719/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v35199/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v3\
    5230/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve445 v38264/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove479 v38503/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove505 v38369/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove527 v38635/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove553 v38362/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove573 v38620/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v44039/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove635 v44095/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove685;v27431/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v27740/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v28507/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 \
    v28749/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move301 v28526/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove324 v28768/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove344 v35213/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove394 v35244/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove447 v38270/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v38515/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v38368/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v38634/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove553 v38392/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 v38658/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597 v44041\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove64\
    1 v44097/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove691;v27441/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove210 v27754/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove238 v28511/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove271 v28753/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove301 v28511/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v28753/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v35211/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v35242/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v38272/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480 v38517/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v383\
    69/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    528 v38635/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove554 v38369/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove574 v38635/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove597 v44039/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove638 v44095/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove688"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24221 v26438 v26616 v28253 v26616 v28253 v35162 v35193 v26993 v3\
    6790 v30990 v37890 v30990 v37890 v38016 v43665;v24214 v26430 v26608 v28251 v26599 v28209 v3515\
    1 v35182 v26985 v36781 v30984 v37883 v30977 v37875 v38012 v43660;v24222 v26439 v26619 v28239 v\
    26617 v28199 v35145 v35176 v26995 v36791 v30994 v37895 v30992 v37891 v38018 v43667;v24223 v264\
    40 v26618 v28244 v26620 v28248 v35161 v35192 v26994 v36792 v30991 v37894 v30993 v37896 v38017 \
    v43668;v24224 v26442 v26623 v28254 v26622 v28233 v35158 v35189 v26997 v36794 v30994 v37895 v30\
    995 v37893 v38018 v43667"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24221/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove211 v26438/EN.Certificate.ReplayGluingRows.Block058.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove239 v26616/EN.Certificate.ReplayGluingRows.Block058.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v28253/EN.Certificate.ReplayGluingRows.Bl\
    ock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v26616/EN.Certificate.ReplayGluin\
    gRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v28253/EN.Certificate.Rep\
    layGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v35162/EN.Certifi\
    cate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v35193/EN\
    .Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v\
    26993/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove482 v36790/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove507 v30990/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0004.maskMove529 v37890/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0004.maskMove555 v30990/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0004.maskMove575 v37890/EN.Certificate.ReplayGluingRows.Block058.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v38016/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove642 v43665/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove692;v24214/EN.Certificate.ReplayGlu\
    ingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v26430/EN.Certificate.R\
    eplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v26608/EN.Certi\
    ficate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v28251/\
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    2 v26599/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove325 v28209/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove345 v35151/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove398 v35182/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove451 v26985/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove482 v36781/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v30984/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove529 v37883/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove555 v30977/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v37875/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v38012/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove644 v436\
    60/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    694;v24222/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove212 v26439/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove240 v26619/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove272 v28239/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove302 v26617/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove325 v28199/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v35145/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v35176/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v26995/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove482 v36791/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v30994/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove529 v3\
    7895/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve555 v30992/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove575 v37891/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove598 v38018/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove644 v43667/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove694;v24223/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v26440/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v26618/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v28244/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v26620/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v28248/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v35161/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 \
    v35192/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move450 v26994/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove481 v36792/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove507 v30991/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove529 v37894/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove555 v30993/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v37896/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v38017/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove643 v43668/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove693;v24224/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v26442/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v26623\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    2 v28254/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove302 v26622/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove325 v28233/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove345 v35158/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove399 v35189/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove452 v26997/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v36794/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v30994/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove530 v37895/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove556 v30995/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v37893/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v380\
    18/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    646 v43667/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove696"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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

end EN.Certificate.ReplayGluingRows.Block058.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block058.Rows024From000

open EN.Certificate.ReplayGluingRows.Block058
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24213 v26429 v26598 v28208 v26598 v28208 v35148 v35179 v26984 v\
    36780 v30976 v37874 v30976 v37874 v38011 v43659;v24216 v26432 v26602 v28205 v26609 v28198 v351\
    42 v35173 v26989 v36784 v30981 v37880 v30986 v37884 v38015 v43663;v24217 v26433 v26601 v28206 \
    v26612 v28247 v35150 v35181 v26986 v36783 v30978 v37879 v30987 v37889 v38013 v43664;v24220 v26\
    437 v26606 v28210 v26614 v28232 v35149 v35180 v26991 v36788 v30981 v37880 v30989 v37886 v3801\
    5 v43663"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24213/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove211 v26429/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v26598/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v28208/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v26598/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v28208/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v35148/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v35179/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 \
    v26984/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move482 v36780/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove507 v30976/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove529 v37874/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove555 v30976/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove575 v37874/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v38011/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove642 v43659/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove692;v24216/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v26432/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v26602/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v28205\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    2 v26609/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove325 v28198/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove345 v35142/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove398 v35173/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove451 v26989/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove481 v36784/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v30981/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove529 v37880/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove555 v30986/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v37884/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v38015/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove642 v436\
    63/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    692;v24217/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove211 v26433/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove239 v26601/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove272 v28206/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove302 v26612/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove325 v28247/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v35150/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v35181/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450 v26986/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v36783/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v30978/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove529 v3\
    7879/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve555 v30987/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove575 v37889/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove598 v38013/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove643 v43664/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove693;v24220/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v26437/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v26606/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v28210/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v26614/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v28232/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v35149/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 \
    v35180/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move450 v26991/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove481 v36788/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove507 v30981/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove530 v37880/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove556 v30989/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v37886/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v38015/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove645 v43663/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove695"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24226 v26444 v26626 v28195 v26626 v28195 v35141 v35172 v27006 \
    v36798 v31003 v37902 v31003 v37902 v38024 v43674;v24227 v26445 v26625 v28196 v26638 v28237 v35\
    144 v35175 v27000 v36797 v30997 v37901 v31009 v37919 v38021 v43676;v24230 v26449 v26630 v2820\
    0 v26640 v28229 v35143 v35174 v27008 v36802 v31006 v37904 v31015 v37913 v38026 v43675"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24226/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove211 v26444/EN.Certificate.ReplayGluingRows.Block058.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v26626/EN.Certificate.ReplayGluingRows.Block058\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v28195/EN.Certificate.ReplayGluingRows.\
    Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v26626/EN.Certificate.ReplayGlu\
    ingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v28195/EN.Certificate.R\
    eplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v35141/EN.Certi\
    ficate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v35172/\
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove44\
    9 v27006/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove482 v36798/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove507 v31003/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove529 v37902/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove555 v31003/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove575 v37902/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v38024/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove642 v43674/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove692;v24227/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v26445/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v26625/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v281\
    96/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    302 v26638/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove325 v28237/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove345 v35144/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove397 v35175/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove450 v27000/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove481 v36797/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v30997/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove529 v37901/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove555 v31009/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v37919/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v38021/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove643 v4\
    3676/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve693;v24230/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove211 v26449/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove239 v26630/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove272 v28200/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove302 v26640/EN.Certificate.ReplayGluingRows.Block058.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v28229/EN.Certificate.ReplayGluingRows.Block058.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v35143/EN.Certificate.ReplayGluingRows.B\
    lock058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v35174/EN.Certificate.ReplayGlui\
    ngRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450 v27008/EN.Certificate.Re\
    playGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v36802/EN.Certif\
    icate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v31006/E\
    N.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove529 \
    v37904/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move555 v31015/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove575 v37913/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove598 v38026/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove643 v43675/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove693"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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

end EN.Certificate.ReplayGluingRows.Block058.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block058.Rows032From000

open EN.Certificate.ReplayGluingRows.Block058
    EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24232 v26451 v26633 v28242 v26633 v28242 v35160 v35191 v2699\
    9 v36805 v30998 v37917 v30998 v37917 v38020 v43679;v24233 v26453 v26645 v28249 v26635 v28230 v\
    35157 v35188 v27004 v36807 v31011 v37921 v31000 v37912 v38022 v43677"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24232/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove211 v26451/EN.Certificate.ReplayGluingRows.Block058.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v26633/EN.Certificate.ReplayGluingRows.Block05\
    8.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v28242/EN.Certificate.ReplayGluingRows\
    .Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v26633/EN.Certificate.ReplayGl\
    uingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v28242/EN.Certificate.\
    ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v35160/EN.Cert\
    ificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v35191\
    /EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove44\
    9 v26999/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove482 v36805/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove507 v30998/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove529 v37917/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove555 v30998/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove575 v37917/EN.Certificate.ReplayGluingRows.Block058.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v38020/EN.Certificate.ReplayGluingRows.Block\
    058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove642 v43679/EN.Certificate.ReplayGluingRo\
    ws.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove692;v24233/EN.Certificate.Replay\
    GluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v26453/EN.Certificat\
    e.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v26645/EN.Ce\
    rtificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v282\
    49/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    302 v26635/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove325 v28230/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove345 v35157/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove399 v35188/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove452 v27004/EN.Certificate.ReplayGluingRows.Block058.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove482 v36807/EN.Certificate.ReplayGluingRows.Block058.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v31011/EN.Certificate.ReplayGluingRows.Blo\
    ck058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove529 v37921/EN.Certificate.ReplayGluing\
    Rows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove556 v31000/EN.Certificate.Repl\
    ayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v37912/EN.Certific\
    ate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v38022/EN.\
    Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove644 v4\
    3677/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve696"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24236 v26458 v26650 v28234 v26650 v28234 v35155 v35186 v2701\
    3 v36814 v31015 v37913 v31015 v37913 v38026 v43675"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v24236/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove211 v26458/EN.Certificate.ReplayGluingRows.Block058.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v26650/EN.Certificate.ReplayGluingRows.Block0\
    58.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v28234/EN.Certificate.ReplayGluingRow\
    s.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v26650/EN.Certificate.ReplayG\
    luingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v28234/EN.Certificate\
    .ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v35155/EN.Cer\
    tificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v3518\
    6/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove4\
    49 v27013/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003.m\
    askMove482 v36814/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0003.maskMove507 v31015/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0004.maskMove530 v37913/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0004.maskMove556 v31015/EN.Certificate.ReplayGluingRows.Block058.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0004.maskMove576 v37913/EN.Certificate.ReplayGluingRows.Block058.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0004.maskMove599 v38026/EN.Certificate.ReplayGluingRows.Bloc\
    k058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove647 v43675/EN.Certificate.ReplayGluingR\
    ows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove697"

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
      EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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

end EN.Certificate.ReplayGluingRows.Block058.Rows032From000
end
