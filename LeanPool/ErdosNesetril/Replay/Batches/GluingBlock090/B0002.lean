/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block089.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0000


public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P075

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block090.Rows024From000

open EN.Certificate.ReplayGluingRows.Block090
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v19904 v23574 v27635 v32427 v27635 v32427 v38823 v40933 v23547 v43828 \
    v32265 v43912 v32265 v43912 v38866 v44222;v19906 v23575 v27639 v32428 v27637 v32419 v38824 v40\
    915 v23549 v43829 v32269 v43913 v32268 v43909 v38867 v44218;v19905 v23576 v27636 v32429 v2763\
    8 v32430 v38802 v40925 v23548 v43822 v32266 v43879 v32267 v43900 v38845 v44194;v19907 v23578 v\
    27641 v32436 v27640 v32433 v38825 v40936 v23550 v43830 v32271 v43916 v32270 v43914 v38868 v442\
    24;v20279 v23847 v29826 v33688 v28780 v32972 v41027 v41312 v32377 v44835 v41011 v45219 v38542 \
    v44939 v45334 v45500;v20280 v23848 v29825 v33689 v28782 v32974 v41030 v41317 v32376 v44838 v41\
    008 v45223 v38543 v44944 v45333 v45544;v20275 v23844 v29820 v33685 v28775 v32968 v41025 v4131\
    0 v32370 v44831 v41004 v45217 v38532 v44933 v45343 v45540;v20276 v23838 v29823 v33675 v28776 v\
    32959 v40995 v41268 v32372 v44824 v41005 v45175 v38534 v44927 v45318 v45464;v20278 v23846 v298\
    22 v33686 v28779 v32971 v41016 v41291 v32371 v44832 v40993 v45198 v38535 v44935 v45317 v45527;\
    v20281 v23849 v29829 v33694 v28783 v32975 v41028 v41314 v32374 v44834 v41013 v45220 v38537 v44\
    937 v45327 v45510"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v19904/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove176 v23574/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove202 v27635/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v32427/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v27635/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v32427/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v38823/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v40933/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v23547\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    2 v43828/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove353 v32265/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove378 v43912/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove394 v32265/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove408 v43912/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove423 v38866/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v44222/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472;v19906/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178 v23575/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v27639/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v32428/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v276\
    37/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    252 v32419/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove264 v38824/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove282 v40915/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove304 v23549/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove324 v43829/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove355 v32269/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v43913/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v32268/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v43909/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v38867/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v44218/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473;v1\
    9905/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve177 v23576/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove203 v27636/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove227 v32429/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove240 v27638/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove252 v32430/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v38802/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v40925/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v23548/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v43822/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v32266/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v43879/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 \
    v32267/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move408 v43900/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove423 v38845/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove452 v44194/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove473;v19907/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove178 v23578/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v27641/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v32436/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v27640/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v32433/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v38825/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v40936\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    4 v23550/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove324 v43830/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove355 v32271/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove378 v43916/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove394 v32270/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove408 v43914/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v38868/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v44224/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473;v20279/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181 v23847/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v29826/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v336\
    88/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    243 v28780/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove254 v32972/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove267 v41027/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove284 v41312/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove307 v32377/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove327 v44835/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v41011/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v45219/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v38542/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v44939/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v45334/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v4\
    5500/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve476;v20280/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove182 v23848/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove212 v29825/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove229 v33689/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove243 v28782/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v32974/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v41030/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v41317/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v32376/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v44838/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 v41008/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 \
    v45223/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move397 v38543/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove411 v44944/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove426 v45333/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove455 v45544/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove476;v20275/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove181 v23844/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v29820/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v33685/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v28775/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v32968/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v41025\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    4 v41310/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove307 v32370/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove327 v44831/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove362 v41004/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove380 v45217/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove397 v38532/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v44933/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v45343/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v45540/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476;v20276/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181 v23838/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v298\
    23/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    229 v33675/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove243 v28776/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove254 v32959/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove267 v40995/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove284 v41268/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove307 v32372/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v44824/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v41005/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v45175/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v38534/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v44927/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v4\
    5318/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve456 v45464/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove476;v20278/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove182 v23846/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove212 v29822/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove229 v33686/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v28779/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v32971/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v41016/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v41291/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v32371/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v44832/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 \
    v40993/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move380 v45198/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove397 v38535/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove411 v44935/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove426 v45317/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove455 v45527/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove476;v20281/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181 v23849/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v29829/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v33694/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v28783/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v32975\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove26\
    7 v41028/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove284 v41314/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove307 v32374/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove327 v44834/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove362 v41013/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove380 v45220/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v38537/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v44937/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v45327/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v45510/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;v19916 v23575 v27656 v32419 v27656 v32419 v38827 v40912 v23561 v4382\
    9 v32296 v43909 v32296 v43909 v38870 v44217;v19911 v23576 v27646 v32420 v27663 v32430 v38804 v\
    40914 v23555 v43822 v32278 v43878 v32288 v43900 v38847 v44193;v19918 v23579 v27658 v32426 v276\
    70 v32434 v38829 v40920 v23563 v43831 v32298 v43911 v32304 v43915 v38872 v44221;v20292 v23847 \
    v29825 v33667 v28807 v32972 v41008 v41282 v32400 v44835 v41030 v45189 v38580 v44939 v45333 v45\
    497;v20293 v23848 v29826 v33668 v28809 v32974 v41011 v41287 v32399 v44838 v41027 v45193 v3858\
    1 v44944 v45334 v45523;v20277 v23845 v29821 v33664 v28778 v32969 v41006 v41280 v32373 v44833 v\
    41006 v45187 v38536 v44936 v45344 v45519;v20284 v23838 v29822 v33663 v28788 v32959 v40993 v412\
    65 v32390 v44824 v41016 v45172 v38557 v44927 v45317 v45461;v20291 v23846 v29823 v33665 v28806 \
    v32971 v41005 v41278 v32382 v44832 v40995 v45185 v38566 v44935 v45318 v45517;v20294 v23850 v29\
    830 v33673 v28810 v32976 v41009 v41284 v32397 v44836 v41032 v45190 v38575 v44940 v45326 v45507"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v19916/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove176 v23575/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove208 v27656/EN.Certificate.ReplayGluingRows.Block090.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v32419/EN.Certificate.ReplayGluingRows.Block0\
    90.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v27656/EN.Certificate.ReplayGluingRow\
    s.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v32419/EN.Certificate.ReplayG\
    luingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v38827/EN.Certificate\
    .ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v40912/EN.Cer\
    tificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v2356\
    1/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove3\
    22 v43829/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove359 v32296/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove378 v43909/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0003.maskMove395 v32296/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0003.maskMove408 v43909/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0003.maskMove424 v38870/EN.Certificate.ReplayGluingRows.Block090.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v44217/EN.Certificate.ReplayGluingRows.Bloc\
    k090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472;v19911/EN.Certificate.ReplayGluingR\
    ows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove177 v23576/EN.Certificate.Repla\
    yGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v27646/EN.Certifica\
    te.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v32420/EN.C\
    ertificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v27\
    663/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e252 v32430/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove265 v38804/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove282 v40914/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove303 v23555/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove323 v43822/EN.Certificate.ReplayGluingRows.Block090.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove357 v32278/EN.Certificate.ReplayGluingRows.Block090.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v43878/EN.Certificate.ReplayGluingRows.Bl\
    ock090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v32288/EN.Certificate.ReplayGluin\
    gRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v43900/EN.Certificate.Rep\
    layGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v38847/EN.Certifi\
    cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v44193/EN\
    .Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473;v\
    19918/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove176 v23579/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove205 v27658/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove227 v32426/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove240 v27670/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove252 v32434/EN.Certificate.ReplayGluingRows.Block090.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v38829/EN.Certificate.ReplayGluingRows.Block090\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v40920/EN.Certificate.ReplayGluingRows.\
    Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v23563/EN.Certificate.ReplayGlu\
    ingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v43831/EN.Certificate.R\
    eplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v32298/EN.Certi\
    ficate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v43911/\
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    4 v32304/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove408 v43915/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove424 v38872/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove451 v44221/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove472;v20292/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove181 v23847/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v29825/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v33667/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v28807/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v32972/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v41008/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v412\
    82/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    307 v32400/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove327 v44835/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove364 v41030/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove380 v45189/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove397 v38580/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove411 v44939/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v45333/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v45497/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476;v20293/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182 v23848/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v29826/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v3\
    3668/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve243 v28809/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove254 v32974/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove268 v41011/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove284 v41287/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove307 v32399/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v44838/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v41027/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v45193/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v38581/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v44944/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v45334/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 \
    v45523/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move476;v20277/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove181 v23845/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove211 v29821/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove229 v33664/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove243 v28778/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v32969/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v41006/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v41280/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v32373/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v44833/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v41006\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove38\
    0 v45187/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove397 v38536/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove411 v44936/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove426 v45344/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove456 v45519/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove476;v20284/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181 v23838/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v29822/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v33663/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v28788/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v32959/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v409\
    93/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    284 v41265/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove307 v32390/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove327 v44824/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove364 v41016/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove380 v45172/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove397 v38557/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v44927/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v45317/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v45461/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476;v20291/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182 v23846/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v2\
    9823/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve230 v33665/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove243 v28806/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove254 v32971/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove268 v41005/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove284 v41278/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v32382/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v44832/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v40995/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v45185/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v38566/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v44935/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 \
    v45318/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move455 v45517/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove476;v20294/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove181 v23850/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove213 v29830/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove230 v33673/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v28810/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v32976/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v41009/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v41284/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v32397/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v44836\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove36\
    4 v41032/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove380 v45190/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove397 v38575/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove411 v44940/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove428 v45326/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove456 v45507/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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

end EN.Certificate.ReplayGluingRows.Block090.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block090.Rows024From000

open EN.Certificate.ReplayGluingRows.Block090
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v19910 v23581 v27647 v32438 v27647 v32438 v38799 v40924 v23554 v4382\
    0 v32277 v43876 v32277 v43876 v38842 v44189;v19912 v23584 v27665 v32449 v27649 v32441 v38806 v\
    40930 v23556 v43823 v32290 v43902 v32280 v43880 v38849 v44197;v20298 v23854 v29841 v33705 v287\
    99 v32981 v41035 v41303 v32387 v44843 v41038 v45210 v38553 v44948 v45331 v45499;v20300 v23856 \
    v29841 v33706 v28801 v32983 v41038 v41308 v32386 v44846 v41035 v45214 v38554 v44952 v45331 v45\
    538;v20278 v23846 v29824 v33687 v28777 v32970 v41026 v41301 v32371 v44832 v41007 v45208 v3853\
    3 v44934 v45338 v45534;v20285 v23839 v29833 v33677 v28787 v32960 v40996 v41267 v32381 v44825 v\
    41017 v45174 v38545 v44928 v45315 v45463;v20297 v23853 v29833 v33696 v28798 v32980 v41017 v412\
    90 v32380 v44841 v40996 v45197 v38546 v44946 v45315 v45526;v20301 v23857 v29844 v33711 v28802 \
    v32984 v41036 v41305 v32383 v44842 v41040 v45211 v38548 v44938 v45324 v45509"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v19910/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove176 v23581/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove202 v27647/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v32438/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v27647/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v32438/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v38799/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v40924/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v235\
    54/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    322 v43820/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove353 v32277/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove378 v43876/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove394 v32277/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove408 v43876/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove423 v38842/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v44189/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472;v19912/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178 v23584/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v27665/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v32449/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v2\
    7649/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve252 v32441/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove264 v38806/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove281 v40930/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove303 v23556/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove324 v43823/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v32290/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v43902/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v32280/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v43880/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v38849/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v44197/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472;\
    v20298/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move181 v23854/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove211 v29841/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove230 v33705/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove243 v28799/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove254 v32981/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v41035/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v41303/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v32387/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v44843/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v41038/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v45210\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    7 v38553/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove411 v44948/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove426 v45331/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove456 v45499/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove476;v20300/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove181 v23856/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v29841/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v33706/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v28801/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v32983/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v41038/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v413\
    08/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    307 v32386/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove327 v44846/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove362 v41035/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove380 v45214/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove397 v38554/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove411 v44952/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v45331/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v45538/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476;v20278/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181 v23846/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v29824/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v3\
    3687/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve243 v28777/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove254 v32970/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove267 v41026/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove284 v41301/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove307 v32371/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v44832/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v41007/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v45208/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v38533/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v44934/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v45338/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 \
    v45534/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move476;v20285/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove181 v23839/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove211 v29833/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove230 v33677/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove243 v28787/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v32960/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v40996/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v41267/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v32381/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v44825/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v41017\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove38\
    0 v45174/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove397 v38545/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove411 v44928/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove426 v45315/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove456 v45463/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove476;v20297/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181 v23853/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v29833/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v33696/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v28798/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v32980/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v410\
    17/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    284 v41290/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove307 v32380/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove327 v44841/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove362 v40996/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove380 v45197/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove397 v38546/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v44946/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v45315/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v45526/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476;v20301/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181 v23857/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v2\
    9844/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve229 v33711/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove243 v28802/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove254 v32984/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove267 v41036/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove284 v41305/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v32383/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v44842/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v41040/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v45211/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v38548/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v44938/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 \
    v45324/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move456 v45509/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove476"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v19921 v23589 v27676 v32462 v27676 v32462 v38831 v40949 v23567 v438\
    33 v32311 v43919 v32311 v43919 v38874 v44228;v20306 v23862 v29848 v33716 v28824 v32999 v41048 \
    v41331 v32409 v44855 v41063 v45237 v38593 v44955 v45335 v45502;v20310 v23866 v29848 v33722 v28\
    833 v33008 v41063 v41350 v32408 v44859 v41048 v45253 v38594 v44961 v45335 v45553;v20282 v2385\
    1 v29828 v33692 v28784 v32978 v41033 v41316 v32375 v44837 v41014 v45222 v38538 v44941 v45345 v\
    45542;v20289 v23843 v29837 v33682 v28794 v32967 v41003 v41274 v32392 v44828 v41024 v45180 v385\
    59 v44930 v45319 v45466;v20302 v23858 v29837 v33701 v28818 v32993 v41024 v41297 v32384 v44844 \
    v41003 v45203 v38568 v44955 v45319 v45529;v20312 v23869 v29855 v33736 v28836 v33012 v41054 v41\
    342 v32403 v44851 v41068 v45243 v38583 v44941 v45328 v45512"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v19921/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0001.maskMove176 v23589/EN.Certificate.ReplayGluingRows.Block090.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v27676/EN.Certificate.ReplayGluing\
      Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v32462/EN.Certificat\
      e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v27676\
      /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
      Move252 v32462/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0002.maskMove264 v38831/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0002.maskMove281 v40949/EN.Certificate.ReplayGluingRows.Block090.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v23567/EN.Certificate.ReplayGluingRows\
      .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v43833/EN.Certificate.Re\
      playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v32311/EN.\
      Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
      378 v43919/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0003.maskMove394 v32311/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0003.maskMove408 v43919/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v38874/EN.Certificate.ReplayGluingRows.Blo\
      ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v44228/EN.Certificate.Replay\
      GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472;v20306/EN.Cert\
      ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181 \
      v23862/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      1.maskMove211 v29848/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0001.maskMove230 v33716/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0001.maskMove243 v28824/EN.Certificate.ReplayGluingRows.Block09\
      0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v32999/EN.Certificate.ReplayGlui\
      ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v41048/EN.Certific\
      ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v413\
      31/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
      skMove307 v32409/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0002.maskMove327 v44855/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0002.maskMove362 v41063/EN.Certificate.ReplayGluingRows.Block090.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v45237/EN.Certificate.ReplayGluingRo\
      ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v38593/EN.Certificate.\
      ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v44955/E\
      N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
      ve428 v45335/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0003.maskMove456 v45502/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0003.maskMove476;v20310/EN.Certificate.ReplayGluingRows.Block090.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove182 v23866/EN.Certificate.ReplayGluingRows.B\
      lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v29848/EN.Certificate.Repl\
      ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v33722/EN.Ce\
      rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove24\
      3 v28833/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove254 v33008/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
      askMoves.Part0002.maskMove267 v41063/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
      b657caa4c1b7.MaskMoves.Part0002.maskMove284 v41350/EN.Certificate.ReplayGluingRows.Block\
      090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v32408/EN.Certificate.ReplayGl\
      uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v44859/EN.Certif\
      icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 v4\
      1048/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
      maskMove380 v45253/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0003.maskMove397 v38594/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0003.maskMove411 v44961/EN.Certificate.ReplayGluingRows.Block090.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v45335/EN.Certificate.ReplayGluing\
      Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v45553/EN.Certificat\
      e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476;v20282\
      /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
      Move181 v23851/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0001.maskMove211 v29828/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0001.maskMove229 v33692/EN.Certificate.ReplayGluingRows.Block090.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v28784/EN.Certificate.ReplayGluingRows\
      .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v32978/EN.Certificate.Re\
      playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v41033/EN.\
      Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
      284 v41316/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0002.maskMove307 v32375/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0002.maskMove327 v44837/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v41014/EN.Certificate.ReplayGluingRows.Blo\
      ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v45222/EN.Certificate.Replay\
      GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v38538/EN.Cert\
      ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 \
      v44941/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      3.maskMove426 v45345/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0003.maskMove455 v45542/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0003.maskMove476;v20289/EN.Certificate.ReplayGluingRows.Block09\
      0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181 v23843/EN.Certificate.ReplayGlui\
      ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v29837/EN.Certific\
      ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v336\
      82/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
      skMove243 v28794/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0001.maskMove254 v32967/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0002.maskMove267 v41003/EN.Certificate.ReplayGluingRows.Block090.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v41274/EN.Certificate.ReplayGluingRo\
      ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v32392/EN.Certificate.\
      ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v44828/E\
      N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
      ve362 v41024/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0002.maskMove380 v45180/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0003.maskMove397 v38559/EN.Certificate.ReplayGluingRows.Block090.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v44930/EN.Certificate.ReplayGluingRows.B\
      lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v45319/EN.Certificate.Repl\
      ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v45466/EN.Ce\
      rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove47\
      6;v20302/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove182 v23858/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove212 v29837/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
      b657caa4c1b7.MaskMoves.Part0001.maskMove229 v33701/EN.Certificate.ReplayGluingRows.Block\
      090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v28818/EN.Certificate.ReplayGl\
      uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v32993/EN.Certif\
      icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v4\
      1024/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
      maskMove284 v41297/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0002.maskMove307 v32384/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0002.maskMove328 v44844/EN.Certificate.ReplayGluingRows.Block090.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 v41003/EN.Certificate.ReplayGluing\
      Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v45203/EN.Certificat\
      e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v38568\
      /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
      Move411 v44955/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0003.maskMove426 v45319/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0003.maskMove455 v45529/EN.Certificate.ReplayGluingRows.Block090.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove476;v20312/EN.Certificate.ReplayGluingRows\
      .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181 v23869/EN.Certificate.Re\
      playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v29855/EN.\
      Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
      229 v33736/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0001.maskMove243 v28836/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0001.maskMove254 v33012/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v41054/EN.Certificate.ReplayGluingRows.Blo\
      ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v41342/EN.Certificate.Replay\
      GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v32403/EN.Cert\
      ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 \
      v44851/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      2.maskMove362 v41068/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0002.maskMove380 v45243/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0003.maskMove397 v38583/EN.Certificate.ReplayGluingRows.Block09\
      0.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v44941/EN.Certificate.ReplayGlui\
      ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v45328/EN.Certific\
      ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v455\
      12/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
      skMove476"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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

end EN.Certificate.ReplayGluingRows.Block090.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block090.Rows024From000

open EN.Certificate.ReplayGluingRows.Block090
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v20711 v24040 v30118 v34251 v30118 v34251 v41385 v42015 v35527 v44\
    999 v41701 v45528 v41701 v45528 v46429 v46589;v20712 v24041 v30119 v34252 v30126 v34260 v4138\
    7 v42019 v35523 v44993 v41693 v45530 v41708 v45549 v46433 v46593;v20693 v24028 v30083 v34223 v\
    30084 v34224 v41370 v42003 v35502 v44988 v41655 v45508 v41656 v45511 v46421 v46588;v20700 v240\
    21 v30093 v34212 v30073 v34201 v41361 v41984 v35517 v44981 v41676 v45475 v41667 v45465 v46402 \
    v46579;v20706 v24034 v30102 v34233 v30111 v34243 v41377 v41996 v35510 v44971 v41643 v45487 v41\
    686 v45501 v46414 v46587;v20714 v24044 v30123 v34257 v30127 v34262 v41390 v42017 v35529 v4500\
    3 v41706 v45529 v41711 v45541 v46431 v46590"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v20711/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove183 v24040/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove215 v30118/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v34251/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v30118/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v34251/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v41385/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v42015/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v3\
    5527/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve329 v44999/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove366 v41701/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove381 v45528/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove398 v41701/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove412 v45528/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v46429/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v46589/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480;v20712/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184 v24041/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove216 v30119/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v34252/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 \
    v30126/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move255 v34260/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove269 v41387/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove285 v42019/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove308 v35523/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove330 v44993/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v41693/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v45530/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v41708/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v45549/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v46433/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457 v46593\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove47\
    9;v20693/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove183 v24028/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove215 v30083/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove231 v34223/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove244 v30084/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove255 v34224/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v41370/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v42003/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v35502/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v44988/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v41655/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v455\
    08/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    398 v41656/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove412 v45511/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove429 v46421/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove457 v46588/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove479;v20700/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove185 v24021/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v30093/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v34212/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v30073/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v34201/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v41361/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v4\
    1984/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve309 v35517/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove331 v44981/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove368 v41676/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove381 v45475/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove398 v41667/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v45465/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v46402/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v46579/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478;v20706/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184 v24034/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove216 v30102/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 \
    v34233/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move244 v30111/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove255 v34243/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove269 v41377/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove286 v41996/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove309 v35510/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v44971/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v41643/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v45487/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v41686/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v45501/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v46414\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove45\
    8 v46587/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove479;v20714/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove183 v24044/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove215 v30123/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove231 v34257/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove244 v30127/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v34262/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v41390/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v42017/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v35529/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v45003/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v417\
    06/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    381 v45529/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove398 v41711/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove412 v45541/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove429 v46431/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove457 v46590/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove479"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v20716 v24046 v30131 v34266 v30131 v34266 v41393 v42031 v35522 v4\
    4994 v41695 v45556 v41695 v45556 v46448 v46599;v20694 v24029 v30086 v34226 v30085 v34225 v4137\
    1 v42006 v35501 v44987 v41657 v45514 v41654 v45513 v46424 v46596;v20701 v24022 v30096 v34215 v\
    30074 v34202 v41363 v41988 v35515 v44979 v41678 v45481 v41665 v45467 v46406 v46582;v20708 v240\
    36 v30105 v34236 v30112 v34244 v41379 v42000 v35509 v44972 v41645 v45493 v41684 v45503 v46418 \
    v46592;v20717 v24048 v30138 v34275 v30132 v34268 v41396 v42029 v35524 v44997 v41717 v45553 v41\
    698 v45543 v46445 v46597"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v20716/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove183 v24046/EN.Certificate.ReplayGluingRows.Block090.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove215 v30131/EN.Certificate.ReplayGluingRows.Block090.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v34266/EN.Certificate.ReplayGluingRows.Bl\
    ock090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v30131/EN.Certificate.ReplayGluin\
    gRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v34266/EN.Certificate.Rep\
    layGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v41393/EN.Certifi\
    cate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v42031/EN\
    .Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v\
    35522/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove329 v44994/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove366 v41695/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove381 v45556/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove398 v41695/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove412 v45556/EN.Certificate.ReplayGluingRows.Block090.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v46448/EN.Certificate.ReplayGluingRows.Block090\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v46599/EN.Certificate.ReplayGluingRows.\
    Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478;v20694/EN.Certificate.ReplayGlu\
    ingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183 v24029/EN.Certificate.R\
    eplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v30086/EN.Certi\
    ficate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v34226/\
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove24\
    4 v30085/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove255 v34225/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove269 v41371/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove285 v42006/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove308 v35501/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove329 v44987/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v41657/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v45514/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v41654/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v45513/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v46424/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457 v465\
    96/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    477;v20701/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove185 v24022/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove217 v30096/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove231 v34215/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove244 v30074/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove255 v34202/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v41363/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v41988/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v35515/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v44979/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v41678/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v4\
    5481/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve398 v41665/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove412 v45467/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove429 v46406/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove458 v46582/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove478;v20708/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove184 v24036/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove216 v30105/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v34236/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v30112/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v34244/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v41379/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 \
    v42000/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move309 v35509/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove330 v44972/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove367 v41645/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove381 v45493/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove398 v41684/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v45503/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v46418/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v46592/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478;v20717/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185 v24048/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v30138\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove23\
    1 v34275/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove244 v30132/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove255 v34268/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove269 v41396/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove285 v42029/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove309 v35524/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v44997/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v41717/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v45553/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v41698/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v45543/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v464\
    45/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    458 v46597/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove481"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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

end EN.Certificate.ReplayGluingRows.Block090.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block090.Rows024From000

open EN.Certificate.ReplayGluingRows.Block090
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v20690 v24026 v30079 v34220 v30079 v34220 v41368 v42001 v35498 v\
    44986 v41650 v45506 v41650 v45506 v46420 v46594;v20691 v24018 v30080 v34209 v30068 v34197 v413\
    57 v41979 v35500 v44978 v41652 v45473 v41651 v45460 v46398 v46578;v20692 v24027 v30081 v34221 \
    v30082 v34222 v41369 v41991 v35499 v44968 v41638 v45485 v41653 v45496 v46410 v46585;v20695 v24\
    031 v30089 v34230 v30087 v34228 v41372 v42005 v35503 v44991 v41661 v45512 v41660 v45510 v4642\
    3 v46595"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v20690/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove183 v24026/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v30079/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v34220/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v30079/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v34220/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v41368/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v42001/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 \
    v35498/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move329 v44986/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove366 v41650/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove381 v45506/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove398 v41650/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove412 v45506/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v46420/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v46594/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478;v20691/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185 v24018/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v30080/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v34209\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove24\
    4 v30068/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove255 v34197/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove269 v41357/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove286 v41979/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove309 v35500/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove331 v44978/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v41652/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v45473/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v41651/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v45460/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v46398/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v465\
    78/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    478;v20692/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove184 v24027/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove216 v30081/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove231 v34221/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove244 v30082/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove255 v34222/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v41369/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v41991/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v35499/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v44968/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v41638/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v4\
    5485/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve398 v41653/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove412 v45496/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove429 v46410/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove458 v46585/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove478;v20695/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove185 v24031/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v30089/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v34230/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v30087/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v34228/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v41372/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 \
    v42005/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move309 v35503/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove331 v44991/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove368 v41661/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove381 v45512/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove398 v41660/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v45510/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v46423/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v46595/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove480"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v20697 v24017 v30069 v34196 v30069 v34196 v41356 v41976 v35514 \
    v44977 v41663 v45457 v41663 v45457 v46395 v46575;v20698 v24019 v30070 v34198 v30092 v34211 v41\
    359 v41978 v35507 v44967 v41639 v45458 v41674 v45472 v46397 v46577;v20703 v24025 v30078 v3420\
    7 v30097 v34217 v41366 v41986 v35519 v44985 v41672 v45466 v41681 v45477 v46404 v46580"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v20697/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove183 v24017/EN.Certificate.ReplayGluingRows.Block090.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v30069/EN.Certificate.ReplayGluingRows.Block090\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v34196/EN.Certificate.ReplayGluingRows.\
    Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v30069/EN.Certificate.ReplayGlu\
    ingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v34196/EN.Certificate.R\
    eplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v41356/EN.Certi\
    ficate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v41976/\
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    9 v35514/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove329 v44977/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove366 v41663/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove381 v45457/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove398 v41663/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove412 v45457/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v46395/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v46575/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478;v20698/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184 v24019/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove216 v30070/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v341\
    98/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    244 v30092/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove255 v34211/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove269 v41359/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove285 v41978/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove308 v35507/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove330 v44967/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v41639/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v45458/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v41674/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v45472/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v46397/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457 v4\
    6577/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve477;v20703/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove183 v24025/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove215 v30078/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove231 v34207/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove244 v30097/EN.Certificate.ReplayGluingRows.Block090.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v34217/EN.Certificate.ReplayGluingRows.Block090.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v41366/EN.Certificate.ReplayGluingRows.B\
    lock090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v41986/EN.Certificate.ReplayGlui\
    ngRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v35519/EN.Certificate.Re\
    playGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v44985/EN.Certif\
    icate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v41672/E\
    N.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 \
    v45466/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move398 v41681/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove412 v45477/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove429 v46404/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove457 v46580/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove477"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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

end EN.Certificate.ReplayGluingRows.Block090.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block090.Rows032From000

open EN.Certificate.ReplayGluingRows.Block090
    EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v20705 v24033 v30101 v34232 v30101 v34232 v41375 v41990 v3550\
    6 v44969 v41641 v45484 v41641 v45484 v46409 v46584;v20709 v24038 v30116 v34249 v30106 v34238 v\
    41382 v41998 v35511 v44975 v41691 v45502 v41648 v45489 v46416 v46590"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v20705/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove183 v24033/EN.Certificate.ReplayGluingRows.Block090.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v30101/EN.Certificate.ReplayGluingRows.Block09\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v34232/EN.Certificate.ReplayGluingRows\
    .Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v30101/EN.Certificate.ReplayGl\
    uingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v34232/EN.Certificate.\
    ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v41375/EN.Cert\
    ificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v41990\
    /EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    9 v35506/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove329 v44969/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove366 v41641/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove381 v45484/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove398 v41641/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove412 v45484/EN.Certificate.ReplayGluingRows.Block090.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v46409/EN.Certificate.ReplayGluingRows.Block\
    090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v46584/EN.Certificate.ReplayGluingRo\
    ws.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478;v20709/EN.Certificate.Replay\
    GluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185 v24038/EN.Certificat\
    e.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v30116/EN.Ce\
    rtificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v342\
    49/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    244 v30106/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove255 v34238/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove269 v41382/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove285 v41998/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove308 v35511/EN.Certificate.ReplayGluingRows.Block090.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove331 v44975/EN.Certificate.ReplayGluingRows.Block090.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v41691/EN.Certificate.ReplayGluingRows.Blo\
    ck090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v45502/EN.Certificate.ReplayGluing\
    Rows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v41648/EN.Certificate.Repl\
    ayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v45489/EN.Certific\
    ate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v46416/EN.\
    Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457 v4\
    6590/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve477"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v20719 v24052 v30141 v34282 v30141 v34282 v41400 v42027 v3553\
    2 v45010 v41726 v45542 v41726 v45542 v46443 v46595"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v20719/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove183 v24052/EN.Certificate.ReplayGluingRows.Block090.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v30141/EN.Certificate.ReplayGluingRows.Block0\
    90.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v34282/EN.Certificate.ReplayGluingRow\
    s.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v30141/EN.Certificate.ReplayG\
    luingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v34282/EN.Certificate\
    .ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v41400/EN.Cer\
    tificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v4202\
    7/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove3\
    09 v35532/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove329 v45010/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove366 v41726/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove381 v45542/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0003.maskMove398 v41726/EN.Certificate.ReplayGluingRows.Block090.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0003.maskMove412 v45542/EN.Certificate.ReplayGluingRows.Block090.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v46443/EN.Certificate.ReplayGluingRows.Bloc\
    k090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v46595/EN.Certificate.ReplayGluingR\
    ows.Block090.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481"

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
      EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block090.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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

end EN.Certificate.ReplayGluingRows.Block090.Rows032From000
end
