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
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069

public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Replay.Keys.P076

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block094.Rows016From000

open EN.Certificate.ReplayGluingRows.Block094
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v21092 v21109 v21170 v21199 v21170 v21199 v21389 v21406 v33317 v33355 v3\
    3542 v33620 v33542 v33620 v34405 v34443;v21093 v21110 v21171 v21200 v21175 v21207 v21390 v2140\
    7 v33309 v33347 v33541 v33619 v33533 v33611 v34397 v34435;v27762 v27940 v27793 v27982 v35673 v\
    35707 v35763 v35806 v27946 v29995 v28004 v30038 v35696 v37627 v35795 v37678;v27763 v27941 v277\
    94 v27983 v35679 v35705 v35769 v35804 v27953 v29996 v28013 v30039 v35720 v37631 v35819 v37682;\
    v27760 v27938 v27791 v27980 v35678 v35704 v35768 v35803 v27938 v29992 v27980 v30035 v35704 v37\
    626 v35803 v37677;v27765 v27943 v27796 v27985 v35679 v35702 v35769 v35801 v27954 v29998 v2801\
    4 v30041 v35720 v37629 v35819 v37680;v27761 v27939 v27792 v27981 v35678 v35701 v35768 v35800 v\
    27946 v29993 v27997 v30036 v35704 v37618 v35803 v37669;v33320 v33401 v33545 v33701 v36146 v361\
    85 v36397 v36435 v41124 v41206 v41155 v41297 v42117 v42180 v42361 v42426;v33322 v33403 v33547 \
    v33703 v36163 v36208 v36408 v36446 v41123 v41204 v41153 v41295 v42125 v42199 v42364 v42429;v33\
    317 v33398 v33542 v33698 v36161 v36206 v36406 v36444 v41122 v41207 v41154 v41298 v42124 v4220\
    1 v42366 v42431;v33309 v33397 v33541 v33697 v36157 v36205 v36405 v36443 v41123 v41202 v41152 v\
    41293 v42125 v42197 v42362 v42427;v33321 v33402 v33546 v33702 v36151 v36192 v36403 v36441 v411\
    22 v41205 v41154 v41296 v42110 v42171 v42360 v42425"

/-- Consecutive entries of Row022From000Witnesses, part 0. -/
noncomputable def Row022From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v21092/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.M\
    askMoves.Part0001.maskMove216 v21109/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove249 v21170/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v21199/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v21170/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v21199/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v21389/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v21406/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove487 v33317/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove531 \
    v33355/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move568 v33542/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove596 v33620/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove626 v33542/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove658 v33620/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove682 v34405/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove711 v34443/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove757;v21093/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove216 v21110/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v21171/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v21200/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v21175\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    9 v21207/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove387 v21390/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove424 v21407/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove488 v33309/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove532 v33347/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove569 v33541/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove596 v33619/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove626 v33533/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove658 v33611/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove682 v34397/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove714 v34435/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove760;v277\
    62/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    218 v27940/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove252 v27793/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove285 v27982/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove320 v35673/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove355 v35707/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove389 v35763/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v35806/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v27946/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove533 v29995/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v28004/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597 v30038/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove627 v3\
    5696/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve659 v37627/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove683 v35795/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove715 v37678/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove761;v27763/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove218 v27941/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v27794/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v27983/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v35679/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v35705/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v35769/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v35804/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 \
    v27953/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move533 v29996/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove570 v28013/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove597 v30039/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove627 v35720/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove659 v37631/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove683 v35819/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove715 v37682/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove761;v27760/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v27938/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v27791/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v27980\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    0 v35678/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove355 v35704/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove389 v35768/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove435 v35803/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove495 v27938/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove534 v29992/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v27980/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597 v30035/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove627 v35704/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove659 v37626/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove683 v35803/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove715 v376\
    77/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    761;v27765/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove218 v27943/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove252 v27796/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove285 v27985/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove320 v35679/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove353 v35702/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v35769/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v35801/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove495 v27954/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove533 v29998/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v28014/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597 v3\
    0041/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve627 v35720/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove660 v37629/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove683 v35819/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove716 v37680/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove761;v27761/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v27939/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v27792/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v27981/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v35678/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v35701/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v35768/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 \
    v35800/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move495 v27946/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove534 v29993/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove570 v27997/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove597 v30036/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove627 v35704/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove660 v37618/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove684 v35803/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove716 v37669/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove762;v33320/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v33401/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v33545\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    1 v33701/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove322 v36146/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove363 v36185/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove392 v36397/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove448 v36435/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove502 v41124/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove537 v41206/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 v41155/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove601 v41297/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove630 v42117/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove664 v42180/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove686 v423\
    61/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    725 v42426/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove767;v33322/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove227 v33403/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove255 v33547/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove291 v33703/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove322 v36163/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v36208/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v36408/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v36446/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v41123/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove537 v41204/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 v4\
    1153/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve600 v41295/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove630 v42125/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove663 v42199/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove686 v42364/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove725 v42429/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove767;v33317/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v33398/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v33542/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v33698/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v36161/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v36206/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 \
    v36406/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move447 v36444/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove501 v41122/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove537 v41207/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove574 v41154/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove600 v41298/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove630 v42124/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove663 v42201/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove686 v42366/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove725 v42431/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove767"

/-- Consecutive entries of Row022From000Witnesses, part 1. -/
noncomputable def Row022From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v33309/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v33397\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove25\
    5 v33541/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove291 v33697/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove322 v36157/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove363 v36205/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove392 v36405/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove447 v36443/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v41123/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove539 v41202/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 v41152/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove600 v41293/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove630 v42125/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove664 v421\
    97/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    686 v42362/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove725 v42427/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove767;v33321/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove227 v33402/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove255 v33546/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove291 v33702/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v36151/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove365 v36192/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v36403/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v36441/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove501 v41122/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove538 v4\
    1205/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve574 v41154/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove601 v41296/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove630 v42110/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove664 v42171/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove686 v42360/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove725 v42425/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove767"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
    ";;;;;;;;;;;;;;;;;;;;;;;v21097 v21117 v21175 v21207 v21175 v21207 v21390 v21407 v33308 v33\
      346 v33532 v33610 v33532 v33610 v34396 v34434;v27769 v27948 v27800 v27999 v35673 v35707 \
      v35763 v35806 v27949 v30011 v28005 v30054 v35694 v37619 v35793 v37670;v27770 v27949 v278\
      01 v28000 v35680 v35706 v35770 v35805 v27958 v30012 v28018 v30055 v35711 v37623 v35810 v\
      37674;v27761 v27946 v27792 v27997 v35678 v35704 v35768 v35803 v27939 v29993 v27981 v3003\
      6 v35701 v37618 v35800 v37669;v27772 v27951 v27803 v28002 v35680 v35703 v35770 v35802 v2\
      7959 v30014 v28019 v30057 v35711 v37621 v35810 v37672;v27768 v27947 v27799 v27998 v3567\
      8 v35701 v35768 v35800 v27947 v30010 v27998 v30053 v35701 v37617 v35800 v37668;v33326 v3\
      3409 v33553 v33709 v36146 v36185 v36397 v36435 v41132 v41216 v41163 v41307 v42114 v4217\
      9 v42352 v42417;v33328 v33411 v33555 v33711 v36163 v36208 v36408 v36446 v41130 v41214 v4\
      1161 v41305 v42112 v42192 v42355 v42420;v33318 v33406 v33550 v33706 v36162 v36207 v3640\
      7 v36445 v41133 v41217 v41164 v41308 v42111 v42194 v42357 v42422;v33310 v33405 v33549 v3\
      3705 v36157 v36205 v36405 v36443 v41128 v41212 v41159 v41303 v42113 v42190 v42353 v42418\
      \x3bv33327 v33410 v33554 v33710 v36152 v36193 v36404 v36442 v41131 v41215 v41162 v41306 \
      v42109 v42170 v42351 v42416"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v21097/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove216 v21117/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove249 v21175/EN.Certificate.ReplayGluingRows.Block094.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v21207/EN.Certificate.ReplayGluingRows.Block094\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v21175/EN.Certificate.ReplayGluingRows.\
    Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v21207/EN.Certificate.ReplayGlu\
    ingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v21390/EN.Certificate.R\
    eplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v21407/EN.Certi\
    ficate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v33308/\
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove53\
    1 v33346/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove568 v33532/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove596 v33610/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove626 v33532/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove658 v33610/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove682 v34396/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove711 v34434/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove757;v27769/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v27948/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v27800/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v27999/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v356\
    73/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    356 v35707/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove390 v35763/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove436 v35806/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove496 v27949/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove533 v30011/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove570 v28005/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597 v30054/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove627 v35694/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove659 v37619/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove683 v35793/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove715 v37670/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove761;v2\
    7770/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve218 v27949/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove252 v27801/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove285 v28000/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove320 v35680/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove352 v35706/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v35770/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v35805/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v27958/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v30012/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v28018/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597 v30055/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove627 \
    v35711/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move659 v37623/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove683 v35810/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove715 v37674/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove761;v27761/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove219 v27946/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v27792/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v27997/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v35678/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v35704/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v35768/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v35803\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove49\
    6 v27939/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove534 v29993/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove571 v27981/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove597 v30036/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove628 v35701/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove659 v37618/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove683 v35800/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove715 v37669/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove761;v27772/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v27951/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v27803/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v280\
    02/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    320 v35680/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove354 v35703/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove390 v35770/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove434 v35802/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove496 v27959/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove534 v30014/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v28019/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597 v30057/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove627 v35711/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove660 v37621/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove683 v35810/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove716 v3\
    7672/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve761;v27768/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove218 v27947/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove252 v27799/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove285 v27998/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove320 v35678/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v35701/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v35768/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v35800/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove496 v27947/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove534 v30010/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v27998/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove597 \
    v30053/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move627 v35701/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove660 v37617/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove683 v35800/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove716 v37668/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove761;v33326/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v33409/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v33553/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v33709/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v36146/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v36185/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v36397\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove45\
    0 v36435/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove504 v41132/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove540 v41216/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove574 v41163/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove601 v41307/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove630 v42114/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove663 v42179/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove686 v42352/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove725 v42417/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove767;v33328/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v33411/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v335\
    55/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    291 v33711/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove322 v36163/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove366 v36208/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove393 v36408/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove449 v36446/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove503 v41130/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove540 v41214/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 v41161/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove601 v41305/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove630 v42112/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove663 v42192/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove686 v4\
    2355/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve725 v42420/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove767;v33318/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove226 v33406/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove255 v33550/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove291 v33706/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v36162/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v36207/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v36407/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v36445/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v41133/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove537 v41217/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 \
    v41164/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move601 v41308/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove630 v42111/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove663 v42194/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove686 v42357/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove725 v42422/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove767;v33310/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v33405/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v33549/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v33705/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v36157/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v36205\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    3 v36405/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove449 v36443/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove503 v41128/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove540 v41212/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove574 v41159/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove601 v41303/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove630 v42113/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove663 v42190/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove686 v42353/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove725 v42418/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove767;v33327/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v334\
    10/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    255 v33554/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove291 v33710/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove322 v36152/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove365 v36193/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove392 v36404/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove449 v36442/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v41131/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove538 v41215/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 v41162/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove601 v41306/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove630 v42109/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove663 v4\
    2170/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve686 v42351/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove725 v42416/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove767"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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

end EN.Certificate.ReplayGluingRows.Block094.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block094.Rows024From000

open EN.Certificate.ReplayGluingRows.Block094
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v21099 v33324 v21178 v33551 v21178 v33551 v21395 v34411 v21123 v33362 \
    v21213 v33629 v21213 v33629 v21412 v34449;v21093 v33327 v21184 v33572 v21175 v33554 v21396 v34\
    413 v21124 v33365 v21223 v33650 v21214 v33632 v21413 v34451;v21094 v33318 v21172 v33543 v2117\
    7 v33550 v21391 v34406 v21111 v33356 v21201 v33621 v21212 v33628 v21408 v34444;v21097 v33325 v\
    21186 v33571 v21175 v33552 v21396 v34412 v21125 v33363 v21224 v33649 v21214 v33630 v21413 v344\
    50;v21098 v33310 v21176 v33534 v21177 v33549 v21391 v34398 v21118 v33348 v21208 v33612 v21212 \
    v33627 v21408 v34436;v33314 v41129 v36158 v42128 v33538 v41160 v36400 v42371 v33394 v41223 v36\
    202 v42205 v33694 v41314 v36438 v42436;v33312 v41134 v36145 v42118 v33536 v41165 v36396 v4236\
    8 v33392 v41225 v36184 v42181 v33692 v41316 v36434 v42433;v33309 v41131 v36157 v42129 v33533 v\
    41162 v36399 v42373 v33389 v41226 v36201 v42207 v33689 v41317 v36437 v42438;v33313 v41133 v361\
    50 v42111 v33537 v41164 v36397 v42361 v33393 v41224 v36191 v42172 v33693 v41315 v36435 v42426;\
    v33308 v41127 v36156 v42127 v33532 v41158 v36398 v42369 v33388 v41221 v36200 v42203 v33688 v41\
    312 v36436 v42434"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v21099/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove223 v33324/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove254 v21178/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v33551/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v21178/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v33551/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v21395/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v34411/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v21123\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove53\
    6 v33362/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove573 v21213/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove598 v33629/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove629 v21213/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove661 v33629/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove685 v21412/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove717 v34449/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove763;v21093/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v33327/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v21184/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v33572/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v211\
    75/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    359 v33554/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove391 v21396/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove439 v34413/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove497 v21124/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove536 v33365/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove573 v21223/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v33650/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove629 v21214/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove661 v33632/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove685 v21413/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove717 v34451/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove763;v2\
    1094/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve224 v33318/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove253 v21172/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove289 v33543/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove321 v21177/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove359 v33550/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v21391/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v34406/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove498 v21111/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove535 v33356/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove572 v21201/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v33621/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove629 \
    v21212/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move661 v33628/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove685 v21408/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove718 v34444/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove764;v21097/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove223 v33325/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v21186/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v33571/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v21175/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v33552/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v21396/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v34412\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove49\
    9 v21125/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove536 v33363/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove573 v21224/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove598 v33649/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove629 v21214/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove662 v33630/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove685 v21413/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove720 v34450/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove765;v21098/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v33310/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v21176/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v335\
    34/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    321 v21177/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove360 v33549/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove391 v21391/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove443 v34398/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove500 v21118/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove535 v33348/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove572 v21208/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v33612/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove629 v21212/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove662 v33627/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove685 v21408/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove721 v3\
    4436/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve766;v33314/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove229 v41129/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove258 v36158/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove294 v42128/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove324 v33538/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v41160/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v36400/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v42371/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v33394/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v41223/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v36202/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602 \
    v42205/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move631 v33694/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove665 v41314/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove687 v36438/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove727 v42436/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0006.maskMove769;v33312/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v41134/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v36145/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v42118/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v33536/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v41165/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v36396\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove45\
    1 v42368/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove505 v33392/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove541 v41225/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove575 v36184/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove602 v42181/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove631 v33692/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove665 v41316/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove687 v36434/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove727 v42433/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.maskMove769;v33309/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v41131/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v361\
    57/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    294 v42129/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove324 v33533/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove367 v41162/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove394 v36399/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove451 v42373/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove505 v33389/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v41226/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v36201/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602 v42207/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove631 v33689/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove665 v41317/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove687 v3\
    6437/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
    ve727 v42438/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    6.maskMove769;v33313/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove229 v41133/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove257 v36150/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove294 v42111/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v33537/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v41164/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v36397/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v42361/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v33393/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v41224/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove575 \
    v36191/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move602 v42172/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove631 v33693/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove665 v41315/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove687 v36435/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove727 v42426/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0006.maskMove770;v33308/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v41127/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v36156/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v42127/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v33532/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v41158\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    4 v36398/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove451 v42369/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove505 v33388/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove541 v41221/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove575 v36200/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove602 v42203/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove631 v33688/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove665 v41312/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove687 v36436/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove727 v42434/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.maskMove769"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;v21090 v33333 v21179 v33581 v21179 v33581 v21397 v34419 v21127 v3337\
    1 v21225 v33659 v21225 v33659 v21414 v34457;v21092 v33321 v21170 v33546 v21182 v33567 v21392 v\
    34408 v21112 v33359 v21202 v33624 v21219 v33645 v21409 v34446;v21091 v33331 v21181 v33579 v211\
    80 v33576 v21398 v34417 v21128 v33369 v21227 v33657 v21226 v33654 v21415 v34455;v21094 v33313 \
    v21177 v33537 v21183 v33561 v21393 v34401 v21119 v33351 v21209 v33615 v21220 v33639 v21410 v34\
    439;v33322 v41127 v36163 v42127 v33568 v41176 v36414 v42385 v33424 v41252 v36214 v42219 v3372\
    4 v41343 v36452 v42450;v33319 v41132 v36144 v42122 v33566 v41183 v36399 v42373 v33422 v41259 v\
    36187 v42186 v33722 v41350 v36437 v42438;v33315 v41125 v36159 v42126 v33563 v41180 v36412 v423\
    88 v33419 v41261 v36212 v42222 v33719 v41352 v36450 v42453;v33321 v41126 v36151 v42115 v33567 \
    v41182 v36406 v42366 v33423 v41256 v36195 v42177 v33723 v41347 v36444 v42431;v33306 v41129 v36\
    155 v42128 v33557 v41170 v36410 v42378 v33413 v41241 v36210 v42212 v33713 v41332 v36448 v42443"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v21090/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove221 v33333/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove254 v21179/EN.Certificate.ReplayGluingRows.Block094.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v33581/EN.Certificate.ReplayGluingRows.Block0\
    94.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v21179/EN.Certificate.ReplayGluingRow\
    s.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v33581/EN.Certificate.ReplayG\
    luingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v21397/EN.Certificate\
    .ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v34419/EN.Cer\
    tificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v2112\
    7/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove5\
    36 v33371/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.m\
    askMove573 v21225/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0004.maskMove598 v33659/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0004.maskMove629 v21225/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0005.maskMove661 v33659/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0005.maskMove685 v21414/EN.Certificate.ReplayGluingRows.Block094.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0005.maskMove717 v34457/EN.Certificate.ReplayGluingRows.Bloc\
    k094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove763;v21092/EN.Certificate.ReplayGluingR\
    ows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v33321/EN.Certificate.Repla\
    yGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v21170/EN.Certifica\
    te.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v33546/EN.C\
    ertificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v21\
    182/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e359 v33567/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove391 v21392/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove440 v34408/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove498 v21112/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0004.maskMove535 v33359/EN.Certificate.ReplayGluingRows.Block094.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0004.maskMove572 v21202/EN.Certificate.ReplayGluingRows.Block094.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v33624/EN.Certificate.ReplayGluingRows.Bl\
    ock094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove629 v21219/EN.Certificate.ReplayGluin\
    gRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove661 v33645/EN.Certificate.Rep\
    layGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove685 v21409/EN.Certifi\
    cate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove718 v34446/EN\
    .Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove764;v\
    21091/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove221 v33331/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove254 v21181/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove287 v33579/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove321 v21180/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove359 v33576/EN.Certificate.ReplayGluingRows.Block094.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v21398/EN.Certificate.ReplayGluingRows.Block094\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v34417/EN.Certificate.ReplayGluingRows.\
    Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove499 v21128/EN.Certificate.ReplayGlu\
    ingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v33369/EN.Certificate.R\
    eplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove573 v21227/EN.Certi\
    ficate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v33657/\
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove62\
    9 v21226/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove661 v33654/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove685 v21415/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove719 v34455/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove765;v21094/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove220 v33313/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v21177/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v33537/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v21183/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v33561/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v21393/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443 v344\
    01/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    500 v21119/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove535 v33351/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove572 v21209/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove598 v33615/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove629 v21220/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove662 v33639/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove685 v21410/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove721 v34439/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove766;v33322/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v41127/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v36163/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v4\
    2127/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve323 v33568/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove367 v41176/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove394 v36414/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove451 v42385/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove505 v33424/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v41252/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v36214/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602 v42219/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove631 v33724/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove665 v41343/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove687 v36452/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove727 \
    v42450/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.mask\
    Move769;v33319/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove228 v41132/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove256 v36144/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove292 v42122/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove324 v33566/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v41183/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v36399/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v42373/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v33422/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v41259/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v36187\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove60\
    2 v42186/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove631 v33722/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove665 v41350/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove687 v36437/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove728 v42438/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0006.maskMove770;v33315/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v41125/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v36159/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v42126/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v33563/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v41180/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v364\
    12/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    451 v42388/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove505 v33419/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove541 v41261/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove575 v36212/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove602 v42222/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove631 v33719/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove665 v41352/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove687 v36450/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove727 v42453/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.maskMove769;v33321/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v41126/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v3\
    6151/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve292 v42115/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove324 v33567/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove367 v41182/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove394 v36406/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove452 v42366/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v33423/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v41256/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v36195/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602 v42177/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove631 v33723/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove665 v41347/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove687 \
    v36444/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move728 v42431/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    006.maskMove770;v33306/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove228 v41129/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove256 v36155/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove292 v42128/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v33557/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v41170/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v36410/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v42378/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v33413/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v41241\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove57\
    5 v36210/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove602 v42212/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove631 v33713/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove665 v41332/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove687 v36448/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove727 v42443/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0006.maskMove769"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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

end EN.Certificate.ReplayGluingRows.Block094.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block094.Rows024From000

open EN.Certificate.ReplayGluingRows.Block094
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v21092 v33317 v21170 v33542 v21170 v33542 v21389 v34405 v21109 v3335\
    5 v21199 v33620 v21199 v33620 v21406 v34443;v21093 v33319 v21184 v33566 v21171 v33544 v21393 v\
    34407 v21113 v33357 v21221 v33644 v21203 v33622 v21410 v34445;v21093 v33309 v21175 v33533 v211\
    71 v33541 v21390 v34397 v21110 v33347 v21207 v33611 v21200 v33619 v21407 v34435;v33322 v41123 \
    v36163 v42125 v33547 v41153 v36408 v42364 v33403 v41204 v36208 v42199 v33703 v41295 v36446 v42\
    429;v33320 v41124 v36146 v42117 v33545 v41155 v36397 v42361 v33401 v41206 v36185 v42180 v3370\
    1 v41297 v36435 v42426;v33317 v41122 v36161 v42124 v33542 v41154 v36406 v42366 v33398 v41207 v\
    36206 v42201 v33698 v41298 v36444 v42431;v33321 v41122 v36151 v42110 v33546 v41154 v36403 v423\
    60 v33402 v41205 v36192 v42171 v33702 v41296 v36441 v42425;v33309 v41123 v36157 v42125 v33541 \
    v41152 v36405 v42362 v33397 v41202 v36205 v42197 v33697 v41293 v36443 v42427"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v21092/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove225 v33317/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove254 v21170/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v33542/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v21170/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v33542/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v21389/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v34405/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v211\
    09/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    536 v33355/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove573 v21199/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove598 v33620/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove629 v21199/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove661 v33620/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove685 v21406/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove717 v34443/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove763;v21093/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v33319/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v21184/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v33566/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v2\
    1171/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve359 v33544/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove391 v21393/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove441 v34407/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove499 v21113/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove536 v33357/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove573 v21221/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v33644/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove629 v21203/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove661 v33622/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove685 v21410/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove719 v34445/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove765;\
    v21093/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move225 v33309/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove253 v21175/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove289 v33533/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove321 v21171/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove361 v33541/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v21390/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v34397/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v21110/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v33347/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove572 v21207/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove598 v33611\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove62\
    9 v21200/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.ma\
    skMove661 v33619/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove685 v21407/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove719 v34435/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove766;v33322/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove229 v41123/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v36163/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v42125/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v33547/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v41153/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v36408/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v423\
    64/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    505 v33403/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove541 v41204/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove575 v36208/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove602 v42199/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove631 v33703/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0005.maskMove665 v41295/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove687 v36446/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove727 v42429/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.maskMove769;v33320/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v41124/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v36146/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v4\
    2117/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve324 v33545/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove367 v41155/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove395 v36397/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove452 v42361/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove505 v33401/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v41206/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v36185/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602 v42180/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove631 v33701/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove665 v41297/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove687 v36435/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove728 \
    v42426/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.mask\
    Move769;v33317/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove229 v41122/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove256 v36161/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove294 v42124/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove323 v33542/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v41154/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v36406/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v42366/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v33398/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v41207/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v36206\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove60\
    2 v42201/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove631 v33698/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0005.maskMove665 v41298/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0005.maskMove687 v36444/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0005.maskMove727 v42431/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0006.maskMove769;v33321/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v41122/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v36151/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v42110/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v33546/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v41154/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v364\
    03/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    451 v42360/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove505 v33402/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove541 v41205/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove575 v36192/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove602 v42171/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove631 v33702/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0005.maskMove665 v41296/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove687 v36441/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove727 v42425/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.maskMove769;v33309/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v41123/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v3\
    6157/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve292 v42125/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove324 v33541/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove367 v41152/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove394 v36405/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove451 v42362/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v33397/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v41202/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v36205/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602 v42197/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove631 v33697/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove665 v41293/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove687 \
    v36443/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
    Move727 v42427/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    006.maskMove769"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v21096 v33330 v21181 v33575 v21181 v33575 v21398 v34416 v21130 v333\
    68 v21227 v33653 v21227 v33653 v21415 v34454;v21098 v33311 v21177 v33535 v21184 v33560 v21393 \
    v34400 v21120 v33349 v21209 v33613 v21221 v33638 v21410 v34438;v33328 v41140 v36163 v42119 v33\
    573 v41177 v36414 v42384 v33429 v41253 v36214 v42218 v33729 v41344 v36452 v42449;v33325 v4114\
    2 v36144 v42121 v33571 v41185 v36399 v42372 v33427 v41260 v36187 v42185 v33727 v41351 v36437 v\
    42437;v33316 v41134 v36160 v42118 v33564 v41181 v36413 v42387 v33420 v41262 v36213 v42221 v337\
    20 v41353 v36451 v42452;v33327 v41132 v36152 v42114 v33572 v41183 v36407 v42365 v33428 v41257 \
    v36196 v42176 v33728 v41348 v36445 v42430;v33307 v41139 v36155 v42120 v33558 v41171 v36410 v42\
    377 v33414 v41242 v36210 v42211 v33714 v41333 v36448 v42442"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v21096/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0001.maskMove221 v33330/EN.Certificate.ReplayGluingRows.Block094.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v21181/EN.Certificate.ReplayGluing\
      Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v33575/EN.Certificat\
      e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v21181\
      /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
      Move360 v33575/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0003.maskMove391 v21398/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0003.maskMove445 v34416/EN.Certificate.ReplayGluingRows.Block094.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v21130/EN.Certificate.ReplayGluingRows\
      .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove536 v33368/EN.Certificate.Re\
      playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove573 v21227/EN.\
      Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
      599 v33653/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0004.maskMove629 v21227/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0005.maskMove662 v33653/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0005.maskMove685 v21415/EN.Certificate.ReplayGluingRows.Blo\
      ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove723 v34454/EN.Certificate.Replay\
      GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove763;v21098/EN.Cert\
      ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 \
      v33311/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      1.maskMove253 v21177/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0002.maskMove290 v33535/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0002.maskMove321 v21184/EN.Certificate.ReplayGluingRows.Block09\
      4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v33560/EN.Certificate.ReplayGlui\
      ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v21393/EN.Certific\
      ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v344\
      00/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
      skMove500 v21120/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0004.maskMove535 v33349/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0004.maskMove572 v21209/EN.Certificate.ReplayGluingRows.Block094.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove599 v33613/EN.Certificate.ReplayGluingRo\
      ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove629 v21221/EN.Certificate.\
      ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove662 v33638/E\
      N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMo\
      ve685 v21410/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0005.maskMove724 v34438/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0005.maskMove766;v33328/EN.Certificate.ReplayGluingRows.Block094.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v41140/EN.Certificate.ReplayGluingRows.B\
      lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v36163/EN.Certificate.Repl\
      ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v42119/EN.Ce\
      rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
      3 v33573/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      002.maskMove367 v41177/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
      askMoves.Part0003.maskMove394 v36414/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
      b657caa4c1b7.MaskMoves.Part0003.maskMove453 v42384/EN.Certificate.ReplayGluingRows.Block\
      094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v33429/EN.Certificate.ReplayGl\
      uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v41253/EN.Certif\
      icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v3\
      6214/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
      maskMove603 v42218/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0004.maskMove631 v33729/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0005.maskMove665 v41344/EN.Certificate.ReplayGluingRows.Block094.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove687 v36452/EN.Certificate.ReplayGluing\
      Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove729 v42449/EN.Certificat\
      e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.maskMove769;v33325\
      /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
      Move228 v41142/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0002.maskMove256 v36144/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0002.maskMove293 v42121/EN.Certificate.ReplayGluingRows.Block094.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v33571/EN.Certificate.ReplayGluingRows\
      .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v41185/EN.Certificate.Re\
      playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v36399/EN.\
      Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
      454 v42372/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0003.maskMove506 v33427/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0004.maskMove541 v41260/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v36187/EN.Certificate.ReplayGluingRows.Blo\
      ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove603 v42185/EN.Certificate.Replay\
      GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove631 v33727/EN.Cert\
      ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove665 \
      v41351/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      5.maskMove687 v36437/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0005.maskMove730 v42437/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0006.maskMove770;v33316/EN.Certificate.ReplayGluingRows.Block09\
      4.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v41134/EN.Certificate.ReplayGlui\
      ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v36160/EN.Certific\
      ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v421\
      18/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
      skMove323 v33564/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0002.maskMove367 v41181/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0003.maskMove394 v36413/EN.Certificate.ReplayGluingRows.Block094.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v42387/EN.Certificate.ReplayGluingRo\
      ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v33420/EN.Certificate.\
      ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v41262/E\
      N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
      ve575 v36213/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0004.maskMove602 v42221/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0004.maskMove631 v33720/EN.Certificate.ReplayGluingRows.Block094.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove665 v41353/EN.Certificate.ReplayGluingRows.B\
      lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove687 v36451/EN.Certificate.Repl\
      ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove727 v42452/EN.Ce\
      rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.maskMove76\
      9;v33327/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove228 v41132/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
      askMoves.Part0002.maskMove257 v36152/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
      b657caa4c1b7.MaskMoves.Part0002.maskMove292 v42114/EN.Certificate.ReplayGluingRows.Block\
      094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v33572/EN.Certificate.ReplayGl\
      uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v41183/EN.Certif\
      icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v3\
      6407/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
      maskMove452 v42365/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0003.maskMove506 v33428/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0004.maskMove541 v41257/EN.Certificate.ReplayGluingRows.Block094.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v36196/EN.Certificate.ReplayGluing\
      Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602 v42176/EN.Certificat\
      e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove631 v33728\
      /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.mask\
      Move665 v41348/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0005.maskMove687 v36445/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0005.maskMove728 v42430/EN.Certificate.ReplayGluingRows.Block094.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0006.maskMove770;v33307/EN.Certificate.ReplayGluingRows\
      .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v41139/EN.Certificate.Re\
      playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v36155/EN.\
      Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
      293 v42120/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0002.maskMove323 v33558/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0002.maskMove367 v41171/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v36410/EN.Certificate.ReplayGluingRows.Blo\
      ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v42377/EN.Certificate.Replay\
      GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v33414/EN.Cert\
      ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 \
      v41242/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      4.maskMove575 v36210/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0004.maskMove603 v42211/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0004.maskMove631 v33714/EN.Certificate.ReplayGluingRows.Block09\
      4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove665 v41333/EN.Certificate.ReplayGlui\
      ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove687 v36448/EN.Certific\
      ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove729 v424\
      42/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.ma\
      skMove769"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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

end EN.Certificate.ReplayGluingRows.Block094.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block094.Rows024From000

open EN.Certificate.ReplayGluingRows.Block094
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v21097 v33308 v21175 v33532 v21175 v33532 v21390 v34396 v21117 v33\
    346 v21207 v33610 v21207 v33610 v21407 v34434;v33328 v41130 v36163 v42112 v33555 v41161 v3640\
    8 v42355 v33411 v41214 v36208 v42192 v33711 v41305 v36446 v42420;v33326 v41132 v36146 v42114 v\
    33553 v41163 v36397 v42352 v33409 v41216 v36185 v42179 v33709 v41307 v36435 v42417;v33318 v411\
    33 v36162 v42111 v33550 v41164 v36407 v42357 v33406 v41217 v36207 v42194 v33706 v41308 v36445 \
    v42422;v33327 v41131 v36152 v42109 v33554 v41162 v36404 v42351 v33410 v41215 v36193 v42170 v33\
    710 v41306 v36442 v42416;v33310 v41128 v36157 v42113 v33549 v41159 v36405 v42353 v33405 v4121\
    2 v36205 v42190 v33705 v41303 v36443 v42418"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v21097/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove225 v33308/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove254 v21175/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v33532/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v21175/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v33532/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v21390/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v34396/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove497 v2\
    1117/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve536 v33346/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove573 v21207/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove599 v33610/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove629 v21207/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0005.maskMove662 v33610/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove685 v21407/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove722 v34434/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove763;v33328/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v41130/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v36163/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v42112/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 \
    v33555/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move367 v41161/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove395 v36408/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove453 v42355/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove505 v33411/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove541 v41214/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v36208/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove603 v42192/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove631 v33711/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove665 v41305/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove687 v36446/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove729 v42420\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.maskMove76\
    9;v33326/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove229 v41132/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove259 v36146/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove293 v42114/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove323 v33553/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove367 v41163/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v36397/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v42352/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v33409/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v41216/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v36185/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove603 v421\
    79/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    631 v33709/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.\
    maskMove665 v41307/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove687 v36435/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove730 v42417/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0006.maskMove769;v33318/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove228 v41133/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v36162/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v42111/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v33550/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v41164/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v36407/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v4\
    2357/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve505 v33406/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove541 v41217/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove575 v36207/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove603 v42194/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove631 v33706/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0005.maskMove665 v41308/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove687 v36445/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove729 v42422/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.maskMove769;v33327/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v41131/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v36152/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 \
    v42109/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move324 v33554/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove367 v41162/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove395 v36404/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove453 v42351/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove505 v33410/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v41215/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v36193/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602 v42170/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove631 v33710/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove665 v41306/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove687 v36442\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove72\
    9 v42416/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.ma\
    skMove769;v33310/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove228 v41128/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove259 v36157/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove293 v42113/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove323 v33549/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v41159/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v36405/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v42353/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v33405/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove541 v41212/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove575 v362\
    05/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    603 v42190/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove631 v33705/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0005.maskMove665 v41303/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0005.maskMove687 v36443/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0005.maskMove729 v42418/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0006.maskMove769"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v41136 v41915 v42096 v42231 v42096 v42231 v43070 v43097 v41920 v4\
    6381 v42269 v46485 v42269 v46485 v43127 v46874;v41137 v41916 v42097 v42232 v42131 v42267 v4307\
    5 v43102 v41916 v46386 v42232 v46490 v42267 v46503 v43102 v46878;v41123 v41909 v42094 v42229 v\
    42125 v42260 v43074 v43101 v41910 v46385 v42261 v46489 v42262 v46502 v43125 v46877;v41127 v419\
    09 v42093 v42228 v42127 v42260 v43073 v43100 v41921 v46383 v42249 v46487 v42273 v46501 v43118 \
    v46876;v41130 v41918 v42100 v42235 v42112 v42248 v43072 v43099 v41913 v46382 v42263 v46486 v42\
    257 v46493 v43123 v46875"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v41136/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove231 v41915/EN.Certificate.ReplayGluingRows.Block094.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove260 v42096/EN.Certificate.ReplayGluingRows.Block094.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v42231/EN.Certificate.ReplayGluingRows.Bl\
    ock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v42096/EN.Certificate.ReplayGluin\
    gRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v42231/EN.Certificate.Rep\
    layGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v43070/EN.Certifi\
    cate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v43097/EN\
    .Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v\
    41920/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskM\
    ove543 v46381/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    04.maskMove577 v42269/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0004.maskMove604 v46485/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0004.maskMove632 v42269/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0005.maskMove666 v46485/EN.Certificate.ReplayGluingRows.Block094.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0005.maskMove688 v43127/EN.Certificate.ReplayGluingRows.Block094\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove731 v46874/EN.Certificate.ReplayGluingRows.\
    Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.maskMove771;v41137/EN.Certificate.ReplayGlu\
    ingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v41916/EN.Certificate.R\
    eplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v42097/EN.Certi\
    ficate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v42232/\
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    5 v42131/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove369 v42267/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove396 v43075/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove456 v43102/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove508 v41916/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove542 v46386/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove576 v42232/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604 v46490/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove633 v42267/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove666 v46503/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove688 v43102/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove732 v468\
    78/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.maskMove\
    772;v41123/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove230 v41909/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove260 v42094/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove296 v42229/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove325 v42125/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove368 v42260/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v43074/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v43101/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v41910/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove542 v46385/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove576 v42261/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604 v4\
    6489/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve632 v42262/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove666 v46502/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove688 v43125/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove731 v46877/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0006.maskMove771;v41127/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v41909/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v42093/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v42228/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v42127/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v42260/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v43073/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 \
    v43100/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move508 v41921/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove544 v46383/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove576 v42249/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove604 v46487/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove632 v42273/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove666 v46501/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove688 v43118/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove732 v46876/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.maskMove772;v41130/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v41918/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v42100\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    6 v42235/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove325 v42112/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove368 v42248/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove396 v43072/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove455 v43099/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove507 v41913/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove545 v46382/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove576 v42263/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605 v46486/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove632 v42257/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove666 v46493/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove688 v431\
    23/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove\
    733 v46875/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.\
    maskMove771"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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

end EN.Certificate.ReplayGluingRows.Block094.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block094.Rows024From000

open EN.Certificate.ReplayGluingRows.Block094
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v41136 v41920 v42096 v42269 v42096 v42269 v43070 v43127 v41915 v\
    46381 v42231 v46485 v42231 v46485 v43097 v46874;v41123 v41910 v42125 v42262 v42094 v42261 v430\
    74 v43125 v41909 v46385 v42260 v46502 v42229 v46489 v43101 v46877;v41130 v41913 v42112 v42257 \
    v42100 v42263 v43072 v43123 v41918 v46382 v42248 v46493 v42235 v46486 v43099 v46875;v41127 v41\
    921 v42127 v42273 v42093 v42249 v43073 v43118 v41909 v46383 v42260 v46501 v42228 v46487 v4310\
    0 v46876"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v41136/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove232 v41920/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v42096/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v42269/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v42096/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v42269/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v43070/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v43127/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 \
    v41915/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move543 v46381/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove579 v42231/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove604 v46485/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove633 v42231/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0005.maskMove666 v46485/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove689 v43097/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove731 v46874/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.maskMove774;v41123/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v41910/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v42125/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v42262\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    5 v42094/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove369 v42261/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove396 v43074/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove458 v43125/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove507 v41909/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove543 v46385/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove579 v42260/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604 v46502/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove633 v42229/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove666 v46489/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove689 v43101/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove731 v468\
    77/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.maskMove\
    774;v41130/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove230 v41913/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove262 v42112/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove297 v42257/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove325 v42100/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove369 v42263/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v43072/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v43123/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v41918/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove543 v46382/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove579 v42248/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604 v4\
    6493/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve633 v42235/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    5.maskMove666 v46486/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0005.maskMove689 v43099/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0005.maskMove731 v46875/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0006.maskMove774;v41127/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v41921/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v42127/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v42273/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v42093/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v42249/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v43073/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove460 \
    v43118/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move509 v41909/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove545 v46383/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove579 v42260/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove605 v46501/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove633 v42228/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0005.maskMove666 v46487/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove689 v43100/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove733 v46876/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.maskMove776"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v41121 v41907 v42123 v42258 v42123 v42258 v43086 v43124 v41907 \
    v46393 v42258 v46507 v42258 v46507 v43124 v46883;v41122 v41908 v42110 v42254 v42124 v42259 v43\
    085 v43121 v41912 v46392 v42246 v46497 v42264 v46506 v43117 v46882;v41122 v41912 v42124 v4226\
    4 v42110 v42246 v43085 v43117 v41908 v46392 v42259 v46506 v42254 v46497 v43121 v46882"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v41121/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove231 v41907/EN.Certificate.ReplayGluingRows.Block094.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v42123/EN.Certificate.ReplayGluingRows.Block094\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v42258/EN.Certificate.ReplayGluingRows.\
    Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v42123/EN.Certificate.ReplayGlu\
    ingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v42258/EN.Certificate.R\
    eplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v43086/EN.Certi\
    ficate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v43124/\
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove50\
    7 v41907/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove543 v46393/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove577 v42258/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove604 v46507/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove633 v42258/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove666 v46507/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove688 v43124/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove731 v46883/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.maskMove771;v41122/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v41908/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v42110/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v422\
    54/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    325 v42124/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove368 v42259/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove397 v43085/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove459 v43121/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove508 v41912/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove542 v46392/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove578 v42246/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604 v46497/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove633 v42264/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove666 v46506/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove689 v43117/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove732 v4\
    6882/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.maskMo\
    ve775;v41122/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove232 v41912/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove261 v42124/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove297 v42264/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove325 v42110/EN.Certificate.ReplayGluingRows.Block094.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v42246/EN.Certificate.ReplayGluingRows.Block094.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v43085/EN.Certificate.ReplayGluingRows.B\
    lock094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457 v43117/EN.Certificate.ReplayGlui\
    ngRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove509 v41908/EN.Certificate.Re\
    playGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove545 v46392/EN.Certif\
    icate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove577 v42259/E\
    N.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605 \
    v46506/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move632 v42254/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    005.maskMove666 v46497/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0005.maskMove688 v43121/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0005.maskMove733 v46882/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0006.maskMove773"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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

end EN.Certificate.ReplayGluingRows.Block094.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block094.Rows032From000

open EN.Certificate.ReplayGluingRows.Block094
    EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v41126 v41908 v42115 v42254 v42115 v42254 v43083 v43120 v4192\
    3 v46389 v42252 v46494 v42252 v46494 v43115 v46880;v41131 v41910 v42129 v42262 v42109 v42245 v\
    43084 v43116 v41910 v46390 v42262 v46505 v42245 v46495 v43116 v46881"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v41126/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove231 v41908/EN.Certificate.ReplayGluingRows.Block094.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v42115/EN.Certificate.ReplayGluingRows.Block09\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v42254/EN.Certificate.ReplayGluingRows\
    .Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v42115/EN.Certificate.ReplayGl\
    uingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v42254/EN.Certificate.\
    ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v43083/EN.Cert\
    ificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove458 v43120\
    /EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove50\
    7 v41923/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove545 v46389/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove579 v42252/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove604 v46494/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove633 v42252/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0005.maskMove666 v46494/EN.Certificate.ReplayGluingRows.Block094.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0005.maskMove689 v43115/EN.Certificate.ReplayGluingRows.Block\
    094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove731 v46880/EN.Certificate.ReplayGluingRo\
    ws.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.maskMove774;v41131/EN.Certificate.Replay\
    GluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v41910/EN.Certificat\
    e.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v42129/EN.Ce\
    rtificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v422\
    62/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    326 v42109/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove369 v42245/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove396 v43084/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove457 v43116/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove509 v41910/EN.Certificate.ReplayGluingRows.Block094.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove545 v46390/EN.Certificate.ReplayGluingRows.Block094.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove577 v42262/EN.Certificate.ReplayGluingRows.Blo\
    ck094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605 v46505/EN.Certificate.ReplayGluing\
    Rows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove633 v42245/EN.Certificate.Repl\
    ayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove666 v46495/EN.Certific\
    ate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove688 v43116/EN.\
    Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove733 v4\
    6881/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.maskMo\
    ve773"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v41126/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove232 v41923/EN.Certificate.ReplayGluingRows.Block094.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v42115/EN.Certificate.ReplayGluingRows.Block0\
    94.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v42252/EN.Certificate.ReplayGluingRow\
    s.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v42115/EN.Certificate.ReplayG\
    luingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v42252/EN.Certificate\
    .ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v43083/EN.Cer\
    tificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v4311\
    5/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove5\
    07 v41908/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0004.m\
    askMove546 v46389/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0004.maskMove577 v42254/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0004.maskMove605 v46494/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0004.maskMove632 v42254/EN.Certificate.ReplayGluingRows.Block094.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0005.maskMove667 v46494/EN.Certificate.ReplayGluingRows.Block094.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0005.maskMove688 v43120/EN.Certificate.ReplayGluingRows.Bloc\
    k094.SharedRowsb657caa4c1b7.MaskMoves.Part0005.maskMove731 v46880/EN.Certificate.ReplayGluingR\
    ows.Block094.SharedRowsb657caa4c1b7.MaskMoves.Part0006.maskMove771"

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
      EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block094.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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

end EN.Certificate.ReplayGluingRows.Block094.Rows032From000
end
