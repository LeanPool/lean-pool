/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block309.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000



public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000



public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021


public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows016From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v04370 v06777;v04347 v06727;v04358 v06752;v04347 v06694;v01439;v05040 v\
      07453;v01364;v05010 v07427;v01400;v05059 v07464;v05058 v07458;v06352 v09165;v06373 v0915\
      2;v06247 v09123;v06324 v09140;v06394 v09176;v05662 v08474;v05536 v08387;v05641 v08433;v0\
      5613 v08413;v05676 v08460;v06784 v09355;v06784 v09315;v06701 v09269;v06758 v09295;v0670\
      1 v09214;v06803 v09342;v01438;v07082 v09787;v01362;v07062 v09783;v01399;v07029 v09772;v0\
      7089 v09776;v07606 v10385;v07576 v10364;v07615 v10344;v07586 v10331;v07622 v10397;v0728\
      4 v10041;v07267 v09936;v07238 v09971;v07238 v09845;v07290 v10020;v07852 v10716;v07833 v1\
      0646;v07813 v10569;v07773 v10611;v07741 v10464;v07859 v10695;v09787 v10963;v09755 v10950\
      \x3bv09779 v10968;v09775 v10950;v09797 v10968;v10385 v11253;v10371 v11112;v10305 v11227;\
      v10338 v11240;v10396 v11167;v10409 v11193;v10041 v11074;v09901 v11044;v09978 v11062;v098\
      52 v10993;v10006 v11044;v10027 v11062;v10716 v11478;v10653 v11337;v10527 v11452;v10618 v\
      11465;v10471 v11298;v10681 v11392;v10702 v11418;v01437;v01361;v01398"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v04370/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0000.maskMove60 v06777/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6\
    e.MaskMoves.Part0002.maskMove337;v04347/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2a\
    be0806c6e.MaskMoves.Part0000.maskMove56 v06727/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0002.maskMove337;v04358/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove58 v06752/EN.Certificate.ReplayGluingRows.\
    Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove337;v04347/EN.Certificate.ReplayGlu\
    ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove60 v06694/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove338;v01439/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove7;v05040/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove71 v07\
    453/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMov\
    e345;v01364/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000\
    .maskMove6;v05010/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
    rt0000.maskMove71 v07427/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0002.maskMove345;v01400/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0000.maskMove7;v05059/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0000.maskMove70 v07464/EN.Certificate.ReplayGluingRows.Block324.SharedR\
    owsc2abe0806c6e.MaskMoves.Part0002.maskMove346;v05058/EN.Certificate.ReplayGluingRows.Block324\
    .SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove71 v07458/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove347;v06352/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove76 v09165/EN.Certificate.Rep\
    layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove350;v06373/EN.Certifi\
    cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove76 v09152/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove351;v0\
    6247/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMo\
    ve76 v09123/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002\
    .maskMove350;v06324/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
    Part0000.maskMove76 v09140/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0002.maskMove351;v06394/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0000.maskMove76 v09176/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc\
    2abe0806c6e.MaskMoves.Part0002.maskMove352;v05662/EN.Certificate.ReplayGluingRows.Block324.Sha\
    redRowsc2abe0806c6e.MaskMoves.Part0000.maskMove84 v08474/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove358;v05536/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove84 v08387/EN.Certificate.ReplayG\
    luingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove358;v05641/EN.Certificate\
    .ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove84 v08433/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove359;v05613\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove8\
    4 v08413/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.ma\
    skMove359;v05676/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0000.maskMove84 v08460/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMo\
    ves.Part0002.maskMove358;v06784/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6\
    e.MaskMoves.Part0000.maskMove89 v09355/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0002.maskMove361;v06784/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0000.maskMove90 v09315/EN.Certificate.ReplayGluingRows.Block324\
    .SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove362;v06701/EN.Certificate.ReplayGluingRows.\
    Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove89 v09269/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove361;v06758/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove89 v09295/EN.Certifi\
    cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove362;v06701/EN\
    .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove90 v0\
    9214/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMo\
    ve362;v06803/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    0.maskMove89 v09342/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
    Part0002.maskMove361;v01438/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Ma\
    skMoves.Part0000.maskMove6;v07082/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
    c6e.MaskMoves.Part0000.maskMove117 v09787/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc\
    2abe0806c6e.MaskMoves.Part0003.maskMove406;v01362/EN.Certificate.ReplayGluingRows.Block324.Sha\
    redRowsc2abe0806c6e.MaskMoves.Part0000.maskMove6;v07062/EN.Certificate.ReplayGluingRows.Block3\
    24.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove117 v09783/EN.Certificate.ReplayGluingRow\
    s.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove406;v01399/EN.Certificate.ReplayG\
    luingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove7;v07029/EN.Certificate.R\
    eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove118 v09772/EN.Certi\
    ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove406;v07089/\
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove11\
    8 v09776/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.ma\
    skMove406;v07606/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0000.maskMove121 v10385/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0003.maskMove412;v07576/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0000.maskMove122 v10364/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0003.maskMove412;v07615/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0000.maskMove123 v10344/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove413;v07586/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove124 v10331/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove412;v07622/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove122 v10397/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove412;v072\
    84/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
    130 v10041/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
    maskMove420;v07267/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0001.maskMove130 v09936/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0003.maskMove420;v07238/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0001.maskMove132 v09971/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0003.maskMove420;v07238/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0001.maskMove133 v09845/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove420;v07290/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove132 v10020/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove420;v07852/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove135 v10716/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove425;v0\
    7833/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
    ve136 v10646/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    3.maskMove425;v07813/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0001.maskMove135 v10569/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0003.maskMove425;v07773/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0001.maskMove136 v10611/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0003.maskMove425;v07741/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove136 v10464/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove425;v07859/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove136 v10695/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove425;v09787/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove188 v10963/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove471;\
    v09755/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mask\
    Move189 v10950/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    003.maskMove471;v09779/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0001.maskMove186 v10968/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0003.maskMove472;v09775/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0001.maskMove189 v10950/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0003.maskMove473;v09797/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove189 v10968/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove474;v10385/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove191 v11253/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove477;v10371/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove191 v11112\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove47\
    8;v10305/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
    skMove191 v11227/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0003.maskMove477;v10338/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0001.maskMove191 v11240/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0003.maskMove478;v10396/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0001.maskMove192 v11167/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0003.maskMove477;v10409/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove192 v11193/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove478;v10041/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove197 v11074/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove486;v09901/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove197 v110\
    44/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove\
    486;v09978/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.\
    maskMove197 v11062/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0003.maskMove487;v09852/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0001.maskMove197 v10993/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0003.maskMove487;v10006/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0001.maskMove197 v11044/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove488;v10027/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove197 v11062/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove489;v10716/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove199 v11478/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove492;v10653/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove199 v1\
    1337/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMo\
    ve493;v10527/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    1.maskMove199 v11452/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0003.maskMove492;v10618/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0001.maskMove199 v11465/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0003.maskMove493;v10471/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0001.maskMove199 v11298/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove493;v10681/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove199 v11392/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove492;v10702/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove199 v11418/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove493;v01437/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove6;v0\
    1361/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMo\
    ve6;v01398/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.\
    maskMove7"

/-- The block column at an offset from column 000 in row 018. -/
noncomputable def Row018From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 018 from column 000. -/
abbrev Row018From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 18) (Row018From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row018From000Witnesses[j.val]?.getD []) (Row018From000[j.val]?.getD ([], [])).1 = true

theorem Row018From000Slice0Cell0 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (0 : Fin ((77 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template97
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell1 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (0 : Fin ((77 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template97
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell2 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (0 : Fin ((77 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template97
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell3 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (0 : Fin ((77 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template97
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell4 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (0 : Fin ((77 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template98
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell5 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (0 : Fin ((77 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template99
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell6 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (0 : Fin ((77 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template98
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell7 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (0 : Fin ((77 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template99
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell8 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (0 : Fin ((77 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template98
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell9 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (0 : Fin ((77 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template99
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell10 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (0 : Fin ((77 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template99
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell11 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (0 : Fin ((77 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template100
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell12 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (0 : Fin ((77 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template100
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell13 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (0 : Fin ((77 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template100
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell14 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (0 : Fin ((77 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template100
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell15 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (0 : Fin ((77 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template100
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0 : ∀ j : Fin (indexSliceWidth 77 (0 : Fin ((77 + 15) / 16))),
    Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice (0 : Fin ((77 + 15) / 16)) j)) := by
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

theorem Row018From000Slice1Cell0 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (1 : Fin ((77 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template101
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice1Cell1 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (1 : Fin ((77 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template101
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice1Cell2 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (1 : Fin ((77 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template101
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice1Cell3 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (1 : Fin ((77 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template101
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice1Cell4 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (1 : Fin ((77 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template101
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice1Cell5 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (1 : Fin ((77 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice1Cell6 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (1 : Fin ((77 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice1Cell7 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (1 : Fin ((77 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice1Cell8 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (1 : Fin ((77 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice1Cell9 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (1 : Fin ((77 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice1Cell10 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (1 : Fin ((77 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice1Cell11 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (1 : Fin ((77 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template103
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice1Cell12 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (1 : Fin ((77 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template104
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice1Cell13 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (1 : Fin ((77 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template103
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice1Cell14 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (1 : Fin ((77 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template104
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice1Cell15 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (1 : Fin ((77 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template103
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice1 : ∀ j : Fin (indexSliceWidth 77 (1 : Fin ((77 + 15) / 16))),
    Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice (1 : Fin ((77 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row018From000Slice1Cell0
  · exact Row018From000Slice1Cell1
  · exact Row018From000Slice1Cell2
  · exact Row018From000Slice1Cell3
  · exact Row018From000Slice1Cell4
  · exact Row018From000Slice1Cell5
  · exact Row018From000Slice1Cell6
  · exact Row018From000Slice1Cell7
  · exact Row018From000Slice1Cell8
  · exact Row018From000Slice1Cell9
  · exact Row018From000Slice1Cell10
  · exact Row018From000Slice1Cell11
  · exact Row018From000Slice1Cell12
  · exact Row018From000Slice1Cell13
  · exact Row018From000Slice1Cell14
  · exact Row018From000Slice1Cell15

theorem Row018From000Slice2Cell0 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (2 : Fin ((77 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template104
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice2Cell1 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (2 : Fin ((77 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template104
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice2Cell2 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (2 : Fin ((77 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template105
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice2Cell3 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (2 : Fin ((77 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template105
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice2Cell4 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (2 : Fin ((77 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template105
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice2Cell5 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (2 : Fin ((77 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template105
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice2Cell6 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (2 : Fin ((77 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template105
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice2Cell7 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (2 : Fin ((77 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template106
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice2Cell8 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (2 : Fin ((77 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template106
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice2Cell9 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (2 : Fin ((77 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template106
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice2Cell10 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (2 : Fin ((77 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template106
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice2Cell11 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (2 : Fin ((77 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template106
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice2Cell12 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (2 : Fin ((77 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice2Cell13 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (2 : Fin ((77 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice2Cell14 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (2 : Fin ((77 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice2Cell15 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (2 : Fin ((77 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice2 : ∀ j : Fin (indexSliceWidth 77 (2 : Fin ((77 + 15) / 16))),
    Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice (2 : Fin ((77 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row018From000Slice2Cell0
  · exact Row018From000Slice2Cell1
  · exact Row018From000Slice2Cell2
  · exact Row018From000Slice2Cell3
  · exact Row018From000Slice2Cell4
  · exact Row018From000Slice2Cell5
  · exact Row018From000Slice2Cell6
  · exact Row018From000Slice2Cell7
  · exact Row018From000Slice2Cell8
  · exact Row018From000Slice2Cell9
  · exact Row018From000Slice2Cell10
  · exact Row018From000Slice2Cell11
  · exact Row018From000Slice2Cell12
  · exact Row018From000Slice2Cell13
  · exact Row018From000Slice2Cell14
  · exact Row018From000Slice2Cell15

theorem Row018From000Slice3Cell0 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (3 : Fin ((77 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice3Cell1 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (3 : Fin ((77 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice3Cell2 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (3 : Fin ((77 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template108
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice3Cell3 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (3 : Fin ((77 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template108
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice3Cell4 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (3 : Fin ((77 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template108
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice3Cell5 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (3 : Fin ((77 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template108
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice3Cell6 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (3 : Fin ((77 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template108
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice3Cell7 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (3 : Fin ((77 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice3Cell8 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (3 : Fin ((77 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice3Cell9 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (3 : Fin ((77 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice3Cell10 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (3 : Fin ((77 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice3Cell11 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (3 : Fin ((77 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice3Cell12 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (3 : Fin ((77 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice3Cell13 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (3 : Fin ((77 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice3Cell14 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (3 : Fin ((77 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice3Cell15 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (3 : Fin ((77 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice3 : ∀ j : Fin (indexSliceWidth 77 (3 : Fin ((77 + 15) / 16))),
    Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice (3 : Fin ((77 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row018From000Slice3Cell0
  · exact Row018From000Slice3Cell1
  · exact Row018From000Slice3Cell2
  · exact Row018From000Slice3Cell3
  · exact Row018From000Slice3Cell4
  · exact Row018From000Slice3Cell5
  · exact Row018From000Slice3Cell6
  · exact Row018From000Slice3Cell7
  · exact Row018From000Slice3Cell8
  · exact Row018From000Slice3Cell9
  · exact Row018From000Slice3Cell10
  · exact Row018From000Slice3Cell11
  · exact Row018From000Slice3Cell12
  · exact Row018From000Slice3Cell13
  · exact Row018From000Slice3Cell14
  · exact Row018From000Slice3Cell15

theorem Row018From000Slice4Cell0 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (4 : Fin ((77 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice4Cell1 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (4 : Fin ((77 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice4Cell2 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (4 : Fin ((77 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice4Cell3 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (4 : Fin ((77 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice4Cell4 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (4 : Fin ((77 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice4Cell5 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (4 : Fin ((77 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice4Cell6 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (4 : Fin ((77 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice4Cell7 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (4 : Fin ((77 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice4Cell8 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (4 : Fin ((77 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice4Cell9 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (4 : Fin ((77 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice4Cell10 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (4 : Fin ((77 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template112
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice4Cell11 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (4 : Fin ((77 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template112
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice4Cell12 : Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice
    (4 : Fin ((77 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template112
      (Row018From000Witnesses[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice4 : ∀ j : Fin (indexSliceWidth 77 (4 : Fin ((77 + 15) / 16))),
    Row018From000Claim (indexAfter (n := 95) 18 (indexFromSlice (4 : Fin ((77 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row018From000Slice4Cell0
  · exact Row018From000Slice4Cell1
  · exact Row018From000Slice4Cell2
  · exact Row018From000Slice4Cell3
  · exact Row018From000Slice4Cell4
  · exact Row018From000Slice4Cell5
  · exact Row018From000Slice4Cell6
  · exact Row018From000Slice4Cell7
  · exact Row018From000Slice4Cell8
  · exact Row018From000Slice4Cell9
  · exact Row018From000Slice4Cell10
  · exact Row018From000Slice4Cell11
  · exact Row018From000Slice4Cell12

theorem Row018From000Tail : ∀ j : Fin 77, Row018From000Claim (indexAfter (n := 95) 18 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row018From000Slice0
  · exact Row018From000Slice1
  · exact Row018From000Slice2
  · exact Row018From000Slice3
  · exact Row018From000Slice4

theorem Row018From000Check : ∀ j : Fin 95, 18 ≤ j.val + 0 → Row018From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 18) Row018From000Tail j hupper


theorem Row018From000OK (j : Fin 95) (hupper : 18 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 18).val] = some F ∧
      decodeFlag root block.flags[(Row018From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row018From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row018From000Check j hupper)



/-- The pattern keys and flag relabelings for row 019 starting at column 000. -/
noncomputable def Row019From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;v04322 v06714;v04334 v06720;v04328 v06673;v01343;v04997 v07415;v01285;\
      v04992 v07408;v01322;v05005 v07433;v05004 v07414;v06233 v09116;v06240 v09109;v06212 v090\
      92;v06226 v09103;v06254 v09115;v05522 v08373;v05494 v08339;v05515 v08359;v05508 v08352;v\
      05529 v08366;v06687 v09262;v06694 v09241;v06660 v09221;v06680 v09234;v06666 v09188;v0670\
      8 v09248;v01341;v07055 v09789;v01283;v07042 v09762;v01320;v07022 v09768;v07069 v09778;v0\
      7611 v10351;v07587 v10323;v07599 v10311;v07575 v10317;v07621 v10337;v07261 v09943;v0725\
      0 v09908;v07231 v09915;v07231 v09817;v07273 v09929;v07806 v10576;v07799 v10548;v07786 v1\
      0534;v07760 v10541;v07728 v10429;v07820 v10562;v09749 v10940;v09745 v10930;v09752 v10943\
      \x3bv09748 v10934;v09756 v10953;v10298 v11220;v10291 v11099;v10279 v11200;v10286 v11213;\
      v10297 v11139;v10304 v11180;v09894 v11037;v09859 v10999;v09873 v11012;v09810 v10980;v098\
      80 v11019;v09887 v11030;v10520 v11445;v10499 v11324;v10478 v11425;v10492 v11438;v10422 v\
      11285;v10506 v11364;v10513 v11405;v01340;v01282;v01319"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v04322/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
    Moves.Part0000.maskMove56 v06714/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0002.maskMove337;v04334/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0000.maskMove56 v06720/EN.Certificate.ReplayGluingRows.Block324.Share\
    dRowsc2abe0806c6e.MaskMoves.Part0002.maskMove337;v04328/EN.Certificate.ReplayGluingRows.Block3\
    24.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove57 v06673/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove338;v01343/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove6;v04997/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove71 v07415/EN.Certifi\
    cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove345;v01285/EN\
    .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove6;v04\
    992/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMov\
    e71 v07408/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.\
    maskMove347;v01322/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0000.maskMove6;v05005/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0000.maskMove70 v07433/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6\
    e.MaskMoves.Part0002.maskMove347;v05004/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2a\
    be0806c6e.MaskMoves.Part0000.maskMove71 v07414/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0002.maskMove347;v06233/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove76 v09116/EN.Certificate.ReplayGluingRows.\
    Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove350;v06240/EN.Certificate.ReplayGlu\
    ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove76 v09109/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove352;v06212/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove76 v09092/EN\
    .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove352;v\
    06226/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskM\
    ove76 v09103/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    2.maskMove352;v06254/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0000.maskMove76 v09115/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Ma\
    skMoves.Part0002.maskMove352;v05522/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
    06c6e.MaskMoves.Part0000.maskMove84 v08373/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0002.maskMove358;v05494/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove84 v08339/EN.Certificate.ReplayGluingRows.Bloc\
    k324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove358;v05515/EN.Certificate.ReplayGluingR\
    ows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove84 v08359/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove358;v05508/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove84 v08352/EN.Cer\
    tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove358;v0552\
    9/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove8\
    4 v08366/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.ma\
    skMove358;v06687/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0000.maskMove89 v09262/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMo\
    ves.Part0002.maskMove361;v06694/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6\
    e.MaskMoves.Part0000.maskMove89 v09241/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0002.maskMove361;v06660/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0000.maskMove89 v09221/EN.Certificate.ReplayGluingRows.Block324\
    .SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove361;v06680/EN.Certificate.ReplayGluingRows.\
    Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove89 v09234/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove361;v06666/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove89 v09188/EN.Certifi\
    cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove361;v06708/EN\
    .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove89 v0\
    9248/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMo\
    ve361;v01341/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    0.maskMove6;v07055/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0000.maskMove117 v09789/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0003.maskMove405;v01283/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0000.maskMove6;v07042/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0000.maskMove117 v09762/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0003.maskMove405;v01320/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove6;v07022/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove117 v09768/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove405;v07069/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove117 v09778/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove405;v07611\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove12\
    3 v10351/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.ma\
    skMove413;v07587/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0000.maskMove121 v10323/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0003.maskMove413;v07599/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0000.maskMove123 v10311/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0003.maskMove413;v07575/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0000.maskMove123 v10317/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove413;v07621/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove123 v10337/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove413;v07261/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove130 v09943/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove420;v072\
    50/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
    130 v09908/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
    maskMove420;v07231/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0001.maskMove130 v09915/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0003.maskMove420;v07231/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0001.maskMove131 v09817/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0003.maskMove420;v07273/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0001.maskMove130 v09929/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove420;v07806/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove135 v10576/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove425;v07799/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove135 v10548/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove425;v0\
    7786/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
    ve135 v10534/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    3.maskMove425;v07760/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0001.maskMove135 v10541/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0003.maskMove425;v07728/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0001.maskMove135 v10429/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0003.maskMove425;v07820/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove135 v10562/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove425;v09749/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove188 v10940/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove471;v09745/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove189 v10930/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove471;\
    v09752/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mask\
    Move186 v10943/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    003.maskMove468;v09748/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0001.maskMove189 v10934/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0003.maskMove471;v09756/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0001.maskMove188 v10953/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0003.maskMove468;v10298/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove191 v11220/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove477;v10291/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove192 v11099/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove477;v10279/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove192 v11200\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove47\
    7;v10286/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
    skMove191 v11213/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0003.maskMove477;v10297/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0001.maskMove192 v11139/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0003.maskMove477;v10304/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0001.maskMove192 v11180/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0003.maskMove477;v09894/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove197 v11037/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove486;v09859/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove197 v10999/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove486;v09873/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove197 v110\
    12/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove\
    486;v09810/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.\
    maskMove197 v10980/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0003.maskMove486;v09880/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0001.maskMove197 v11019/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0003.maskMove486;v09887/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0001.maskMove197 v11030/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove486;v10520/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove199 v11445/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove492;v10499/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove199 v11324/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove492;v10478/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove199 v1\
    1425/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMo\
    ve492;v10492/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    1.maskMove199 v11438/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0003.maskMove492;v10422/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0001.maskMove199 v11285/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0003.maskMove492;v10506/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0001.maskMove199 v11364/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove492;v10513/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove199 v11405/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove492;v01340/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove6;v01282/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove6;v01319/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove6"

/-- The block column at an offset from column 000 in row 019. -/
noncomputable def Row019From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 019 from column 000. -/
abbrev Row019From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 19) (Row019From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row019From000Witnesses[j.val]?.getD []) (Row019From000[j.val]?.getD ([], [])).1 = true

theorem Row019From000Slice0Cell0 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (0 : Fin ((76 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template97
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell1 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (0 : Fin ((76 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template97
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell2 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (0 : Fin ((76 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template97
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell3 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (0 : Fin ((76 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template98
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell4 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (0 : Fin ((76 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template99
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell5 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (0 : Fin ((76 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template98
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell6 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (0 : Fin ((76 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template99
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell7 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (0 : Fin ((76 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template98
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell8 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (0 : Fin ((76 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template99
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell9 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (0 : Fin ((76 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template99
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell10 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (0 : Fin ((76 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template100
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell11 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (0 : Fin ((76 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template100
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell12 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (0 : Fin ((76 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template100
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell13 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (0 : Fin ((76 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template100
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell14 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (0 : Fin ((76 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template100
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell15 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (0 : Fin ((76 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template101
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0 : ∀ j : Fin (indexSliceWidth 76 (0 : Fin ((76 + 15) / 16))),
    Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice (0 : Fin ((76 + 15) / 16)) j)) := by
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
  · exact Row019From000Slice0Cell15

theorem Row019From000Slice1Cell0 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (1 : Fin ((76 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template101
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice1Cell1 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (1 : Fin ((76 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template101
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice1Cell2 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (1 : Fin ((76 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template101
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice1Cell3 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (1 : Fin ((76 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template101
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice1Cell4 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (1 : Fin ((76 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice1Cell5 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (1 : Fin ((76 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice1Cell6 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (1 : Fin ((76 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice1Cell7 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (1 : Fin ((76 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice1Cell8 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (1 : Fin ((76 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice1Cell9 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (1 : Fin ((76 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice1Cell10 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (1 : Fin ((76 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template103
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice1Cell11 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (1 : Fin ((76 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template104
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice1Cell12 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (1 : Fin ((76 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template103
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice1Cell13 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (1 : Fin ((76 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template104
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice1Cell14 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (1 : Fin ((76 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template103
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice1Cell15 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (1 : Fin ((76 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template104
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice1 : ∀ j : Fin (indexSliceWidth 76 (1 : Fin ((76 + 15) / 16))),
    Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice (1 : Fin ((76 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row019From000Slice1Cell0
  · exact Row019From000Slice1Cell1
  · exact Row019From000Slice1Cell2
  · exact Row019From000Slice1Cell3
  · exact Row019From000Slice1Cell4
  · exact Row019From000Slice1Cell5
  · exact Row019From000Slice1Cell6
  · exact Row019From000Slice1Cell7
  · exact Row019From000Slice1Cell8
  · exact Row019From000Slice1Cell9
  · exact Row019From000Slice1Cell10
  · exact Row019From000Slice1Cell11
  · exact Row019From000Slice1Cell12
  · exact Row019From000Slice1Cell13
  · exact Row019From000Slice1Cell14
  · exact Row019From000Slice1Cell15

theorem Row019From000Slice2Cell0 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (2 : Fin ((76 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template104
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice2Cell1 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (2 : Fin ((76 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template105
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice2Cell2 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (2 : Fin ((76 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template105
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice2Cell3 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (2 : Fin ((76 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template105
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice2Cell4 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (2 : Fin ((76 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template105
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice2Cell5 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (2 : Fin ((76 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template105
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice2Cell6 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (2 : Fin ((76 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template106
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice2Cell7 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (2 : Fin ((76 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template106
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice2Cell8 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (2 : Fin ((76 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template106
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice2Cell9 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (2 : Fin ((76 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template106
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice2Cell10 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (2 : Fin ((76 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template106
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice2Cell11 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (2 : Fin ((76 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice2Cell12 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (2 : Fin ((76 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice2Cell13 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (2 : Fin ((76 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice2Cell14 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (2 : Fin ((76 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice2Cell15 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (2 : Fin ((76 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice2 : ∀ j : Fin (indexSliceWidth 76 (2 : Fin ((76 + 15) / 16))),
    Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice (2 : Fin ((76 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row019From000Slice2Cell0
  · exact Row019From000Slice2Cell1
  · exact Row019From000Slice2Cell2
  · exact Row019From000Slice2Cell3
  · exact Row019From000Slice2Cell4
  · exact Row019From000Slice2Cell5
  · exact Row019From000Slice2Cell6
  · exact Row019From000Slice2Cell7
  · exact Row019From000Slice2Cell8
  · exact Row019From000Slice2Cell9
  · exact Row019From000Slice2Cell10
  · exact Row019From000Slice2Cell11
  · exact Row019From000Slice2Cell12
  · exact Row019From000Slice2Cell13
  · exact Row019From000Slice2Cell14
  · exact Row019From000Slice2Cell15

theorem Row019From000Slice3Cell0 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (3 : Fin ((76 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice3Cell1 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (3 : Fin ((76 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template108
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice3Cell2 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (3 : Fin ((76 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template108
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice3Cell3 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (3 : Fin ((76 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template108
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice3Cell4 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (3 : Fin ((76 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template108
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice3Cell5 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (3 : Fin ((76 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template108
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice3Cell6 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (3 : Fin ((76 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice3Cell7 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (3 : Fin ((76 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice3Cell8 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (3 : Fin ((76 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice3Cell9 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (3 : Fin ((76 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice3Cell10 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (3 : Fin ((76 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice3Cell11 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (3 : Fin ((76 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice3Cell12 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (3 : Fin ((76 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice3Cell13 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (3 : Fin ((76 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice3Cell14 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (3 : Fin ((76 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice3Cell15 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (3 : Fin ((76 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice3 : ∀ j : Fin (indexSliceWidth 76 (3 : Fin ((76 + 15) / 16))),
    Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice (3 : Fin ((76 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row019From000Slice3Cell0
  · exact Row019From000Slice3Cell1
  · exact Row019From000Slice3Cell2
  · exact Row019From000Slice3Cell3
  · exact Row019From000Slice3Cell4
  · exact Row019From000Slice3Cell5
  · exact Row019From000Slice3Cell6
  · exact Row019From000Slice3Cell7
  · exact Row019From000Slice3Cell8
  · exact Row019From000Slice3Cell9
  · exact Row019From000Slice3Cell10
  · exact Row019From000Slice3Cell11
  · exact Row019From000Slice3Cell12
  · exact Row019From000Slice3Cell13
  · exact Row019From000Slice3Cell14
  · exact Row019From000Slice3Cell15

theorem Row019From000Slice4Cell0 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (4 : Fin ((76 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice4Cell1 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (4 : Fin ((76 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice4Cell2 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (4 : Fin ((76 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice4Cell3 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (4 : Fin ((76 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice4Cell4 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (4 : Fin ((76 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice4Cell5 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (4 : Fin ((76 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice4Cell6 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (4 : Fin ((76 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice4Cell7 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (4 : Fin ((76 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice4Cell8 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (4 : Fin ((76 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice4Cell9 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (4 : Fin ((76 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template112
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice4Cell10 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (4 : Fin ((76 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template112
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice4Cell11 : Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice
    (4 : Fin ((76 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template112
      (Row019From000Witnesses[(indexAfter (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice4 : ∀ j : Fin (indexSliceWidth 76 (4 : Fin ((76 + 15) / 16))),
    Row019From000Claim (indexAfter (n := 95) 19 (indexFromSlice (4 : Fin ((76 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row019From000Slice4Cell0
  · exact Row019From000Slice4Cell1
  · exact Row019From000Slice4Cell2
  · exact Row019From000Slice4Cell3
  · exact Row019From000Slice4Cell4
  · exact Row019From000Slice4Cell5
  · exact Row019From000Slice4Cell6
  · exact Row019From000Slice4Cell7
  · exact Row019From000Slice4Cell8
  · exact Row019From000Slice4Cell9
  · exact Row019From000Slice4Cell10
  · exact Row019From000Slice4Cell11

theorem Row019From000Tail : ∀ j : Fin 76, Row019From000Claim (indexAfter (n := 95) 19 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row019From000Slice0
  · exact Row019From000Slice1
  · exact Row019From000Slice2
  · exact Row019From000Slice3
  · exact Row019From000Slice4

theorem Row019From000Check : ∀ j : Fin 95, 19 ≤ j.val + 0 → Row019From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 19) Row019From000Tail j hupper


theorem Row019From000OK (j : Fin 95) (hupper : 19 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 19).val] = some F ∧
      decodeFlag root block.flags[(Row019From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row019From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row019From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows016From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v04352 v06745;v04334 v06680;v01401;v05033 v07464;v01322;v05005 v07433\
      \x3bv01381;v05048 v07470;v05053 v07463;v06310 v09140;v06317 v09133;v06226 v09103;v06303 \
      v09128;v06331 v09139;v05627 v08433;v05515 v08359;v05620 v08420;v05592 v08400;v05634 v084\
      26;v06752 v09295;v06752 v09281;v06680 v09234;v06745 v09275;v06680 v09194;v06764 v09288;v\
      01399;v07029 v09779;v01320;v07022 v09768;v01380;v07015 v09763;v07035 v09790;v07586 v1033\
      8;v07580 v10324;v07575 v10317;v07568 v10312;v07592 v10352;v07238 v09978;v07231 v09915;v0\
      7219 v09950;v07224 v09824;v07244 v09964;v07773 v10618;v07766 v10590;v07760 v10541;v0775\
      3 v10583;v07721 v10436;v07779 v10604;v09772 v10968;v09752 v10943;v09763 v10959;v09782 v1\
      0953;v09790 v10965;v10331 v11240;v10324 v11105;v10286 v11213;v10312 v11233;v10345 v11153\
      \x3bv10352 v11186;v09971 v11062;v09873 v11012;v09950 v11050;v09824 v10986;v09957 v11030;\
      v09964 v11056;v10611 v11465;v10590 v11330;v10492 v11438;v10583 v11458;v10436 v11291;v105\
      97 v11378;v10604 v11411;v01398;v01319;v01379"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v04352/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0000.maskMove56 v06745/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
    c6e.MaskMoves.Part0002.maskMove337;v04334/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc\
    2abe0806c6e.MaskMoves.Part0000.maskMove59 v06680/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0002.maskMove338;v01401/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove6;v05033/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove71 v07464/EN.Certificate.ReplayGlu\
    ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove345;v01322/EN.Certificate.R\
    eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove6;v05005/EN.Certifi\
    cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove70 v07433/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove347;v0\
    1381/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMo\
    ve7;v05048/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.\
    maskMove70 v07470/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
    rt0002.maskMove347;v05053/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
    Moves.Part0000.maskMove71 v07463/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0002.maskMove347;v06310/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0000.maskMove76 v09140/EN.Certificate.ReplayGluingRows.Block324.Share\
    dRowsc2abe0806c6e.MaskMoves.Part0002.maskMove350;v06317/EN.Certificate.ReplayGluingRows.Block3\
    24.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove76 v09133/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove352;v06226/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove76 v09103/EN.Certificate.R\
    eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove352;v06303/EN.Certi\
    ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove76 v09128/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove352;\
    v06331/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mask\
    Move76 v09139/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part00\
    02.maskMove352;v05627/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
    s.Part0000.maskMove84 v08433/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0002.maskMove358;v05515/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0000.maskMove84 v08359/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
    sc2abe0806c6e.MaskMoves.Part0002.maskMove358;v05620/EN.Certificate.ReplayGluingRows.Block324.S\
    haredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove84 v08420/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove358;v05592/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove84 v08400/EN.Certificate.Repla\
    yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove358;v05634/EN.Certifica\
    te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove84 v08426/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove358;v067\
    52/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove\
    89 v09295/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.m\
    askMove361;v06752/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
    rt0000.maskMove90 v09281/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0002.maskMove361;v06680/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0000.maskMove89 v09234/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2a\
    be0806c6e.MaskMoves.Part0002.maskMove361;v06745/EN.Certificate.ReplayGluingRows.Block324.Share\
    dRowsc2abe0806c6e.MaskMoves.Part0000.maskMove89 v09275/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove361;v06680/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove90 v09194/EN.Certificate.ReplayGlu\
    ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove361;v06764/EN.Certificate.R\
    eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove89 v09288/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove361;v01399/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove6;v0\
    7029/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMo\
    ve117 v09779/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    3.maskMove404;v01320/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0000.maskMove6;v07022/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0000.maskMove117 v09768/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0003.maskMove405;v01380/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0000.maskMove6;v07015/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0000.maskMove117 v09763/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove404;v07035/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove117 v09790/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove404;v07586/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove123 v10338/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove412;v075\
    80/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove\
    123 v10324/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
    maskMove412;v07575/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0000.maskMove123 v10317/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0003.maskMove413;v07568/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0000.maskMove123 v10312/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0003.maskMove412;v07592/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove123 v10352/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove412;v07238/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove130 v09978/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove420;v07231/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove130 v09915/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove420;v0\
    7219/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
    ve130 v09950/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    3.maskMove420;v07224/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0001.maskMove130 v09824/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0003.maskMove420;v07244/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0001.maskMove130 v09964/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0003.maskMove420;v07773/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove135 v10618/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove425;v07766/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove135 v10590/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove425;v07760/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove135 v10541/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove425;\
    v07753/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mask\
    Move135 v10583/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    003.maskMove425;v07721/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0001.maskMove135 v10436/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0003.maskMove425;v07779/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0001.maskMove135 v10604/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0003.maskMove425;v09772/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove188 v10968/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove471;v09752/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove186 v10943/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove468;v09763/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove186 v10959\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove46\
    8;v09782/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
    skMove189 v10953/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0003.maskMove470;v09790/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0001.maskMove186 v10965/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0003.maskMove468;v10331/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0001.maskMove191 v11240/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0003.maskMove477;v10324/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove191 v11105/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove477;v10286/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove191 v11213/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove477;v10312/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove191 v112\
    33/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove\
    477;v10345/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.\
    maskMove191 v11153/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0003.maskMove477;v10352/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0001.maskMove191 v11186/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0003.maskMove477;v09971/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0001.maskMove197 v11062/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove486;v09873/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove197 v11012/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove486;v09950/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove197 v11050/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove486;v09824/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove197 v1\
    0986/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMo\
    ve486;v09957/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    1.maskMove197 v11030/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0003.maskMove488;v09964/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0001.maskMove197 v11056/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0003.maskMove486;v10611/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0001.maskMove199 v11465/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove492;v10590/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove199 v11330/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove492;v10492/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove199 v11438/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove492;v10583/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove199 \
    v11458/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.mask\
    Move492;v10436/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    001.maskMove199 v11291/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0003.maskMove492;v10597/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0001.maskMove199 v11378/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0003.maskMove492;v10604/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0001.maskMove199 v11411/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove492;v01398/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove6;v01319/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove6;v01379/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove6"

/-- The block column at an offset from column 000 in row 020. -/
noncomputable def Row020From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 020 from column 000. -/
abbrev Row020From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 20) (Row020From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row020From000Witnesses[j.val]?.getD []) (Row020From000[j.val]?.getD ([], [])).1 = true

theorem Row020From000Slice0Cell0 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (0 : Fin ((75 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template97
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell1 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (0 : Fin ((75 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template97
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell2 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (0 : Fin ((75 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template98
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell3 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (0 : Fin ((75 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template99
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell4 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (0 : Fin ((75 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template98
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell5 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (0 : Fin ((75 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template99
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell6 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (0 : Fin ((75 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template98
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell7 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (0 : Fin ((75 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template99
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell8 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (0 : Fin ((75 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template99
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell9 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (0 : Fin ((75 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template100
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell10 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (0 : Fin ((75 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template100
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell11 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (0 : Fin ((75 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template100
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell12 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (0 : Fin ((75 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template100
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell13 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (0 : Fin ((75 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template100
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell14 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (0 : Fin ((75 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template101
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell15 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (0 : Fin ((75 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template101
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0 : ∀ j : Fin (indexSliceWidth 75 (0 : Fin ((75 + 15) / 16))),
    Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice (0 : Fin ((75 + 15) / 16)) j)) := by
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
  · exact Row020From000Slice0Cell14
  · exact Row020From000Slice0Cell15

theorem Row020From000Slice1Cell0 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (1 : Fin ((75 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template101
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice1Cell1 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (1 : Fin ((75 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template101
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice1Cell2 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (1 : Fin ((75 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template101
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice1Cell3 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (1 : Fin ((75 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice1Cell4 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (1 : Fin ((75 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice1Cell5 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (1 : Fin ((75 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice1Cell6 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (1 : Fin ((75 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice1Cell7 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (1 : Fin ((75 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice1Cell8 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (1 : Fin ((75 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice1Cell9 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (1 : Fin ((75 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template103
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice1Cell10 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (1 : Fin ((75 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template104
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice1Cell11 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (1 : Fin ((75 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template103
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice1Cell12 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (1 : Fin ((75 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template104
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice1Cell13 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (1 : Fin ((75 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template103
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice1Cell14 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (1 : Fin ((75 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template104
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice1Cell15 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (1 : Fin ((75 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template104
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice1 : ∀ j : Fin (indexSliceWidth 75 (1 : Fin ((75 + 15) / 16))),
    Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice (1 : Fin ((75 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row020From000Slice1Cell0
  · exact Row020From000Slice1Cell1
  · exact Row020From000Slice1Cell2
  · exact Row020From000Slice1Cell3
  · exact Row020From000Slice1Cell4
  · exact Row020From000Slice1Cell5
  · exact Row020From000Slice1Cell6
  · exact Row020From000Slice1Cell7
  · exact Row020From000Slice1Cell8
  · exact Row020From000Slice1Cell9
  · exact Row020From000Slice1Cell10
  · exact Row020From000Slice1Cell11
  · exact Row020From000Slice1Cell12
  · exact Row020From000Slice1Cell13
  · exact Row020From000Slice1Cell14
  · exact Row020From000Slice1Cell15

theorem Row020From000Slice2Cell0 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (2 : Fin ((75 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template105
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice2Cell1 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (2 : Fin ((75 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template105
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice2Cell2 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (2 : Fin ((75 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template105
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice2Cell3 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (2 : Fin ((75 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template105
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice2Cell4 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (2 : Fin ((75 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template105
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice2Cell5 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (2 : Fin ((75 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template106
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice2Cell6 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (2 : Fin ((75 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template106
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice2Cell7 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (2 : Fin ((75 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template106
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice2Cell8 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (2 : Fin ((75 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template106
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice2Cell9 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (2 : Fin ((75 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template106
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice2Cell10 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (2 : Fin ((75 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice2Cell11 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (2 : Fin ((75 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice2Cell12 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (2 : Fin ((75 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice2Cell13 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (2 : Fin ((75 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice2Cell14 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (2 : Fin ((75 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice2Cell15 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (2 : Fin ((75 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice2 : ∀ j : Fin (indexSliceWidth 75 (2 : Fin ((75 + 15) / 16))),
    Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice (2 : Fin ((75 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row020From000Slice2Cell0
  · exact Row020From000Slice2Cell1
  · exact Row020From000Slice2Cell2
  · exact Row020From000Slice2Cell3
  · exact Row020From000Slice2Cell4
  · exact Row020From000Slice2Cell5
  · exact Row020From000Slice2Cell6
  · exact Row020From000Slice2Cell7
  · exact Row020From000Slice2Cell8
  · exact Row020From000Slice2Cell9
  · exact Row020From000Slice2Cell10
  · exact Row020From000Slice2Cell11
  · exact Row020From000Slice2Cell12
  · exact Row020From000Slice2Cell13
  · exact Row020From000Slice2Cell14
  · exact Row020From000Slice2Cell15

theorem Row020From000Slice3Cell0 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (3 : Fin ((75 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template108
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice3Cell1 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (3 : Fin ((75 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template108
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice3Cell2 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (3 : Fin ((75 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template108
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice3Cell3 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (3 : Fin ((75 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template108
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice3Cell4 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (3 : Fin ((75 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template108
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice3Cell5 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (3 : Fin ((75 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice3Cell6 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (3 : Fin ((75 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice3Cell7 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (3 : Fin ((75 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice3Cell8 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (3 : Fin ((75 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice3Cell9 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (3 : Fin ((75 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice3Cell10 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (3 : Fin ((75 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice3Cell11 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (3 : Fin ((75 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice3Cell12 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (3 : Fin ((75 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice3Cell13 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (3 : Fin ((75 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice3Cell14 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (3 : Fin ((75 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice3Cell15 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (3 : Fin ((75 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice3 : ∀ j : Fin (indexSliceWidth 75 (3 : Fin ((75 + 15) / 16))),
    Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice (3 : Fin ((75 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row020From000Slice3Cell0
  · exact Row020From000Slice3Cell1
  · exact Row020From000Slice3Cell2
  · exact Row020From000Slice3Cell3
  · exact Row020From000Slice3Cell4
  · exact Row020From000Slice3Cell5
  · exact Row020From000Slice3Cell6
  · exact Row020From000Slice3Cell7
  · exact Row020From000Slice3Cell8
  · exact Row020From000Slice3Cell9
  · exact Row020From000Slice3Cell10
  · exact Row020From000Slice3Cell11
  · exact Row020From000Slice3Cell12
  · exact Row020From000Slice3Cell13
  · exact Row020From000Slice3Cell14
  · exact Row020From000Slice3Cell15

theorem Row020From000Slice4Cell0 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (4 : Fin ((75 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice4Cell1 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (4 : Fin ((75 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice4Cell2 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (4 : Fin ((75 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice4Cell3 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (4 : Fin ((75 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice4Cell4 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (4 : Fin ((75 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice4Cell5 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (4 : Fin ((75 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice4Cell6 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (4 : Fin ((75 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice4Cell7 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (4 : Fin ((75 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice4Cell8 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (4 : Fin ((75 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template112
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice4Cell9 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (4 : Fin ((75 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template112
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice4Cell10 : Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice
    (4 : Fin ((75 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template112
      (Row020From000Witnesses[(indexAfter (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice4 : ∀ j : Fin (indexSliceWidth 75 (4 : Fin ((75 + 15) / 16))),
    Row020From000Claim (indexAfter (n := 95) 20 (indexFromSlice (4 : Fin ((75 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row020From000Slice4Cell0
  · exact Row020From000Slice4Cell1
  · exact Row020From000Slice4Cell2
  · exact Row020From000Slice4Cell3
  · exact Row020From000Slice4Cell4
  · exact Row020From000Slice4Cell5
  · exact Row020From000Slice4Cell6
  · exact Row020From000Slice4Cell7
  · exact Row020From000Slice4Cell8
  · exact Row020From000Slice4Cell9
  · exact Row020From000Slice4Cell10

theorem Row020From000Tail : ∀ j : Fin 75, Row020From000Claim (indexAfter (n := 95) 20 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row020From000Slice0
  · exact Row020From000Slice1
  · exact Row020From000Slice2
  · exact Row020From000Slice3
  · exact Row020From000Slice4

theorem Row020From000Check : ∀ j : Fin 95, 20 ≤ j.val + 0 → Row020From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 20) Row020From000Tail j hupper


theorem Row020From000OK (j : Fin 95) (hupper : 20 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 20).val] = some F ∧
      decodeFlag root block.flags[(Row020From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row020From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row020From000Check j hupper)



/-- The pattern keys and flag relabelings for row 021 starting at column 000. -/
noncomputable def Row021From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;v04328 v06666;v01363;v05028 v07427;v01302;v04998 v07421;v01321;v05023 v07\
    433;v05034 v07426;v06275 v09123;v06282 v09109;v06219 v09097;v06268 v09103;v06296 v09122;v0556\
    4 v08387;v05501 v08346;v05557 v08359;v05550 v08352;v05571 v08380;v06727 v09269;v06727 v09241;v\
    06673 v09227;v06720 v09234;v06673 v09188;v06739 v09255;v01362;v07062 v09755;v01301;v07048 v097\
    51;v01320;v07022 v09752;v07069 v09756;v07615 v10305;v07587 v10291;v07605 v10285;v07575 v10286;\
    v07621 v10304;v07267 v09901;v07255 v09866;v07231 v09873;v07231 v09810;v07273 v09887;v07813 v10\
    527;v07799 v10499;v07792 v10485;v07760 v10492;v07728 v10422;v07820 v10513;v09783 v10950;v0975\
    1 v10936;v09768 v10943;v09771 v10947;v09778 v10953;v10344 v11227;v10323 v11099;v10285 v11206;v\
    10317 v11213;v10330 v11146;v10337 v11180;v09936 v11044;v09866 v11005;v09915 v11012;v09817 v109\
    80;v09922 v11024;v09929 v11030;v10569 v11452;v10548 v11324;v10485 v11431;v10541 v11438;v10429 \
    v11285;v10555 v11371;v10562 v11405;v01361;v01300;v01319"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v04328/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0000.maskMove60 v06666/EN.Certificate.ReplayGluingRows.Block324.SharedR\
      owsc2abe0806c6e.MaskMoves.Part0002.maskMove337;v01363/EN.Certificate.ReplayGluingRows.Bl\
      ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove7;v05028/EN.Certificate.ReplayG\
      luingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove71 v07427/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove346;v0\
      1302/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.\
      maskMove7;v04998/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0000.maskMove70 v07421/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
      06c6e.MaskMoves.Part0002.maskMove347;v01321/EN.Certificate.ReplayGluingRows.Block324.Sha\
      redRowsc2abe0806c6e.MaskMoves.Part0000.maskMove7;v05023/EN.Certificate.ReplayGluingRows.\
      Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove70 v07433/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove348;v05034/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove7\
      0 v07426/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      002.maskMove348;v06275/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0000.maskMove76 v09123/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc\
      2abe0806c6e.MaskMoves.Part0002.maskMove351;v06282/EN.Certificate.ReplayGluingRows.Block3\
      24.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove76 v09109/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove353;v06219/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove76 v0909\
      7/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mas\
      kMove352;v06268/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
      s.Part0000.maskMove76 v09103/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0002.maskMove353;v06296/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0000.maskMove76 v09122/EN.Certificate.ReplayGluingRows.\
      Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove353;v05564/EN.Certificate.Rep\
      layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove84 v08387/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove35\
      9;v05501/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      000.maskMove84 v08346/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Ma\
      skMoves.Part0002.maskMove358;v05557/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc\
      2abe0806c6e.MaskMoves.Part0000.maskMove84 v08359/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove359;v05550/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove84 v08352/EN.Certifica\
      te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove359;v0557\
      1/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mas\
      kMove84 v08380/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0002.maskMove359;v06727/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0000.maskMove89 v09269/EN.Certificate.ReplayGluingRows.Block324.Share\
      dRowsc2abe0806c6e.MaskMoves.Part0002.maskMove362;v06727/EN.Certificate.ReplayGluingRows.\
      Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove90 v09241/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove362;v06673/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove8\
      9 v09227/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      002.maskMove361;v06720/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0000.maskMove89 v09234/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc\
      2abe0806c6e.MaskMoves.Part0002.maskMove362;v06673/EN.Certificate.ReplayGluingRows.Block3\
      24.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove90 v09188/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove362;v06739/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove89 v0925\
      5/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mas\
      kMove362;v01362/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
      s.Part0000.maskMove7;v07062/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
      c6e.MaskMoves.Part0000.maskMove118 v09755/EN.Certificate.ReplayGluingRows.Block324.Share\
      dRowsc2abe0806c6e.MaskMoves.Part0003.maskMove407;v01301/EN.Certificate.ReplayGluingRows.\
      Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove6;v07048/EN.Certificate.Repla\
      yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove117 v09751/EN.Cer\
      tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove405\
      \x3bv01320/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0000.maskMove7;v07022/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0000.maskMove118 v09752/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0003.maskMove404;v07069/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove118 v09756/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove406;v07615/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove124 v1\
      0305/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
      maskMove412;v07587/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0000.maskMove122 v10291/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0003.maskMove413;v07605/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove123 v10285/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove413;v07575/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove124 v10286\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.mask\
      Move412;v07621/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0000.maskMove124 v10304/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0003.maskMove413;v07267/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove132 v09901/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove420;v07255/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove130 v09866/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove\
      420;v07231/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0001.maskMove132 v09873/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0003.maskMove420;v07231/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0001.maskMove133 v09810/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove420;v07273/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove132 v09887/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove420;\
      v07813/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      1.maskMove136 v10527/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0003.maskMove425;v07799/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0001.maskMove136 v10499/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove425;v07792/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove135 v10485/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove425;v077\
      60/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
      skMove136 v10492/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0003.maskMove425;v07728/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0001.maskMove136 v10422/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove425;v07820/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove136 v10513/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove425;v09783/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
      ve188 v10950/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0003.maskMove472;v09751/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0001.maskMove187 v10936/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0003.maskMove468;v09768/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove187 v10943/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove469;v09771/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove18\
      9 v10947/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      003.maskMove473;v09778/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0001.maskMove187 v10953/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0003.maskMove469;v10344/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove192 v11227/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove478;v10323/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove192 v1\
      1099/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
      maskMove478;v10285/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0001.maskMove192 v11206/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0003.maskMove477;v10317/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove192 v11213/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove478;v10330/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove192 v11146\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.mask\
      Move477;v10337/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0001.maskMove192 v11180/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0003.maskMove478;v09936/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove197 v11044/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove487;v09866/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove197 v11005/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove\
      486;v09915/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0001.maskMove197 v11012/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0003.maskMove487;v09817/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0001.maskMove197 v10980/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove487;v09922/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove197 v11024/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove487;\
      v09929/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      1.maskMove197 v11030/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0003.maskMove487;v10569/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0001.maskMove199 v11452/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove493;v10548/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove199 v11324/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove493;v104\
      85/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
      skMove199 v11431/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0003.maskMove492;v10541/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0001.maskMove199 v11438/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove493;v10429/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove199 v11285/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove493;v10555/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
      ve199 v11371/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0003.maskMove492;v10562/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0001.maskMove199 v11405/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0003.maskMove493;v01361/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove7;v01300/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove6;v01319/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove7"

/-- The block column at an offset from column 000 in row 021. -/
noncomputable def Row021From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 021 from column 000. -/
abbrev Row021From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 21) (Row021From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row021From000Witnesses[j.val]?.getD []) (Row021From000[j.val]?.getD ([], [])).1 = true

theorem Row021From000Slice0Cell0 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (0 : Fin ((74 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template97
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell1 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (0 : Fin ((74 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template98
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell2 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (0 : Fin ((74 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template99
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell3 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (0 : Fin ((74 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template98
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell4 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (0 : Fin ((74 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template99
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell5 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (0 : Fin ((74 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template98
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell6 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (0 : Fin ((74 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template99
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell7 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (0 : Fin ((74 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template99
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell8 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (0 : Fin ((74 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template100
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell9 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (0 : Fin ((74 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template100
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell10 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (0 : Fin ((74 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template100
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell11 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (0 : Fin ((74 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template100
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell12 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (0 : Fin ((74 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template100
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell13 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (0 : Fin ((74 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template101
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell14 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (0 : Fin ((74 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template101
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell15 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (0 : Fin ((74 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template101
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0 : ∀ j : Fin (indexSliceWidth 74 (0 : Fin ((74 + 15) / 16))),
    Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice (0 : Fin ((74 + 15) / 16)) j)) := by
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
  · exact Row021From000Slice0Cell13
  · exact Row021From000Slice0Cell14
  · exact Row021From000Slice0Cell15

theorem Row021From000Slice1Cell0 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (1 : Fin ((74 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template101
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice1Cell1 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (1 : Fin ((74 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template101
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice1Cell2 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (1 : Fin ((74 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice1Cell3 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (1 : Fin ((74 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice1Cell4 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (1 : Fin ((74 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice1Cell5 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (1 : Fin ((74 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice1Cell6 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (1 : Fin ((74 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice1Cell7 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (1 : Fin ((74 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice1Cell8 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (1 : Fin ((74 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template103
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice1Cell9 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (1 : Fin ((74 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template104
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice1Cell10 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (1 : Fin ((74 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template103
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice1Cell11 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (1 : Fin ((74 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template104
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice1Cell12 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (1 : Fin ((74 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template103
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice1Cell13 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (1 : Fin ((74 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template104
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice1Cell14 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (1 : Fin ((74 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template104
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice1Cell15 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (1 : Fin ((74 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template105
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice1 : ∀ j : Fin (indexSliceWidth 74 (1 : Fin ((74 + 15) / 16))),
    Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice (1 : Fin ((74 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row021From000Slice1Cell0
  · exact Row021From000Slice1Cell1
  · exact Row021From000Slice1Cell2
  · exact Row021From000Slice1Cell3
  · exact Row021From000Slice1Cell4
  · exact Row021From000Slice1Cell5
  · exact Row021From000Slice1Cell6
  · exact Row021From000Slice1Cell7
  · exact Row021From000Slice1Cell8
  · exact Row021From000Slice1Cell9
  · exact Row021From000Slice1Cell10
  · exact Row021From000Slice1Cell11
  · exact Row021From000Slice1Cell12
  · exact Row021From000Slice1Cell13
  · exact Row021From000Slice1Cell14
  · exact Row021From000Slice1Cell15

theorem Row021From000Slice2Cell0 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (2 : Fin ((74 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template105
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice2Cell1 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (2 : Fin ((74 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template105
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice2Cell2 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (2 : Fin ((74 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template105
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice2Cell3 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (2 : Fin ((74 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template105
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice2Cell4 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (2 : Fin ((74 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template106
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice2Cell5 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (2 : Fin ((74 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template106
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice2Cell6 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (2 : Fin ((74 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template106
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice2Cell7 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (2 : Fin ((74 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template106
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice2Cell8 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (2 : Fin ((74 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template106
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice2Cell9 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (2 : Fin ((74 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice2Cell10 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (2 : Fin ((74 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice2Cell11 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (2 : Fin ((74 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice2Cell12 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (2 : Fin ((74 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice2Cell13 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (2 : Fin ((74 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice2Cell14 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (2 : Fin ((74 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice2Cell15 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (2 : Fin ((74 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template108
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice2 : ∀ j : Fin (indexSliceWidth 74 (2 : Fin ((74 + 15) / 16))),
    Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice (2 : Fin ((74 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row021From000Slice2Cell0
  · exact Row021From000Slice2Cell1
  · exact Row021From000Slice2Cell2
  · exact Row021From000Slice2Cell3
  · exact Row021From000Slice2Cell4
  · exact Row021From000Slice2Cell5
  · exact Row021From000Slice2Cell6
  · exact Row021From000Slice2Cell7
  · exact Row021From000Slice2Cell8
  · exact Row021From000Slice2Cell9
  · exact Row021From000Slice2Cell10
  · exact Row021From000Slice2Cell11
  · exact Row021From000Slice2Cell12
  · exact Row021From000Slice2Cell13
  · exact Row021From000Slice2Cell14
  · exact Row021From000Slice2Cell15

theorem Row021From000Slice3Cell0 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (3 : Fin ((74 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template108
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice3Cell1 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (3 : Fin ((74 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template108
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice3Cell2 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (3 : Fin ((74 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template108
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice3Cell3 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (3 : Fin ((74 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template108
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice3Cell4 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (3 : Fin ((74 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice3Cell5 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (3 : Fin ((74 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice3Cell6 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (3 : Fin ((74 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice3Cell7 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (3 : Fin ((74 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice3Cell8 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (3 : Fin ((74 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice3Cell9 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (3 : Fin ((74 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice3Cell10 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (3 : Fin ((74 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice3Cell11 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (3 : Fin ((74 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice3Cell12 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (3 : Fin ((74 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice3Cell13 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (3 : Fin ((74 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice3Cell14 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (3 : Fin ((74 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice3Cell15 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (3 : Fin ((74 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice3 : ∀ j : Fin (indexSliceWidth 74 (3 : Fin ((74 + 15) / 16))),
    Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice (3 : Fin ((74 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row021From000Slice3Cell0
  · exact Row021From000Slice3Cell1
  · exact Row021From000Slice3Cell2
  · exact Row021From000Slice3Cell3
  · exact Row021From000Slice3Cell4
  · exact Row021From000Slice3Cell5
  · exact Row021From000Slice3Cell6
  · exact Row021From000Slice3Cell7
  · exact Row021From000Slice3Cell8
  · exact Row021From000Slice3Cell9
  · exact Row021From000Slice3Cell10
  · exact Row021From000Slice3Cell11
  · exact Row021From000Slice3Cell12
  · exact Row021From000Slice3Cell13
  · exact Row021From000Slice3Cell14
  · exact Row021From000Slice3Cell15

theorem Row021From000Slice4Cell0 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (4 : Fin ((74 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice4Cell1 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (4 : Fin ((74 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice4Cell2 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (4 : Fin ((74 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice4Cell3 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (4 : Fin ((74 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice4Cell4 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (4 : Fin ((74 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice4Cell5 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (4 : Fin ((74 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice4Cell6 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (4 : Fin ((74 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice4Cell7 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (4 : Fin ((74 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template112
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice4Cell8 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (4 : Fin ((74 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template112
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice4Cell9 : Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice
    (4 : Fin ((74 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template112
      (Row021From000Witnesses[(indexAfter (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice4 : ∀ j : Fin (indexSliceWidth 74 (4 : Fin ((74 + 15) / 16))),
    Row021From000Claim (indexAfter (n := 95) 21 (indexFromSlice (4 : Fin ((74 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row021From000Slice4Cell0
  · exact Row021From000Slice4Cell1
  · exact Row021From000Slice4Cell2
  · exact Row021From000Slice4Cell3
  · exact Row021From000Slice4Cell4
  · exact Row021From000Slice4Cell5
  · exact Row021From000Slice4Cell6
  · exact Row021From000Slice4Cell7
  · exact Row021From000Slice4Cell8
  · exact Row021From000Slice4Cell9

theorem Row021From000Tail : ∀ j : Fin 74, Row021From000Claim (indexAfter (n := 95) 21 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row021From000Slice0
  · exact Row021From000Slice1
  · exact Row021From000Slice2
  · exact Row021From000Slice3
  · exact Row021From000Slice4

theorem Row021From000Check : ∀ j : Fin 95, 21 ≤ j.val + 0 → Row021From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 21) Row021From000Tail j hupper


theorem Row021From000OK (j : Fin 95) (hupper : 21 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 21).val] = some F ∧
      decodeFlag root block.flags[(Row021From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row021From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row021From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows016From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v00246;v00819;v00211;v00782;v00264;v00856;v00835;v01967;v02004;v01877;v0\
    1930;v01984;v01254;v01157;v01268;v01229;v01199;v02251;v02268;v02119;v02193;v02136;v02230;v0023\
    9;v01089;v00204;v01034;v00260;v01064;v01103;v02525;v02536;v02536;v02549;v02549;v01913;v01860;v\
    01933;v01933;v01950;v02778;v02704;v02704;v02759;v02613;v02759;v01384;v01325;v01404;v01325;v014\
    04;v02733;v02746;v02657;v02767;v02602;v02686;v02161;v02081;v02197;v02177;v02081;v02197;v03066;\
    v03008;v03045;v03082;v02911;v02893;v02990;v00236;v00201;v00259"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v00246/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
      c6e.MaskMoves.Part0000.maskMove1;v00819/EN.Certificate.ReplayGluingRows.Block324.SharedR\
      owsc2abe0806c6e.MaskMoves.Part0000.maskMove8;v00211/EN.Certificate.ReplayGluingRows.Bloc\
      k324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove1;v00782/EN.Certificate.ReplayGlu\
      ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove8;v00264/EN.Certifica\
      te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove0;v00856/\
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskM\
      ove8;v00835/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
      rt0000.maskMove9;v01967/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
      MaskMoves.Part0000.maskMove10;v02004/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0000.maskMove10;v01877/EN.Certificate.ReplayGluingRows.Block3\
      24.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove10;v01930/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove10;v01984/EN.Certifica\
      te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove11;v01254\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mask\
      Move13;v01157/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
      Part0000.maskMove13;v01268/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0000.maskMove12;v01229/EN.Certificate.ReplayGluingRows.Block324.SharedR\
      owsc2abe0806c6e.MaskMoves.Part0000.maskMove12;v01199/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove13;v02251/EN.Certificate.ReplayG\
      luingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v02268/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove15;v02\
      119/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.m\
      askMove14;v02193/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0000.maskMove14;v02136/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
      06c6e.MaskMoves.Part0000.maskMove15;v02230/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v00239/EN.Certificate.ReplayGluingRows.\
      Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove1;v01089/EN.Certificate.Repla\
      yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove17;v00204/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove1;v0\
      1034/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.\
      maskMove17;v00260/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMo\
      ves.Part0000.maskMove0;v01064/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
      06c6e.MaskMoves.Part0000.maskMove16;v01103/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0000.maskMove16;v02525/EN.Certificate.ReplayGluingRows.\
      Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove19;v02536/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove18;v02536/EN.Cer\
      tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove27;\
      v02549/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      0.maskMove21;v02549/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
      Moves.Part0000.maskMove23;v01913/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0000.maskMove28;v01860/EN.Certificate.ReplayGluingRows.Block324.S\
      haredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove28;v01933/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove28;v01933/EN.Certificate.R\
      eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove29;v01950/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove\
      28;v02778/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part\
      0000.maskMove30;v02704/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0000.maskMove31;v02704/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc\
      2abe0806c6e.MaskMoves.Part0000.maskMove30;v02759/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove30;v02613/EN.Certificate.ReplayGluin\
      gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove30;v02759/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove31;v01384/\
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskM\
      ove32;v01325/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0000.maskMove32;v01404/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6\
      e.MaskMoves.Part0000.maskMove32;v01325/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0000.maskMove33;v01404/EN.Certificate.ReplayGluingRows.Bloc\
      k324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove33;v02733/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove35;v02746/EN.Certifi\
      cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove34;v026\
      57/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.ma\
      skMove35;v02767/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
      s.Part0000.maskMove35;v02602/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0000.maskMove35;v02686/EN.Certificate.ReplayGluingRows.Block324.Share\
      dRowsc2abe0806c6e.MaskMoves.Part0000.maskMove34;v02161/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v02081/EN.Certificate.Repla\
      yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v02197/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v\
      02177/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000\
      .maskMove36;v02081/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0000.maskMove37;v02197/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
      0806c6e.MaskMoves.Part0000.maskMove37;v03066/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove39;v03008/EN.Certificate.ReplayGluingRow\
      s.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove38;v03045/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove39;v03082/EN.C\
      ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove3\
      8;v02911/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      000.maskMove38;v02893/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Ma\
      skMoves.Part0000.maskMove39;v02990/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0000.maskMove39;v00236/EN.Certificate.ReplayGluingRows.Block324\
      .SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove1;v00201/EN.Certificate.ReplayGluingR\
      ows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove1;v00259/EN.Certificate.R\
      eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove0"

/-- The block column at an offset from column 000 in row 022. -/
noncomputable def Row022From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 022 from column 000. -/
abbrev Row022From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 22) (Row022From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row022From000Witnesses[j.val]?.getD []) (Row022From000[j.val]?.getD ([], [])).1 = true

theorem Row022From000Slice0Cell0 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (0 : Fin ((73 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template113
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell1 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (0 : Fin ((73 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template114
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell2 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (0 : Fin ((73 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template113
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell3 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (0 : Fin ((73 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template114
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell4 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (0 : Fin ((73 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template113
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell5 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (0 : Fin ((73 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template114
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell6 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (0 : Fin ((73 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template114
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell7 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (0 : Fin ((73 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template115
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell8 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (0 : Fin ((73 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template115
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell9 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (0 : Fin ((73 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template115
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell10 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (0 : Fin ((73 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template115
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell11 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (0 : Fin ((73 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template115
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell12 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (0 : Fin ((73 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template116
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell13 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (0 : Fin ((73 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template116
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell14 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (0 : Fin ((73 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template116
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell15 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (0 : Fin ((73 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template116
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0 : ∀ j : Fin (indexSliceWidth 73 (0 : Fin ((73 + 15) / 16))),
    Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice (0 : Fin ((73 + 15) / 16)) j)) := by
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
  · exact Row022From000Slice0Cell12
  · exact Row022From000Slice0Cell13
  · exact Row022From000Slice0Cell14
  · exact Row022From000Slice0Cell15

theorem Row022From000Slice1Cell0 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (1 : Fin ((73 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template116
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice1Cell1 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (1 : Fin ((73 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template117
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice1Cell2 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (1 : Fin ((73 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template117
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice1Cell3 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (1 : Fin ((73 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template117
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice1Cell4 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (1 : Fin ((73 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template117
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice1Cell5 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (1 : Fin ((73 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template117
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice1Cell6 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (1 : Fin ((73 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template117
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice1Cell7 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (1 : Fin ((73 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template118
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice1Cell8 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (1 : Fin ((73 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template119
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice1Cell9 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (1 : Fin ((73 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template118
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice1Cell10 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (1 : Fin ((73 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template119
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice1Cell11 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (1 : Fin ((73 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template118
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice1Cell12 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (1 : Fin ((73 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template119
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice1Cell13 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (1 : Fin ((73 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template119
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice1Cell14 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (1 : Fin ((73 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template120
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice1Cell15 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (1 : Fin ((73 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template120
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice1 : ∀ j : Fin (indexSliceWidth 73 (1 : Fin ((73 + 15) / 16))),
    Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice (1 : Fin ((73 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row022From000Slice1Cell0
  · exact Row022From000Slice1Cell1
  · exact Row022From000Slice1Cell2
  · exact Row022From000Slice1Cell3
  · exact Row022From000Slice1Cell4
  · exact Row022From000Slice1Cell5
  · exact Row022From000Slice1Cell6
  · exact Row022From000Slice1Cell7
  · exact Row022From000Slice1Cell8
  · exact Row022From000Slice1Cell9
  · exact Row022From000Slice1Cell10
  · exact Row022From000Slice1Cell11
  · exact Row022From000Slice1Cell12
  · exact Row022From000Slice1Cell13
  · exact Row022From000Slice1Cell14
  · exact Row022From000Slice1Cell15

theorem Row022From000Slice2Cell0 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (2 : Fin ((73 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template120
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice2Cell1 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (2 : Fin ((73 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template120
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice2Cell2 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (2 : Fin ((73 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template120
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice2Cell3 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (2 : Fin ((73 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template121
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice2Cell4 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (2 : Fin ((73 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template121
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice2Cell5 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (2 : Fin ((73 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template121
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice2Cell6 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (2 : Fin ((73 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template121
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice2Cell7 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (2 : Fin ((73 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template121
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice2Cell8 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (2 : Fin ((73 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template122
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice2Cell9 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (2 : Fin ((73 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template122
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice2Cell10 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (2 : Fin ((73 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template122
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice2Cell11 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (2 : Fin ((73 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template122
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice2Cell12 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (2 : Fin ((73 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template122
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice2Cell13 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (2 : Fin ((73 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template122
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice2Cell14 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (2 : Fin ((73 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template123
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice2Cell15 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (2 : Fin ((73 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template123
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice2 : ∀ j : Fin (indexSliceWidth 73 (2 : Fin ((73 + 15) / 16))),
    Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice (2 : Fin ((73 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row022From000Slice2Cell0
  · exact Row022From000Slice2Cell1
  · exact Row022From000Slice2Cell2
  · exact Row022From000Slice2Cell3
  · exact Row022From000Slice2Cell4
  · exact Row022From000Slice2Cell5
  · exact Row022From000Slice2Cell6
  · exact Row022From000Slice2Cell7
  · exact Row022From000Slice2Cell8
  · exact Row022From000Slice2Cell9
  · exact Row022From000Slice2Cell10
  · exact Row022From000Slice2Cell11
  · exact Row022From000Slice2Cell12
  · exact Row022From000Slice2Cell13
  · exact Row022From000Slice2Cell14
  · exact Row022From000Slice2Cell15

theorem Row022From000Slice3Cell0 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (3 : Fin ((73 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template123
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice3Cell1 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (3 : Fin ((73 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template123
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice3Cell2 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (3 : Fin ((73 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template123
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice3Cell3 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (3 : Fin ((73 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template124
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice3Cell4 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (3 : Fin ((73 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template124
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice3Cell5 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (3 : Fin ((73 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template124
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice3Cell6 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (3 : Fin ((73 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template124
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice3Cell7 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (3 : Fin ((73 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template124
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice3Cell8 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (3 : Fin ((73 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template124
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice3Cell9 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (3 : Fin ((73 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template125
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice3Cell10 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (3 : Fin ((73 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template125
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice3Cell11 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (3 : Fin ((73 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template125
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice3Cell12 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (3 : Fin ((73 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template125
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice3Cell13 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (3 : Fin ((73 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template125
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice3Cell14 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (3 : Fin ((73 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template125
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice3Cell15 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (3 : Fin ((73 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template126
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice3 : ∀ j : Fin (indexSliceWidth 73 (3 : Fin ((73 + 15) / 16))),
    Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice (3 : Fin ((73 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row022From000Slice3Cell0
  · exact Row022From000Slice3Cell1
  · exact Row022From000Slice3Cell2
  · exact Row022From000Slice3Cell3
  · exact Row022From000Slice3Cell4
  · exact Row022From000Slice3Cell5
  · exact Row022From000Slice3Cell6
  · exact Row022From000Slice3Cell7
  · exact Row022From000Slice3Cell8
  · exact Row022From000Slice3Cell9
  · exact Row022From000Slice3Cell10
  · exact Row022From000Slice3Cell11
  · exact Row022From000Slice3Cell12
  · exact Row022From000Slice3Cell13
  · exact Row022From000Slice3Cell14
  · exact Row022From000Slice3Cell15

theorem Row022From000Slice4Cell0 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (4 : Fin ((73 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template126
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice4Cell1 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (4 : Fin ((73 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template126
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice4Cell2 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (4 : Fin ((73 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template126
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice4Cell3 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (4 : Fin ((73 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template126
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice4Cell4 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (4 : Fin ((73 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template126
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice4Cell5 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (4 : Fin ((73 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template126
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice4Cell6 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (4 : Fin ((73 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template127
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice4Cell7 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (4 : Fin ((73 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template127
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice4Cell8 : Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice
    (4 : Fin ((73 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template127
      (Row022From000Witnesses[(indexAfter (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice4 : ∀ j : Fin (indexSliceWidth 73 (4 : Fin ((73 + 15) / 16))),
    Row022From000Claim (indexAfter (n := 95) 22 (indexFromSlice (4 : Fin ((73 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row022From000Slice4Cell0
  · exact Row022From000Slice4Cell1
  · exact Row022From000Slice4Cell2
  · exact Row022From000Slice4Cell3
  · exact Row022From000Slice4Cell4
  · exact Row022From000Slice4Cell5
  · exact Row022From000Slice4Cell6
  · exact Row022From000Slice4Cell7
  · exact Row022From000Slice4Cell8

theorem Row022From000Tail : ∀ j : Fin 73, Row022From000Claim (indexAfter (n := 95) 22 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row022From000Slice0
  · exact Row022From000Slice1
  · exact Row022From000Slice2
  · exact Row022From000Slice3
  · exact Row022From000Slice4

theorem Row022From000Check : ∀ j : Fin 95, 22 ≤ j.val + 0 → Row022From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 22) Row022From000Tail j hupper


theorem Row022From000OK (j : Fin 95) (hupper : 22 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 22).val] = some F ∧
      decodeFlag root block.flags[(Row022From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row022From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row022From000Check j hupper)



/-- The pattern keys and flag relabelings for row 023 starting at column 000. -/
noncomputable def Row023From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;v03813 v04817;v00782;v03802 v04765;v00856;v03825 v04823;v03819 v04\
      796;v04786 v07157;v04813 v07170;v04761 v07137;v04806 v07184;v04792 v07111;v04025 v05340;\
      v03981 v05235;v04045 v05354;v04038 v05347;v04006 v05277;v05307 v07530;v05335 v07543;v052\
      30 v07505;v05328 v07554;v05321 v07517;v05272 v07487;v00810;v03924 v05450;v00773;v03905 v\
      05422;v00847;v03937 v05460;v03944 v05455;v05412 v07596;v05445 v07609;v05418 v07572;v0543\
      8 v07618;v05431 v07583;v04516 v06299;v04499 v06222;v04527 v06327;v04527 v06306;v04534 v0\
      6313;v06258 v07843;v06286 v07803;v06216 v07830;v06293 v07856;v06272 v07738;v06279 v07770\
      \x3bv04100 v05617;v04081 v05554;v04111 v05638;v04081 v05512;v04111 v05624;v05583 v07680;\
      v05604 v07693;v05548 v07656;v05611 v07702;v05506 v07639;v05597 v07667;v04598 v06551;v045\
      73 v06474;v04615 v06579;v04609 v06558;v04573 v06425;v04615 v06565;v06510 v08043;v06538 v\
      08003;v06468 v08030;v06545 v08056;v06524 v07938;v06419 v07900;v06531 v07970;v00805;v0076\
      8;v00842"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v03813/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0000.maskMove91 v04817/EN.Certificate.ReplayGluingRows.Block324.Share\
      dRowsc2abe0806c6e.MaskMoves.Part0002.maskMove363;v00782/EN.Certificate.ReplayGluingRows.\
      Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove8;v03802/EN.Certificate.Repla\
      yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove91 v04765/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove363;\
      v00856/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      0.maskMove8;v03825/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0000.maskMove91 v04823/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
      0806c6e.MaskMoves.Part0002.maskMove363;v03819/EN.Certificate.ReplayGluingRows.Block324.S\
      haredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove92 v04796/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove364;v04786/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove94 v07157/EN\
      .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMov\
      e365;v04813/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
      rt0000.maskMove94 v07170/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0002.maskMove365;v04761/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0000.maskMove94 v07137/EN.Certificate.ReplayGluingRows.Bloc\
      k324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove365;v04806/EN.Certificate.ReplayG\
      luingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove94 v07184/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove365;v0\
      4792/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.\
      maskMove95 v07111/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMo\
      ves.Part0002.maskMove365;v04025/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
      0806c6e.MaskMoves.Part0000.maskMove98 v05340/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0002.maskMove372;v03981/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove98 v05235/EN.Certificate.R\
      eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove372;v04045/EN\
      .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMov\
      e98 v05354/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0002.maskMove372;v04038/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0000.maskMove98 v05347/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
      sc2abe0806c6e.MaskMoves.Part0002.maskMove372;v04006/EN.Certificate.ReplayGluingRows.Bloc\
      k324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove98 v05277/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove372;v05307/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove102 v0\
      7530/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.\
      maskMove374;v05335/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0000.maskMove102 v07543/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0002.maskMove374;v05230/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove102 v07505/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove374;v05328/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove102 v07554\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mask\
      Move374;v05321/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0000.maskMove102 v07517/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0002.maskMove375;v05272/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0000.maskMove102 v07487/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove374;v00810/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove8;v03924/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove13\
      7 v05450/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      003.maskMove427;v00773/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0000.maskMove8;v03905/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0001.maskMove137 v05422/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove426;v00847/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove8;v03937/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove137 v05460\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.mask\
      Move427;v03944/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0001.maskMove137 v05455/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0003.maskMove427;v05412/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove141 v07596/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove431;v05445/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove141 v07609/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove\
      431;v05418/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0001.maskMove142 v07572/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0003.maskMove431;v05438/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0001.maskMove141 v07618/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove431;v05431/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove141 v07583/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove430;\
      v04516/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      1.maskMove154 v06299/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0003.maskMove445;v04499/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0001.maskMove154 v06222/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove445;v04527/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove154 v06327/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove445;v045\
      27/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
      skMove155 v06306/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0003.maskMove445;v04534/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0001.maskMove154 v06313/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove445;v06258/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove165 v07843/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove450;v06286/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
      ve165 v07803/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0003.maskMove450;v06216/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0001.maskMove165 v07830/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0003.maskMove450;v06293/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove165 v07856/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove450;v06272/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove16\
      5 v07738/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      003.maskMove450;v06279/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0001.maskMove165 v07770/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0003.maskMove450;v04100/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove200 v05617/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove494;v04081/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove200 v0\
      5554/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
      maskMove494;v04111/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0001.maskMove200 v05638/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0003.maskMove494;v04081/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove201 v05512/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove494;v04111/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove201 v05624\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.mask\
      Move494;v05583/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0001.maskMove208 v07680/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0003.maskMove497;v05604/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove208 v07693/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove497;v05548/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove208 v07656/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove\
      497;v05611/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0001.maskMove208 v07702/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0003.maskMove497;v05506/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0001.maskMove208 v07639/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove497;v05597/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove208 v07667/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove496;\
      v04598/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      1.maskMove216 v06551/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0004.maskMove513;v04573/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0001.maskMove216 v06474/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove513;v04615/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove216 v06579/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove513;v046\
      09/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
      skMove216 v06558/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0004.maskMove513;v04573/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0001.maskMove217 v06425/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove513;v04615/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove217 v06565/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove513;v06510/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
      ve224 v08043/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0004.maskMove516;v06538/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0001.maskMove224 v08003/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove516;v06468/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove224 v08030/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove516;v06545/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove22\
      4 v08056/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      004.maskMove516;v06524/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0001.maskMove224 v07938/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0004.maskMove516;v06419/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove224 v07900/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove516;v06531/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove224 v0\
      7970/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
      maskMove516;v00805/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0000.maskMove8;v00768/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0000.maskMove8;v00842/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0000.maskMove8"

/-- The block column at an offset from column 000 in row 023. -/
noncomputable def Row023From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 023 from column 000. -/
abbrev Row023From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 23) (Row023From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row023From000Witnesses[j.val]?.getD []) (Row023From000[j.val]?.getD ([], [])).1 = true

theorem Row023From000Slice0Cell0 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (0 : Fin ((72 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template128
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell1 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (0 : Fin ((72 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template129
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell2 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (0 : Fin ((72 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template128
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell3 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (0 : Fin ((72 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template129
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell4 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (0 : Fin ((72 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template128
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell5 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (0 : Fin ((72 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template128
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell6 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (0 : Fin ((72 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template130
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell7 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (0 : Fin ((72 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template130
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell8 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (0 : Fin ((72 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template130
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell9 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (0 : Fin ((72 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template130
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell10 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (0 : Fin ((72 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template130
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell11 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (0 : Fin ((72 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template131
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell12 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (0 : Fin ((72 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template131
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell13 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (0 : Fin ((72 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template131
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell14 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (0 : Fin ((72 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template131
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell15 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (0 : Fin ((72 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template131
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0 : ∀ j : Fin (indexSliceWidth 72 (0 : Fin ((72 + 15) / 16))),
    Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice (0 : Fin ((72 + 15) / 16)) j)) := by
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
  · exact Row023From000Slice0Cell11
  · exact Row023From000Slice0Cell12
  · exact Row023From000Slice0Cell13
  · exact Row023From000Slice0Cell14
  · exact Row023From000Slice0Cell15

theorem Row023From000Slice1Cell0 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (1 : Fin ((72 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template132
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice1Cell1 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (1 : Fin ((72 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template132
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice1Cell2 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (1 : Fin ((72 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template132
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice1Cell3 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (1 : Fin ((72 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template132
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice1Cell4 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (1 : Fin ((72 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template132
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice1Cell5 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (1 : Fin ((72 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template132
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice1Cell6 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (1 : Fin ((72 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template133
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice1Cell7 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (1 : Fin ((72 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template134
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice1Cell8 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (1 : Fin ((72 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template133
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice1Cell9 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (1 : Fin ((72 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template134
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice1Cell10 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (1 : Fin ((72 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template133
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice1Cell11 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (1 : Fin ((72 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template134
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice1Cell12 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (1 : Fin ((72 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template134
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice1Cell13 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (1 : Fin ((72 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template135
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice1Cell14 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (1 : Fin ((72 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template135
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice1Cell15 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (1 : Fin ((72 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template135
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice1 : ∀ j : Fin (indexSliceWidth 72 (1 : Fin ((72 + 15) / 16))),
    Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice (1 : Fin ((72 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row023From000Slice1Cell0
  · exact Row023From000Slice1Cell1
  · exact Row023From000Slice1Cell2
  · exact Row023From000Slice1Cell3
  · exact Row023From000Slice1Cell4
  · exact Row023From000Slice1Cell5
  · exact Row023From000Slice1Cell6
  · exact Row023From000Slice1Cell7
  · exact Row023From000Slice1Cell8
  · exact Row023From000Slice1Cell9
  · exact Row023From000Slice1Cell10
  · exact Row023From000Slice1Cell11
  · exact Row023From000Slice1Cell12
  · exact Row023From000Slice1Cell13
  · exact Row023From000Slice1Cell14
  · exact Row023From000Slice1Cell15

theorem Row023From000Slice2Cell0 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (2 : Fin ((72 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template135
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice2Cell1 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (2 : Fin ((72 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template135
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice2Cell2 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (2 : Fin ((72 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template136
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice2Cell3 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (2 : Fin ((72 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template136
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice2Cell4 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (2 : Fin ((72 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template136
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice2Cell5 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (2 : Fin ((72 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template136
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice2Cell6 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (2 : Fin ((72 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template136
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice2Cell7 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (2 : Fin ((72 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template137
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice2Cell8 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (2 : Fin ((72 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template137
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice2Cell9 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (2 : Fin ((72 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template137
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice2Cell10 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (2 : Fin ((72 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template137
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice2Cell11 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (2 : Fin ((72 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template137
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice2Cell12 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (2 : Fin ((72 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template137
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice2Cell13 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (2 : Fin ((72 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template138
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice2Cell14 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (2 : Fin ((72 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template138
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice2Cell15 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (2 : Fin ((72 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template138
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice2 : ∀ j : Fin (indexSliceWidth 72 (2 : Fin ((72 + 15) / 16))),
    Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice (2 : Fin ((72 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row023From000Slice2Cell0
  · exact Row023From000Slice2Cell1
  · exact Row023From000Slice2Cell2
  · exact Row023From000Slice2Cell3
  · exact Row023From000Slice2Cell4
  · exact Row023From000Slice2Cell5
  · exact Row023From000Slice2Cell6
  · exact Row023From000Slice2Cell7
  · exact Row023From000Slice2Cell8
  · exact Row023From000Slice2Cell9
  · exact Row023From000Slice2Cell10
  · exact Row023From000Slice2Cell11
  · exact Row023From000Slice2Cell12
  · exact Row023From000Slice2Cell13
  · exact Row023From000Slice2Cell14
  · exact Row023From000Slice2Cell15

theorem Row023From000Slice3Cell0 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (3 : Fin ((72 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template138
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice3Cell1 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (3 : Fin ((72 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template138
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice3Cell2 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (3 : Fin ((72 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template139
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice3Cell3 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (3 : Fin ((72 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template139
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice3Cell4 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (3 : Fin ((72 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template139
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice3Cell5 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (3 : Fin ((72 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template139
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice3Cell6 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (3 : Fin ((72 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template139
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice3Cell7 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (3 : Fin ((72 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template139
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice3Cell8 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (3 : Fin ((72 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template140
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice3Cell9 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (3 : Fin ((72 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template140
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice3Cell10 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (3 : Fin ((72 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template140
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice3Cell11 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (3 : Fin ((72 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template140
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice3Cell12 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (3 : Fin ((72 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template140
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice3Cell13 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (3 : Fin ((72 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template140
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice3Cell14 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (3 : Fin ((72 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice3Cell15 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (3 : Fin ((72 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice3 : ∀ j : Fin (indexSliceWidth 72 (3 : Fin ((72 + 15) / 16))),
    Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice (3 : Fin ((72 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row023From000Slice3Cell0
  · exact Row023From000Slice3Cell1
  · exact Row023From000Slice3Cell2
  · exact Row023From000Slice3Cell3
  · exact Row023From000Slice3Cell4
  · exact Row023From000Slice3Cell5
  · exact Row023From000Slice3Cell6
  · exact Row023From000Slice3Cell7
  · exact Row023From000Slice3Cell8
  · exact Row023From000Slice3Cell9
  · exact Row023From000Slice3Cell10
  · exact Row023From000Slice3Cell11
  · exact Row023From000Slice3Cell12
  · exact Row023From000Slice3Cell13
  · exact Row023From000Slice3Cell14
  · exact Row023From000Slice3Cell15

theorem Row023From000Slice4Cell0 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (4 : Fin ((72 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (4 : Fin ((72 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (4 : Fin ((72 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (4 : Fin ((72 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice4Cell1 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (4 : Fin ((72 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (4 : Fin ((72 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (4 : Fin ((72 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (4 : Fin ((72 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice4Cell2 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (4 : Fin ((72 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (4 : Fin ((72 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (4 : Fin ((72 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (4 : Fin ((72 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice4Cell3 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (4 : Fin ((72 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (4 : Fin ((72 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (4 : Fin ((72 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (4 : Fin ((72 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice4Cell4 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (4 : Fin ((72 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (4 : Fin ((72 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (4 : Fin ((72 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (4 : Fin ((72 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice4Cell5 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (4 : Fin ((72 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (4 : Fin ((72 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template142
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (4 : Fin ((72 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (4 : Fin ((72 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice4Cell6 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (4 : Fin ((72 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (4 : Fin ((72 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template142
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (4 : Fin ((72 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (4 : Fin ((72 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice4Cell7 : Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice
    (4 : Fin ((72 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 95) 23 (indexFromSlice (4 : Fin ((72 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template142
      (Row023From000Witnesses[(indexAfter (n := 95) 23 (indexFromSlice (4 : Fin ((72 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 95) 23 (indexFromSlice (4 : Fin ((72 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice4 : ∀ j : Fin (indexSliceWidth 72 (4 : Fin ((72 + 15) / 16))),
    Row023From000Claim (indexAfter (n := 95) 23 (indexFromSlice (4 : Fin ((72 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row023From000Slice4Cell0
  · exact Row023From000Slice4Cell1
  · exact Row023From000Slice4Cell2
  · exact Row023From000Slice4Cell3
  · exact Row023From000Slice4Cell4
  · exact Row023From000Slice4Cell5
  · exact Row023From000Slice4Cell6
  · exact Row023From000Slice4Cell7

theorem Row023From000Tail : ∀ j : Fin 72, Row023From000Claim (indexAfter (n := 95) 23 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row023From000Slice0
  · exact Row023From000Slice1
  · exact Row023From000Slice2
  · exact Row023From000Slice3
  · exact Row023From000Slice4

theorem Row023From000Check : ∀ j : Fin 95, 23 ≤ j.val + 0 → Row023From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 23) Row023From000Tail j hupper


theorem Row023From000OK (j : Fin 95) (hupper : 23 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 23).val] = some F ∧
      decodeFlag root block.flags[(Row023From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row023From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row023From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows016From000
end
