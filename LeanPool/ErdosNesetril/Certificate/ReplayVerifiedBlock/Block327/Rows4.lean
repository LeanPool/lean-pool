/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Replay.RowMoves326337.P000
public import LeanPool.ErdosNesetril.Replay.RowCheck326337
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block326.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block327Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock327.B0002
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock327.B0004
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock327.B0006
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock327.B0008

/-! Check gluing witnesses and row contributions for certificate block 327. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block327.Rows016From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v03836 v04854;v00922;v03846 v04870;v03846 v04860;v04136 v05710;v04172 v\
      05777;v04178 v05763;v04154 v05744;v04166 v05756;v04159 v05702;v00899;v03976 v05506;v0093\
      4;v03989 v05527;v00885;v03970 v05492;v00917;v03983 v05513;v03995 v05520;v04569 v06665;v0\
      4581 v06706;v04593 v06692;v04563 v06658;v04575 v06678;v04587 v06685;v04135 v05707;v0414\
      7 v05728;v04129 v05688;v04141 v05714;v04134 v05695;v04146 v05721;v04650 v06865;v04661 v0\
      6906;v04666 v06892;v04644 v06858;v04655 v06878;v04649 v06820;v04660 v06885;v00897;v0479\
      2 v07223;v00930;v04812 v07242;v00881;v04785 v07217;v00912;v04760 v07229;v04805 v07236;v0\
      5509 v07720;v05607 v07778;v05600 v07765;v05586 v07752;v05551 v07759;v05614 v07772;v0486\
      5 v07333;v04876 v07352;v04854 v07327;v04860 v07339;v04860 v07304;v04882 v07346;v05710 v0\
      7920;v05777 v07978;v05763 v07965;v05744 v07952;v05750 v07959;v05702 v07882;v05770 v07972\
      \x3bv05506 v07719;v05527 v07745;v05492 v07713;v05499 v07726;v05520 v07732;v05534 v07739;\
      v06665 v08075;v06706 v08103;v06692 v08092;v06658 v08069;v06671 v08081;v06685 v08087;v066\
      99 v08097;v05707 v07919;v05728 v07945;v05688 v07913;v05700 v07926;v05695 v07875;v05721 v\
      07932;v05735 v07939;v06865 v08165;v06906 v08193;v06892 v08182;v06858 v08159;v06871 v0817\
      1;v06820 v08143;v06885 v08177;v06899 v08187;v00896;v00929;v00880;v00910"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v03836/EN.Certificate.RowMoves326337.m109 v04854/EN.Certificate.RowMoves3263\
    37.m140;v00922/EN.Certificate.RowMoves326337.m6;v03846/EN.Certificate.RowMoves326337.m109 v048\
    70/EN.Certificate.RowMoves326337.m140;v03846/EN.Certificate.RowMoves326337.m165 v04860/EN.Cert\
    ificate.RowMoves326337.m207;v04136/EN.Certificate.RowMoves326337.m110 v05710/EN.Certificate.Ro\
    wMoves326337.m141;v04172/EN.Certificate.RowMoves326337.m110 v05777/EN.Certificate.RowMoves3263\
    37.m142;v04178/EN.Certificate.RowMoves326337.m110 v05763/EN.Certificate.RowMoves326337.m142;v0\
    4154/EN.Certificate.RowMoves326337.m110 v05744/EN.Certificate.RowMoves326337.m142;v04166/EN.Ce\
    rtificate.RowMoves326337.m110 v05756/EN.Certificate.RowMoves326337.m142;v04159/EN.Certificate.\
    RowMoves326337.m110 v05702/EN.Certificate.RowMoves326337.m142;v00899/EN.Certificate.RowMoves32\
    6337.m4;v03976/EN.Certificate.RowMoves326337.m113 v05506/EN.Certificate.RowMoves326337.m143;v0\
    0934/EN.Certificate.RowMoves326337.m6;v03989/EN.Certificate.RowMoves326337.m113 v05527/EN.Cert\
    ificate.RowMoves326337.m143;v00885/EN.Certificate.RowMoves326337.m6;v03970/EN.Certificate.RowM\
    oves326337.m113 v05492/EN.Certificate.RowMoves326337.m143;v00917/EN.Certificate.RowMoves326337\
    .m6;v03983/EN.Certificate.RowMoves326337.m113 v05513/EN.Certificate.RowMoves326337.m143;v03995\
    /EN.Certificate.RowMoves326337.m113 v05520/EN.Certificate.RowMoves326337.m143;v04569/EN.Certif\
    icate.RowMoves326337.m115 v06665/EN.Certificate.RowMoves326337.m145;v04581/EN.Certificate.RowM\
    oves326337.m115 v06706/EN.Certificate.RowMoves326337.m145;v04593/EN.Certificate.RowMoves326337\
    .m115 v06692/EN.Certificate.RowMoves326337.m145;v04563/EN.Certificate.RowMoves326337.m115 v066\
    58/EN.Certificate.RowMoves326337.m145;v04575/EN.Certificate.RowMoves326337.m115 v06678/EN.Cert\
    ificate.RowMoves326337.m145;v04587/EN.Certificate.RowMoves326337.m115 v06685/EN.Certificate.Ro\
    wMoves326337.m145;v04135/EN.Certificate.RowMoves326337.m116 v05707/EN.Certificate.RowMoves3263\
    37.m147;v04147/EN.Certificate.RowMoves326337.m116 v05728/EN.Certificate.RowMoves326337.m147;v0\
    4129/EN.Certificate.RowMoves326337.m117 v05688/EN.Certificate.RowMoves326337.m147;v04141/EN.Ce\
    rtificate.RowMoves326337.m117 v05714/EN.Certificate.RowMoves326337.m147;v04134/EN.Certificate.\
    RowMoves326337.m117 v05695/EN.Certificate.RowMoves326337.m147;v04146/EN.Certificate.RowMoves32\
    6337.m117 v05721/EN.Certificate.RowMoves326337.m147;v04650/EN.Certificate.RowMoves326337.m120 \
    v06865/EN.Certificate.RowMoves326337.m149;v04661/EN.Certificate.RowMoves326337.m120 v06906/EN.\
    Certificate.RowMoves326337.m149;v04666/EN.Certificate.RowMoves326337.m184 v06892/EN.Certificat\
    e.RowMoves326337.m149;v04644/EN.Certificate.RowMoves326337.m184 v06858/EN.Certificate.RowMoves\
    326337.m149;v04655/EN.Certificate.RowMoves326337.m184 v06878/EN.Certificate.RowMoves326337.m14\
    9;v04649/EN.Certificate.RowMoves326337.m186 v06820/EN.Certificate.RowMoves326337.m149;v04660/E\
    N.Certificate.RowMoves326337.m184 v06885/EN.Certificate.RowMoves326337.m149;v00897/EN.Certific\
    ate.RowMoves326337.m7;v04792/EN.Certificate.RowMoves326337.m123 v07223/EN.Certificate.RowMoves\
    326337.m151;v00930/EN.Certificate.RowMoves326337.m7;v04812/EN.Certificate.RowMoves326337.m123 \
    v07242/EN.Certificate.RowMoves326337.m151;v00881/EN.Certificate.RowMoves326337.m7;v04785/EN.Ce\
    rtificate.RowMoves326337.m123 v07217/EN.Certificate.RowMoves326337.m151;v00912/EN.Certificate.\
    RowMoves326337.m6;v04760/EN.Certificate.RowMoves326337.m123 v07229/EN.Certificate.RowMoves3263\
    37.m151;v04805/EN.Certificate.RowMoves326337.m123 v07236/EN.Certificate.RowMoves326337.m151;v0\
    5509/EN.Certificate.RowMoves326337.m124 v07720/EN.Certificate.RowMoves326337.m152;v05607/EN.Ce\
    rtificate.RowMoves326337.m124 v07778/EN.Certificate.RowMoves326337.m152;v05600/EN.Certificate.\
    RowMoves326337.m124 v07765/EN.Certificate.RowMoves326337.m152;v05586/EN.Certificate.RowMoves32\
    6337.m124 v07752/EN.Certificate.RowMoves326337.m152;v05551/EN.Certificate.RowMoves326337.m124 \
    v07759/EN.Certificate.RowMoves326337.m152;v05614/EN.Certificate.RowMoves326337.m124 v07772/EN.\
    Certificate.RowMoves326337.m152;v04865/EN.Certificate.RowMoves326337.m128 v07333/EN.Certificat\
    e.RowMoves326337.m154;v04876/EN.Certificate.RowMoves326337.m128 v07352/EN.Certificate.RowMoves\
    326337.m154;v04854/EN.Certificate.RowMoves326337.m128 v07327/EN.Certificate.RowMoves326337.m15\
    4;v04860/EN.Certificate.RowMoves326337.m128 v07339/EN.Certificate.RowMoves326337.m154;v04860/E\
    N.Certificate.RowMoves326337.m195 v07304/EN.Certificate.RowMoves326337.m154;v04882/EN.Certific\
    ate.RowMoves326337.m128 v07346/EN.Certificate.RowMoves326337.m154;v05710/EN.Certificate.RowMov\
    es326337.m129 v07920/EN.Certificate.RowMoves326337.m155;v05777/EN.Certificate.RowMoves326337.m\
    130 v07978/EN.Certificate.RowMoves326337.m155;v05763/EN.Certificate.RowMoves326337.m130 v07965\
    /EN.Certificate.RowMoves326337.m155;v05744/EN.Certificate.RowMoves326337.m130 v07952/EN.Certif\
    icate.RowMoves326337.m155;v05750/EN.Certificate.RowMoves326337.m130 v07959/EN.Certificate.RowM\
    oves326337.m155;v05702/EN.Certificate.RowMoves326337.m130 v07882/EN.Certificate.RowMoves326337\
    .m155;v05770/EN.Certificate.RowMoves326337.m130 v07972/EN.Certificate.RowMoves326337.m155;v055\
    06/EN.Certificate.RowMoves326337.m131 v07719/EN.Certificate.RowMoves326337.m156;v05527/EN.Cert\
    ificate.RowMoves326337.m131 v07745/EN.Certificate.RowMoves326337.m156;v05492/EN.Certificate.Ro\
    wMoves326337.m131 v07713/EN.Certificate.RowMoves326337.m156;v05499/EN.Certificate.RowMoves3263\
    37.m131 v07726/EN.Certificate.RowMoves326337.m156;v05520/EN.Certificate.RowMoves326337.m131 v0\
    7732/EN.Certificate.RowMoves326337.m156;v05534/EN.Certificate.RowMoves326337.m131 v07739/EN.Ce\
    rtificate.RowMoves326337.m156;v06665/EN.Certificate.RowMoves326337.m133 v08075/EN.Certificate.\
    RowMoves326337.m158;v06706/EN.Certificate.RowMoves326337.m133 v08103/EN.Certificate.RowMoves32\
    6337.m158;v06692/EN.Certificate.RowMoves326337.m133 v08092/EN.Certificate.RowMoves326337.m158;\
    v06658/EN.Certificate.RowMoves326337.m133 v08069/EN.Certificate.RowMoves326337.m158;v06671/EN.\
    Certificate.RowMoves326337.m133 v08081/EN.Certificate.RowMoves326337.m158;v06685/EN.Certificat\
    e.RowMoves326337.m133 v08087/EN.Certificate.RowMoves326337.m158;v06699/EN.Certificate.RowMoves\
    326337.m133 v08097/EN.Certificate.RowMoves326337.m158;v05707/EN.Certificate.RowMoves326337.m13\
    5 v07919/EN.Certificate.RowMoves326337.m160;v05728/EN.Certificate.RowMoves326337.m135 v07945/E\
    N.Certificate.RowMoves326337.m160;v05688/EN.Certificate.RowMoves326337.m135 v07913/EN.Certific\
    ate.RowMoves326337.m160;v05700/EN.Certificate.RowMoves326337.m135 v07926/EN.Certificate.RowMov\
    es326337.m160;v05695/EN.Certificate.RowMoves326337.m135 v07875/EN.Certificate.RowMoves326337.m\
    160;v05721/EN.Certificate.RowMoves326337.m135 v07932/EN.Certificate.RowMoves326337.m160;v05735\
    /EN.Certificate.RowMoves326337.m135 v07939/EN.Certificate.RowMoves326337.m160;v06865/EN.Certif\
    icate.RowMoves326337.m137 v08165/EN.Certificate.RowMoves326337.m162;v06906/EN.Certificate.RowM\
    oves326337.m137 v08193/EN.Certificate.RowMoves326337.m162;v06892/EN.Certificate.RowMoves326337\
    .m137 v08182/EN.Certificate.RowMoves326337.m162;v06858/EN.Certificate.RowMoves326337.m137 v081\
    59/EN.Certificate.RowMoves326337.m162;v06871/EN.Certificate.RowMoves326337.m137 v08171/EN.Cert\
    ificate.RowMoves326337.m162;v06820/EN.Certificate.RowMoves326337.m137 v08143/EN.Certificate.Ro\
    wMoves326337.m162;v06885/EN.Certificate.RowMoves326337.m137 v08177/EN.Certificate.RowMoves3263\
    37.m162;v06899/EN.Certificate.RowMoves326337.m137 v08187/EN.Certificate.RowMoves326337.m162;v0\
    0896/EN.Certificate.RowMoves326337.m6;v00929/EN.Certificate.RowMoves326337.m6;v00880/EN.Certif\
    icate.RowMoves326337.m6;v00910/EN.Certificate.RowMoves326337.m6"

/-- The block column at an offset from column 000 in row 018. -/
noncomputable def Row018From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 018 from column 000. -/
def Row018From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 18) (Row018From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row018From000Witnesses[j.val]?.getD []) (Row018From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 018 from column 000. -/
abbrev Row018From000Claim (j : Fin 116) : Prop := Row018From000Test j = true

theorem Row018From000Tail : ∀ j : Fin 98, Row018From000Claim (indexAfter (n := 116) 18 j) := by
  exact RowCheck326337.sound (fun j : Fin 98 => Row018From000Test (indexAfter (n := 116) 18 j))
    (by checked_rfl)

theorem Row018From000Check : ∀ j : Fin 116, 18 ≤ j.val + 0 → Row018From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 18) Row018From000Tail j hupper


theorem Row018From000OK (j : Fin 116) (hupper : 18 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 18).val] = some F ∧
      decodeFlag root block.flags[(Row018From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row018From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row018From000Check j hupper)



/-- The pattern keys and flag relabelings for row 019 starting at column 000. -/
noncomputable def Row019From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;v00420;v00955;v00967;v01497;v01655;v01655;v01576;v01634;v01576;v00356;\
      v01201;v00441;v01230;v00356;v01159;v00417;v01256;v01269;v02084;v02179;v02200;v02083;v021\
      63;v02199;v01575;v01654;v01496;v01633;v01574;v01653;v02322;v02386;v02386;v02321;v02370;v\
      02321;v02385;v00355;v01877;v00439;v01894;v00352;v01876;v00415;v01841;v01857;v02584;v0269\
      4;v02674;v02660;v02639;v02715;v02447;v02490;v02446;v02433;v02459;v02474;v02838;v02998;v0\
      2977;v02956;v02943;v02858;v03019;v02657;v02691;v02581;v02636;v02670;v02712;v03144;v03259\
      \x3bv03189;v03143;v03231;v03188;v03243;v02955;v02995;v02835;v02940;v02857;v02974;v03016;\
      v03390;v03505;v03435;v03389;v03477;v03320;v03434;v03489;v00354;v00438;v00351;v00414"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v00420/EN.Certificate.RowMoves326337.m1;v00955/EN.Certificate.RowMoves\
      326337.m6;v00967/EN.Certificate.RowMoves326337.m6;v01497/EN.Certificate.RowMoves326337.m\
      8;v01655/EN.Certificate.RowMoves326337.m8;v01655/EN.Certificate.RowMoves326337.m9;v01576\
      /EN.Certificate.RowMoves326337.m8;v01634/EN.Certificate.RowMoves326337.m8;v01576/EN.Cert\
      ificate.RowMoves326337.m9;v00356/EN.Certificate.RowMoves326337.m0;v01201/EN.Certificate.\
      RowMoves326337.m10;v00441/EN.Certificate.RowMoves326337.m0;v01230/EN.Certificate.RowMove\
      s326337.m11;v00356/EN.Certificate.RowMoves326337.m1;v01159/EN.Certificate.RowMoves326337\
      .m10;v00417/EN.Certificate.RowMoves326337.m0;v01256/EN.Certificate.RowMoves326337.m10;v0\
      1269/EN.Certificate.RowMoves326337.m11;v02084/EN.Certificate.RowMoves326337.m12;v02179/E\
      N.Certificate.RowMoves326337.m13;v02200/EN.Certificate.RowMoves326337.m12;v02083/EN.Cert\
      ificate.RowMoves326337.m13;v02163/EN.Certificate.RowMoves326337.m13;v02199/EN.Certificat\
      e.RowMoves326337.m13;v01575/EN.Certificate.RowMoves326337.m14;v01654/EN.Certificate.RowM\
      oves326337.m14;v01496/EN.Certificate.RowMoves326337.m15;v01633/EN.Certificate.RowMoves32\
      6337.m15;v01574/EN.Certificate.RowMoves326337.m15;v01653/EN.Certificate.RowMoves326337.m\
      15;v02322/EN.Certificate.RowMoves326337.m16;v02386/EN.Certificate.RowMoves326337.m18;v02\
      386/EN.Certificate.RowMoves326337.m19;v02321/EN.Certificate.RowMoves326337.m20;v02370/EN\
      .Certificate.RowMoves326337.m21;v02321/EN.Certificate.RowMoves326337.m21;v02385/EN.Certi\
      ficate.RowMoves326337.m21;v00355/EN.Certificate.RowMoves326337.m0;v01877/EN.Certificate.\
      RowMoves326337.m22;v00439/EN.Certificate.RowMoves326337.m1;v01894/EN.Certificate.RowMove\
      s326337.m23;v00352/EN.Certificate.RowMoves326337.m1;v01876/EN.Certificate.RowMoves326337\
      .m23;v00415/EN.Certificate.RowMoves326337.m1;v01841/EN.Certificate.RowMoves326337.m23;v0\
      1857/EN.Certificate.RowMoves326337.m23;v02584/EN.Certificate.RowMoves326337.m25;v02694/E\
      N.Certificate.RowMoves326337.m25;v02674/EN.Certificate.RowMoves326337.m25;v02660/EN.Cert\
      ificate.RowMoves326337.m25;v02639/EN.Certificate.RowMoves326337.m25;v02715/EN.Certificat\
      e.RowMoves326337.m25;v02447/EN.Certificate.RowMoves326337.m27;v02490/EN.Certificate.RowM\
      oves326337.m29;v02446/EN.Certificate.RowMoves326337.m31;v02433/EN.Certificate.RowMoves32\
      6337.m29;v02459/EN.Certificate.RowMoves326337.m29;v02474/EN.Certificate.RowMoves326337.m\
      29;v02838/EN.Certificate.RowMoves326337.m33;v02998/EN.Certificate.RowMoves326337.m33;v02\
      977/EN.Certificate.RowMoves326337.m33;v02956/EN.Certificate.RowMoves326337.m34;v02943/EN\
      .Certificate.RowMoves326337.m33;v02858/EN.Certificate.RowMoves326337.m34;v03019/EN.Certi\
      ficate.RowMoves326337.m33;v02657/EN.Certificate.RowMoves326337.m35;v02691/EN.Certificate\
      .RowMoves326337.m35;v02581/EN.Certificate.RowMoves326337.m35;v02636/EN.Certificate.RowMo\
      ves326337.m35;v02670/EN.Certificate.RowMoves326337.m36;v02712/EN.Certificate.RowMoves326\
      337.m35;v03144/EN.Certificate.RowMoves326337.m37;v03259/EN.Certificate.RowMoves326337.m3\
      9;v03189/EN.Certificate.RowMoves326337.m38;v03143/EN.Certificate.RowMoves326337.m39;v032\
      31/EN.Certificate.RowMoves326337.m39;v03188/EN.Certificate.RowMoves326337.m40;v03243/EN.\
      Certificate.RowMoves326337.m40;v02955/EN.Certificate.RowMoves326337.m42;v02995/EN.Certif\
      icate.RowMoves326337.m42;v02835/EN.Certificate.RowMoves326337.m42;v02940/EN.Certificate.\
      RowMoves326337.m42;v02857/EN.Certificate.RowMoves326337.m41;v02974/EN.Certificate.RowMov\
      es326337.m42;v03016/EN.Certificate.RowMoves326337.m42;v03390/EN.Certificate.RowMoves3263\
      37.m43;v03505/EN.Certificate.RowMoves326337.m45;v03435/EN.Certificate.RowMoves326337.m44\
      \x3bv03389/EN.Certificate.RowMoves326337.m45;v03477/EN.Certificate.RowMoves326337.m45;v0\
      3320/EN.Certificate.RowMoves326337.m45;v03434/EN.Certificate.RowMoves326337.m46;v03489/E\
      N.Certificate.RowMoves326337.m46;v00354/EN.Certificate.RowMoves326337.m0;v00438/EN.Certi\
      ficate.RowMoves326337.m1;v00351/EN.Certificate.RowMoves326337.m1;v00414/EN.Certificate.R\
      owMoves326337.m1"

/-- The block column at an offset from column 000 in row 019. -/
noncomputable def Row019From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 019 from column 000. -/
def Row019From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 19) (Row019From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row019From000Witnesses[j.val]?.getD []) (Row019From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 019 from column 000. -/
abbrev Row019From000Claim (j : Fin 116) : Prop := Row019From000Test j = true

theorem Row019From000Tail : ∀ j : Fin 97, Row019From000Claim (indexAfter (n := 116) 19 j) := by
  exact RowCheck326337.sound (fun j : Fin 97 => Row019From000Test (indexAfter (n := 116) 19 j))
    (by checked_rfl)

theorem Row019From000Check : ∀ j : Fin 116, 19 ≤ j.val + 0 → Row019From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 19) Row019From000Tail j hupper


theorem Row019From000OK (j : Fin 116) (hupper : 19 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 19).val] = some F ∧
      decodeFlag root block.flags[(Row019From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row019From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row019From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows016From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block327.Rows016From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v03857 v04888;v03862 v04871;v04142 v05717;v04196 v05795;v04196 v05788\
      \x3bv04166 v05756;v04184 v05783;v04166 v05716;v00917;v04008 v05590;v00979;v04040 v05632;\
      v00917;v03983 v05513;v00951;v04027 v05618;v04047 v05625;v04576 v06679;v04611 v06763;v046\
      18 v06751;v04575 v06678;v04600 v06744;v04617 v06750;v04165 v05755;v04195 v05792;v04141 v\
      05714;v04183 v05782;v04164 v05715;v04194 v05787;v04656 v06879;v04682 v06963;v04682 v0695\
      1;v04655 v06878;v04672 v06944;v04655 v06833;v04681 v06950;v00916;v04761 v07230;v00977;v0\
      4779 v07272;v00912;v04760 v07229;v00949;v04754 v07249;v04773 v07260;v05502 v07727;v0557\
      2 v07819;v05565 v07798;v05551 v07759;v05544 v07785;v05579 v07805;v04861 v07340;v04883 v0\
      7382;v04860 v07339;v04855 v07359;v04866 v07311;v04877 v07370;v05703 v07927;v05771 v08019\
      \x3bv05764 v07998;v05750 v07959;v05745 v07985;v05709 v07889;v05778 v08005;v05548 v07758;\
      v05569 v07818;v05499 v07726;v05541 v07784;v05562 v07797;v05576 v07804;v06672 v08082;v067\
      38 v08130;v06726 v08098;v06671 v08081;v06713 v08110;v06725 v08097;v06732 v08121;v05749 v\
      07958;v05768 v08018;v05700 v07926;v05742 v07984;v05708 v07888;v05761 v07997;v05775 v0800\
      4;v06872 v08172;v06938 v08220;v06926 v08188;v06871 v08171;v06913 v08200;v06827 v08150;v0\
      6925 v08187;v06932 v08211;v00914;v00975;v00910;v00947"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v03857/EN.Certificate.RowMoves326337.m109 v04888/EN.Certificate.RowMoves32\
    6337.m140;v03862/EN.Certificate.RowMoves326337.m164 v04871/EN.Certificate.RowMoves326337.m206;\
    v04142/EN.Certificate.RowMoves326337.m110 v05717/EN.Certificate.RowMoves326337.m141;v04196/EN.\
    Certificate.RowMoves326337.m110 v05795/EN.Certificate.RowMoves326337.m141;v04196/EN.Certificat\
    e.RowMoves326337.m111 v05788/EN.Certificate.RowMoves326337.m142;v04166/EN.Certificate.RowMoves\
    326337.m110 v05756/EN.Certificate.RowMoves326337.m142;v04184/EN.Certificate.RowMoves326337.m11\
    0 v05783/EN.Certificate.RowMoves326337.m142;v04166/EN.Certificate.RowMoves326337.m111 v05716/E\
    N.Certificate.RowMoves326337.m142;v00917/EN.Certificate.RowMoves326337.m4;v04008/EN.Certificat\
    e.RowMoves326337.m113 v05590/EN.Certificate.RowMoves326337.m143;v00979/EN.Certificate.RowMoves\
    326337.m4;v04040/EN.Certificate.RowMoves326337.m113 v05632/EN.Certificate.RowMoves326337.m143;\
    v00917/EN.Certificate.RowMoves326337.m6;v03983/EN.Certificate.RowMoves326337.m113 v05513/EN.Ce\
    rtificate.RowMoves326337.m143;v00951/EN.Certificate.RowMoves326337.m4;v04027/EN.Certificate.Ro\
    wMoves326337.m113 v05618/EN.Certificate.RowMoves326337.m143;v04047/EN.Certificate.RowMoves3263\
    37.m113 v05625/EN.Certificate.RowMoves326337.m143;v04576/EN.Certificate.RowMoves326337.m114 v0\
    6679/EN.Certificate.RowMoves326337.m144;v04611/EN.Certificate.RowMoves326337.m115 v06763/EN.Ce\
    rtificate.RowMoves326337.m145;v04618/EN.Certificate.RowMoves326337.m114 v06751/EN.Certificate.\
    RowMoves326337.m144;v04575/EN.Certificate.RowMoves326337.m115 v06678/EN.Certificate.RowMoves32\
    6337.m145;v04600/EN.Certificate.RowMoves326337.m115 v06744/EN.Certificate.RowMoves326337.m145;\
    v04617/EN.Certificate.RowMoves326337.m115 v06750/EN.Certificate.RowMoves326337.m145;v04165/EN.\
    Certificate.RowMoves326337.m116 v05755/EN.Certificate.RowMoves326337.m146;v04195/EN.Certificat\
    e.RowMoves326337.m116 v05792/EN.Certificate.RowMoves326337.m147;v04141/EN.Certificate.RowMoves\
    326337.m117 v05714/EN.Certificate.RowMoves326337.m147;v04183/EN.Certificate.RowMoves326337.m11\
    7 v05782/EN.Certificate.RowMoves326337.m147;v04164/EN.Certificate.RowMoves326337.m117 v05715/E\
    N.Certificate.RowMoves326337.m146;v04194/EN.Certificate.RowMoves326337.m117 v05787/EN.Certific\
    ate.RowMoves326337.m147;v04656/EN.Certificate.RowMoves326337.m118 v06879/EN.Certificate.RowMov\
    es326337.m148;v04682/EN.Certificate.RowMoves326337.m120 v06963/EN.Certificate.RowMoves326337.m\
    149;v04682/EN.Certificate.RowMoves326337.m121 v06951/EN.Certificate.RowMoves326337.m148;v04655\
    /EN.Certificate.RowMoves326337.m184 v06878/EN.Certificate.RowMoves326337.m149;v04672/EN.Certif\
    icate.RowMoves326337.m186 v06944/EN.Certificate.RowMoves326337.m149;v04655/EN.Certificate.RowM\
    oves326337.m186 v06833/EN.Certificate.RowMoves326337.m149;v04681/EN.Certificate.RowMoves326337\
    .m186 v06950/EN.Certificate.RowMoves326337.m149;v00916/EN.Certificate.RowMoves326337.m4;v04761\
    /EN.Certificate.RowMoves326337.m122 v07230/EN.Certificate.RowMoves326337.m150;v00977/EN.Certif\
    icate.RowMoves326337.m6;v04779/EN.Certificate.RowMoves326337.m123 v07272/EN.Certificate.RowMov\
    es326337.m151;v00912/EN.Certificate.RowMoves326337.m6;v04760/EN.Certificate.RowMoves326337.m12\
    3 v07229/EN.Certificate.RowMoves326337.m151;v00949/EN.Certificate.RowMoves326337.m6;v04754/EN.\
    Certificate.RowMoves326337.m123 v07249/EN.Certificate.RowMoves326337.m151;v04773/EN.Certificat\
    e.RowMoves326337.m123 v07260/EN.Certificate.RowMoves326337.m151;v05502/EN.Certificate.RowMoves\
    326337.m124 v07727/EN.Certificate.RowMoves326337.m152;v05572/EN.Certificate.RowMoves326337.m12\
    4 v07819/EN.Certificate.RowMoves326337.m152;v05565/EN.Certificate.RowMoves326337.m124 v07798/E\
    N.Certificate.RowMoves326337.m152;v05551/EN.Certificate.RowMoves326337.m124 v07759/EN.Certific\
    ate.RowMoves326337.m152;v05544/EN.Certificate.RowMoves326337.m124 v07785/EN.Certificate.RowMov\
    es326337.m152;v05579/EN.Certificate.RowMoves326337.m124 v07805/EN.Certificate.RowMoves326337.m\
    152;v04861/EN.Certificate.RowMoves326337.m126 v07340/EN.Certificate.RowMoves326337.m153;v04883\
    /EN.Certificate.RowMoves326337.m193 v07382/EN.Certificate.RowMoves326337.m154;v04860/EN.Certif\
    icate.RowMoves326337.m128 v07339/EN.Certificate.RowMoves326337.m154;v04855/EN.Certificate.RowM\
    oves326337.m193 v07359/EN.Certificate.RowMoves326337.m154;v04866/EN.Certificate.RowMoves326337\
    .m193 v07311/EN.Certificate.RowMoves326337.m154;v04877/EN.Certificate.RowMoves326337.m193 v073\
    70/EN.Certificate.RowMoves326337.m154;v05703/EN.Certificate.RowMoves326337.m129 v07927/EN.Cert\
    ificate.RowMoves326337.m155;v05771/EN.Certificate.RowMoves326337.m129 v08019/EN.Certificate.Ro\
    wMoves326337.m155;v05764/EN.Certificate.RowMoves326337.m129 v07998/EN.Certificate.RowMoves3263\
    37.m155;v05750/EN.Certificate.RowMoves326337.m130 v07959/EN.Certificate.RowMoves326337.m155;v0\
    5745/EN.Certificate.RowMoves326337.m129 v07985/EN.Certificate.RowMoves326337.m155;v05709/EN.Ce\
    rtificate.RowMoves326337.m130 v07889/EN.Certificate.RowMoves326337.m155;v05778/EN.Certificate.\
    RowMoves326337.m129 v08005/EN.Certificate.RowMoves326337.m155;v05548/EN.Certificate.RowMoves32\
    6337.m131 v07758/EN.Certificate.RowMoves326337.m156;v05569/EN.Certificate.RowMoves326337.m131 \
    v07818/EN.Certificate.RowMoves326337.m156;v05499/EN.Certificate.RowMoves326337.m131 v07726/EN.\
    Certificate.RowMoves326337.m156;v05541/EN.Certificate.RowMoves326337.m131 v07784/EN.Certificat\
    e.RowMoves326337.m156;v05562/EN.Certificate.RowMoves326337.m131 v07797/EN.Certificate.RowMoves\
    326337.m156;v05576/EN.Certificate.RowMoves326337.m131 v07804/EN.Certificate.RowMoves326337.m15\
    6;v06672/EN.Certificate.RowMoves326337.m132 v08082/EN.Certificate.RowMoves326337.m157;v06738/E\
    N.Certificate.RowMoves326337.m133 v08130/EN.Certificate.RowMoves326337.m158;v06726/EN.Certific\
    ate.RowMoves326337.m132 v08098/EN.Certificate.RowMoves326337.m233;v06671/EN.Certificate.RowMov\
    es326337.m133 v08081/EN.Certificate.RowMoves326337.m158;v06713/EN.Certificate.RowMoves326337.m\
    133 v08110/EN.Certificate.RowMoves326337.m158;v06725/EN.Certificate.RowMoves326337.m133 v08097\
    /EN.Certificate.RowMoves326337.m159;v06732/EN.Certificate.RowMoves326337.m133 v08121/EN.Certif\
    icate.RowMoves326337.m158;v05749/EN.Certificate.RowMoves326337.m135 v07958/EN.Certificate.RowM\
    oves326337.m160;v05768/EN.Certificate.RowMoves326337.m135 v08018/EN.Certificate.RowMoves326337\
    .m160;v05700/EN.Certificate.RowMoves326337.m135 v07926/EN.Certificate.RowMoves326337.m160;v057\
    42/EN.Certificate.RowMoves326337.m135 v07984/EN.Certificate.RowMoves326337.m160;v05708/EN.Cert\
    ificate.RowMoves326337.m134 v07888/EN.Certificate.RowMoves326337.m160;v05761/EN.Certificate.Ro\
    wMoves326337.m135 v07997/EN.Certificate.RowMoves326337.m160;v05775/EN.Certificate.RowMoves3263\
    37.m135 v08004/EN.Certificate.RowMoves326337.m160;v06872/EN.Certificate.RowMoves326337.m136 v0\
    8172/EN.Certificate.RowMoves326337.m161;v06938/EN.Certificate.RowMoves326337.m137 v08220/EN.Ce\
    rtificate.RowMoves326337.m162;v06926/EN.Certificate.RowMoves326337.m136 v08188/EN.Certificate.\
    RowMoves326337.m242;v06871/EN.Certificate.RowMoves326337.m137 v08171/EN.Certificate.RowMoves32\
    6337.m162;v06913/EN.Certificate.RowMoves326337.m137 v08200/EN.Certificate.RowMoves326337.m162;\
    v06827/EN.Certificate.RowMoves326337.m137 v08150/EN.Certificate.RowMoves326337.m162;v06925/EN.\
    Certificate.RowMoves326337.m137 v08187/EN.Certificate.RowMoves326337.m163;v06932/EN.Certificat\
    e.RowMoves326337.m137 v08211/EN.Certificate.RowMoves326337.m162;v00914/EN.Certificate.RowMoves\
    326337.m4;v00975/EN.Certificate.RowMoves326337.m6;v00910/EN.Certificate.RowMoves326337.m6;v009\
    47/EN.Certificate.RowMoves326337.m6"

/-- The block column at an offset from column 000 in row 020. -/
noncomputable def Row020From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 020 from column 000. -/
def Row020From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 20) (Row020From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row020From000Witnesses[j.val]?.getD []) (Row020From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 020 from column 000. -/
abbrev Row020From000Claim (j : Fin 116) : Prop := Row020From000Test j = true

theorem Row020From000Tail : ∀ j : Fin 96, Row020From000Claim (indexAfter (n := 116) 20 j) := by
  exact RowCheck326337.sound (fun j : Fin 96 => Row020From000Test (indexAfter (n := 116) 20 j))
    (by checked_rfl)

theorem Row020From000Check : ∀ j : Fin 116, 20 ≤ j.val + 0 → Row020From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 20) Row020From000Tail j hupper


theorem Row020From000OK (j : Fin 116) (hupper : 20 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 20).val] = some F ∧
      decodeFlag root block.flags[(Row020From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row020From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row020From000Check j hupper)



/-- The pattern keys and flag relabelings for row 021 starting at column 000. -/
noncomputable def Row021From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;v03862 v04866;v04142 v05703;v04196 v05771;v04196 v05764;v04166 v0575\
      0;v04189 v05757;v04166 v05709;v00917;v04008 v05548;v00979;v04040 v05569;v00917;v03983 v0\
      5499;v00964;v04033 v05555;v04047 v05562;v04576 v06672;v04611 v06738;v04618 v06726;v0457\
      5 v06671;v04605 v06719;v04617 v06725;v04165 v05749;v04195 v05768;v04141 v05700;v04188 v0\
      5754;v04164 v05708;v04194 v05761;v04656 v06872;v04682 v06938;v04682 v06926;v04655 v06871\
      \x3bv04676 v06919;v04655 v06827;v04681 v06925;v00915;v04799 v07230;v00976;v04831 v07272;\
      v00911;v04798 v07229;v00962;v04767 v07254;v04825 v07266;v05516 v07727;v05635 v07819;v056\
      28 v07798;v05593 v07759;v05558 v07791;v05642 v07812;v04872 v07340;v04892 v07382;v04870 v\
      07339;v04871 v07364;v04871 v07311;v04893 v07376;v05717 v07927;v05795 v08019;v05788 v0799\
      8;v05756 v07959;v05757 v07991;v05716 v07889;v05794 v08012;v05590 v07758;v05632 v07818;v0\
      5513 v07726;v05555 v07790;v05625 v07797;v05639 v07811;v06679 v08082;v06763 v08130;v0675\
      1 v08098;v06678 v08081;v06719 v08115;v06750 v08097;v06757 v08125;v05755 v07958;v05792 v0\
      8018;v05714 v07926;v05754 v07990;v05715 v07888;v05787 v07997;v05793 v08011;v06879 v08172\
      \x3bv06963 v08220;v06951 v08188;v06878 v08171;v06919 v08205;v06833 v08150;v06950 v08187;\
      v06957 v08215;v00914;v00975;v00910;v00961"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v03862/EN.Certificate.RowMoves326337.m166 v04866/EN.Certificate.RowM\
      oves326337.m205;v04142/EN.Certificate.RowMoves326337.m167 v05703/EN.Certificate.RowMoves\
      326337.m141;v04196/EN.Certificate.RowMoves326337.m167 v05771/EN.Certificate.RowMoves3263\
      37.m141;v04196/EN.Certificate.RowMoves326337.m168 v05764/EN.Certificate.RowMoves326337.m\
      141;v04166/EN.Certificate.RowMoves326337.m167 v05750/EN.Certificate.RowMoves326337.m142;\
      v04189/EN.Certificate.RowMoves326337.m110 v05757/EN.Certificate.RowMoves326337.m141;v041\
      66/EN.Certificate.RowMoves326337.m168 v05709/EN.Certificate.RowMoves326337.m142;v00917/E\
      N.Certificate.RowMoves326337.m5;v04008/EN.Certificate.RowMoves326337.m172 v05548/EN.Cert\
      ificate.RowMoves326337.m143;v00979/EN.Certificate.RowMoves326337.m5;v04040/EN.Certificat\
      e.RowMoves326337.m172 v05569/EN.Certificate.RowMoves326337.m143;v00917/EN.Certificate.Ro\
      wMoves326337.m7;v03983/EN.Certificate.RowMoves326337.m172 v05499/EN.Certificate.RowMoves\
      326337.m143;v00964/EN.Certificate.RowMoves326337.m4;v04033/EN.Certificate.RowMoves326337\
      .m113 v05555/EN.Certificate.RowMoves326337.m143;v04047/EN.Certificate.RowMoves326337.m17\
      2 v05562/EN.Certificate.RowMoves326337.m143;v04576/EN.Certificate.RowMoves326337.m174 v0\
      6672/EN.Certificate.RowMoves326337.m144;v04611/EN.Certificate.RowMoves326337.m175 v06738\
      /EN.Certificate.RowMoves326337.m145;v04618/EN.Certificate.RowMoves326337.m174 v06726/EN.\
      Certificate.RowMoves326337.m144;v04575/EN.Certificate.RowMoves326337.m175 v06671/EN.Cert\
      ificate.RowMoves326337.m145;v04605/EN.Certificate.RowMoves326337.m115 v06719/EN.Certific\
      ate.RowMoves326337.m145;v04617/EN.Certificate.RowMoves326337.m175 v06725/EN.Certificate.\
      RowMoves326337.m145;v04165/EN.Certificate.RowMoves326337.m177 v05749/EN.Certificate.RowM\
      oves326337.m147;v04195/EN.Certificate.RowMoves326337.m177 v05768/EN.Certificate.RowMoves\
      326337.m147;v04141/EN.Certificate.RowMoves326337.m178 v05700/EN.Certificate.RowMoves3263\
      37.m147;v04188/EN.Certificate.RowMoves326337.m117 v05754/EN.Certificate.RowMoves326337.m\
      147;v04164/EN.Certificate.RowMoves326337.m178 v05708/EN.Certificate.RowMoves326337.m146;\
      v04194/EN.Certificate.RowMoves326337.m178 v05761/EN.Certificate.RowMoves326337.m147;v046\
      56/EN.Certificate.RowMoves326337.m181 v06872/EN.Certificate.RowMoves326337.m148;v04682/E\
      N.Certificate.RowMoves326337.m182 v06938/EN.Certificate.RowMoves326337.m149;v04682/EN.Ce\
      rtificate.RowMoves326337.m183 v06926/EN.Certificate.RowMoves326337.m148;v04655/EN.Certif\
      icate.RowMoves326337.m185 v06871/EN.Certificate.RowMoves326337.m149;v04676/EN.Certificat\
      e.RowMoves326337.m186 v06919/EN.Certificate.RowMoves326337.m149;v04655/EN.Certificate.Ro\
      wMoves326337.m187 v06827/EN.Certificate.RowMoves326337.m149;v04681/EN.Certificate.RowMov\
      es326337.m187 v06925/EN.Certificate.RowMoves326337.m149;v00915/EN.Certificate.RowMoves32\
      6337.m5;v04799/EN.Certificate.RowMoves326337.m122 v07230/EN.Certificate.RowMoves326337.m\
      218;v00976/EN.Certificate.RowMoves326337.m7;v04831/EN.Certificate.RowMoves326337.m123 v0\
      7272/EN.Certificate.RowMoves326337.m219;v00911/EN.Certificate.RowMoves326337.m7;v04798/E\
      N.Certificate.RowMoves326337.m123 v07229/EN.Certificate.RowMoves326337.m219;v00962/EN.Ce\
      rtificate.RowMoves326337.m7;v04767/EN.Certificate.RowMoves326337.m123 v07254/EN.Certific\
      ate.RowMoves326337.m151;v04825/EN.Certificate.RowMoves326337.m123 v07266/EN.Certificate.\
      RowMoves326337.m219;v05516/EN.Certificate.RowMoves326337.m124 v07727/EN.Certificate.RowM\
      oves326337.m221;v05635/EN.Certificate.RowMoves326337.m124 v07819/EN.Certificate.RowMoves\
      326337.m221;v05628/EN.Certificate.RowMoves326337.m124 v07798/EN.Certificate.RowMoves3263\
      37.m221;v05593/EN.Certificate.RowMoves326337.m124 v07759/EN.Certificate.RowMoves326337.m\
      221;v05558/EN.Certificate.RowMoves326337.m124 v07791/EN.Certificate.RowMoves326337.m152;\
      v05642/EN.Certificate.RowMoves326337.m124 v07812/EN.Certificate.RowMoves326337.m221;v048\
      72/EN.Certificate.RowMoves326337.m125 v07340/EN.Certificate.RowMoves326337.m223;v04892/E\
      N.Certificate.RowMoves326337.m128 v07382/EN.Certificate.RowMoves326337.m224;v04870/EN.Ce\
      rtificate.RowMoves326337.m128 v07339/EN.Certificate.RowMoves326337.m224;v04871/EN.Certif\
      icate.RowMoves326337.m193 v07364/EN.Certificate.RowMoves326337.m154;v04871/EN.Certificat\
      e.RowMoves326337.m194 v07311/EN.Certificate.RowMoves326337.m224;v04893/EN.Certificate.Ro\
      wMoves326337.m193 v07376/EN.Certificate.RowMoves326337.m224;v05717/EN.Certificate.RowMov\
      es326337.m129 v07927/EN.Certificate.RowMoves326337.m227;v05795/EN.Certificate.RowMoves32\
      6337.m129 v08019/EN.Certificate.RowMoves326337.m227;v05788/EN.Certificate.RowMoves326337\
      .m130 v07998/EN.Certificate.RowMoves326337.m227;v05756/EN.Certificate.RowMoves326337.m13\
      0 v07959/EN.Certificate.RowMoves326337.m227;v05757/EN.Certificate.RowMoves326337.m129 v0\
      7991/EN.Certificate.RowMoves326337.m155;v05716/EN.Certificate.RowMoves326337.m130 v07889\
      /EN.Certificate.RowMoves326337.m227;v05794/EN.Certificate.RowMoves326337.m130 v08012/EN.\
      Certificate.RowMoves326337.m227;v05590/EN.Certificate.RowMoves326337.m131 v07758/EN.Cert\
      ificate.RowMoves326337.m230;v05632/EN.Certificate.RowMoves326337.m131 v07818/EN.Certific\
      ate.RowMoves326337.m230;v05513/EN.Certificate.RowMoves326337.m131 v07726/EN.Certificate.\
      RowMoves326337.m230;v05555/EN.Certificate.RowMoves326337.m131 v07790/EN.Certificate.RowM\
      oves326337.m156;v05625/EN.Certificate.RowMoves326337.m131 v07797/EN.Certificate.RowMoves\
      326337.m230;v05639/EN.Certificate.RowMoves326337.m131 v07811/EN.Certificate.RowMoves3263\
      37.m230;v06679/EN.Certificate.RowMoves326337.m132 v08082/EN.Certificate.RowMoves326337.m\
      232;v06763/EN.Certificate.RowMoves326337.m133 v08130/EN.Certificate.RowMoves326337.m235;\
      v06751/EN.Certificate.RowMoves326337.m132 v08098/EN.Certificate.RowMoves326337.m234;v066\
      78/EN.Certificate.RowMoves326337.m133 v08081/EN.Certificate.RowMoves326337.m235;v06719/E\
      N.Certificate.RowMoves326337.m133 v08115/EN.Certificate.RowMoves326337.m158;v06750/EN.Ce\
      rtificate.RowMoves326337.m133 v08097/EN.Certificate.RowMoves326337.m236;v06757/EN.Certif\
      icate.RowMoves326337.m133 v08125/EN.Certificate.RowMoves326337.m235;v05755/EN.Certificat\
      e.RowMoves326337.m134 v07958/EN.Certificate.RowMoves326337.m239;v05792/EN.Certificate.Ro\
      wMoves326337.m135 v08018/EN.Certificate.RowMoves326337.m239;v05714/EN.Certificate.RowMov\
      es326337.m135 v07926/EN.Certificate.RowMoves326337.m239;v05754/EN.Certificate.RowMoves32\
      6337.m135 v07990/EN.Certificate.RowMoves326337.m160;v05715/EN.Certificate.RowMoves326337\
      .m134 v07888/EN.Certificate.RowMoves326337.m239;v05787/EN.Certificate.RowMoves326337.m13\
      5 v07997/EN.Certificate.RowMoves326337.m239;v05793/EN.Certificate.RowMoves326337.m134 v0\
      8011/EN.Certificate.RowMoves326337.m239;v06879/EN.Certificate.RowMoves326337.m136 v08172\
      /EN.Certificate.RowMoves326337.m241;v06963/EN.Certificate.RowMoves326337.m137 v08220/EN.\
      Certificate.RowMoves326337.m244;v06951/EN.Certificate.RowMoves326337.m136 v08188/EN.Cert\
      ificate.RowMoves326337.m243;v06878/EN.Certificate.RowMoves326337.m137 v08171/EN.Certific\
      ate.RowMoves326337.m244;v06919/EN.Certificate.RowMoves326337.m137 v08205/EN.Certificate.\
      RowMoves326337.m162;v06833/EN.Certificate.RowMoves326337.m137 v08150/EN.Certificate.RowM\
      oves326337.m244;v06950/EN.Certificate.RowMoves326337.m137 v08187/EN.Certificate.RowMoves\
      326337.m245;v06957/EN.Certificate.RowMoves326337.m137 v08215/EN.Certificate.RowMoves3263\
      37.m244;v00914/EN.Certificate.RowMoves326337.m5;v00975/EN.Certificate.RowMoves326337.m7;\
      v00910/EN.Certificate.RowMoves326337.m7;v00961/EN.Certificate.RowMoves326337.m6"

/-- The block column at an offset from column 000 in row 021. -/
noncomputable def Row021From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 021 from column 000. -/
def Row021From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 21) (Row021From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row021From000Witnesses[j.val]?.getD []) (Row021From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 021 from column 000. -/
abbrev Row021From000Claim (j : Fin 116) : Prop := Row021From000Test j = true

theorem Row021From000Tail : ∀ j : Fin 95, Row021From000Claim (indexAfter (n := 116) 21 j) := by
  exact RowCheck326337.sound (fun j : Fin 95 => Row021From000Test (indexAfter (n := 116) 21 j))
    (by checked_rfl)

theorem Row021From000Check : ∀ j : Fin 116, 21 ≤ j.val + 0 → Row021From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 21) Row021From000Tail j hupper


theorem Row021From000OK (j : Fin 116) (hupper : 21 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 21).val] = some F ∧
      decodeFlag root block.flags[(Row021From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row021From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row021From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows016From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block327.Rows016From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v04375 v06815;v04392 v06847;v04392 v06841;v04381 v06828;v04386 v068\
      34;v04381 v06822;v01455;v05266 v08395;v01512;v05287 v08407;v01475;v05224 v08353;v01492;v\
      05280 v08401;v05294 v08414;v06408 v09182;v06436 v09208;v06443 v09201;v06415 v09189;v0642\
      9 v09195;v06457 v09215;v05691 v08482;v05724 v08505;v05696 v08492;v05717 v08498;v05703 v0\
      8487;v05738 v08512;v06815 v09362;v06841 v09393;v06841 v09386;v06822 v09374;v06834 v09380\
      \x3bv06822 v09367;v06853 v09400;v01454;v07101 v09804;v01510;v07121 v09839;v01473;v07114 \
      v09825;v01491;v07107 v09818;v07127 v09853;v07630 v10416;v07643 v10458;v07636 v10444;v076\
      42 v10437;v07635 v10430;v07647 v10472;v07300 v10056;v07318 v10096;v07312 v10082;v07306 v\
      10075;v07306 v10061;v07323 v10110;v07871 v10731;v07903 v10778;v07896 v10764;v07890 v1075\
      7;v07883 v10750;v07877 v10736;v07909 v10792;v09804 v11079;v09832 v11112;v09811 v11086;v0\
      9818 v11092;v09846 v11099;v09853 v11105;v10416 v11484;v10451 v11522;v10444 v11503;v1042\
      3 v11491;v10430 v11497;v10465 v11509;v10472 v11515;v10056 v11304;v10089 v11337;v10068 v1\
      1311;v10075 v11317;v10061 v11265;v10103 v11324;v10110 v11330;v10731 v11639;v10771 v11677\
      \x3bv10764 v11658;v10743 v11646;v10750 v11652;v10736 v11614;v10785 v11664;v10792 v11670;\
      v01453;v01509;v01472;v01490"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v04375/EN.Certificate.RowMoves326337.m169 v06815/EN.Certificate.RowMoves\
    326337.m208;v04392/EN.Certificate.RowMoves326337.m169 v06847/EN.Certificate.RowMoves326337.m20\
    8;v04392/EN.Certificate.RowMoves326337.m171 v06841/EN.Certificate.RowMoves326337.m209;v04381/E\
    N.Certificate.RowMoves326337.m169 v06828/EN.Certificate.RowMoves326337.m208;v04386/EN.Certific\
    ate.RowMoves326337.m169 v06834/EN.Certificate.RowMoves326337.m208;v04381/EN.Certificate.RowMov\
    es326337.m171 v06822/EN.Certificate.RowMoves326337.m209;v01455/EN.Certificate.RowMoves326337.m\
    9;v05266/EN.Certificate.RowMoves326337.m173 v08395/EN.Certificate.RowMoves326337.m210;v01512/E\
    N.Certificate.RowMoves326337.m8;v05287/EN.Certificate.RowMoves326337.m173 v08407/EN.Certificat\
    e.RowMoves326337.m210;v01475/EN.Certificate.RowMoves326337.m8;v05224/EN.Certificate.RowMoves32\
    6337.m173 v08353/EN.Certificate.RowMoves326337.m210;v01492/EN.Certificate.RowMoves326337.m9;v0\
    5280/EN.Certificate.RowMoves326337.m173 v08401/EN.Certificate.RowMoves326337.m210;v05294/EN.Ce\
    rtificate.RowMoves326337.m173 v08414/EN.Certificate.RowMoves326337.m210;v06408/EN.Certificate.\
    RowMoves326337.m176 v09182/EN.Certificate.RowMoves326337.m211;v06436/EN.Certificate.RowMoves32\
    6337.m176 v09208/EN.Certificate.RowMoves326337.m211;v06443/EN.Certificate.RowMoves326337.m176 \
    v09201/EN.Certificate.RowMoves326337.m211;v06415/EN.Certificate.RowMoves326337.m176 v09189/EN.\
    Certificate.RowMoves326337.m211;v06429/EN.Certificate.RowMoves326337.m176 v09195/EN.Certificat\
    e.RowMoves326337.m211;v06457/EN.Certificate.RowMoves326337.m176 v09215/EN.Certificate.RowMoves\
    326337.m211;v05691/EN.Certificate.RowMoves326337.m179 v08482/EN.Certificate.RowMoves326337.m21\
    2;v05724/EN.Certificate.RowMoves326337.m179 v08505/EN.Certificate.RowMoves326337.m212;v05696/E\
    N.Certificate.RowMoves326337.m180 v08492/EN.Certificate.RowMoves326337.m214;v05717/EN.Certific\
    ate.RowMoves326337.m179 v08498/EN.Certificate.RowMoves326337.m212;v05703/EN.Certificate.RowMov\
    es326337.m179 v08487/EN.Certificate.RowMoves326337.m213;v05738/EN.Certificate.RowMoves326337.m\
    179 v08512/EN.Certificate.RowMoves326337.m212;v06815/EN.Certificate.RowMoves326337.m188 v09362\
    /EN.Certificate.RowMoves326337.m216;v06841/EN.Certificate.RowMoves326337.m188 v09393/EN.Certif\
    icate.RowMoves326337.m216;v06841/EN.Certificate.RowMoves326337.m189 v09386/EN.Certificate.RowM\
    oves326337.m216;v06822/EN.Certificate.RowMoves326337.m188 v09374/EN.Certificate.RowMoves326337\
    .m216;v06834/EN.Certificate.RowMoves326337.m188 v09380/EN.Certificate.RowMoves326337.m216;v068\
    22/EN.Certificate.RowMoves326337.m189 v09367/EN.Certificate.RowMoves326337.m217;v06853/EN.Cert\
    ificate.RowMoves326337.m188 v09400/EN.Certificate.RowMoves326337.m216;v01454/EN.Certificate.Ro\
    wMoves326337.m8;v07101/EN.Certificate.RowMoves326337.m190 v09804/EN.Certificate.RowMoves326337\
    .m220;v01510/EN.Certificate.RowMoves326337.m8;v07121/EN.Certificate.RowMoves326337.m190 v09839\
    /EN.Certificate.RowMoves326337.m220;v01473/EN.Certificate.RowMoves326337.m8;v07114/EN.Certific\
    ate.RowMoves326337.m190 v09825/EN.Certificate.RowMoves326337.m220;v01491/EN.Certificate.RowMov\
    es326337.m8;v07107/EN.Certificate.RowMoves326337.m190 v09818/EN.Certificate.RowMoves326337.m22\
    0;v07127/EN.Certificate.RowMoves326337.m190 v09853/EN.Certificate.RowMoves326337.m220;v07630/E\
    N.Certificate.RowMoves326337.m192 v10416/EN.Certificate.RowMoves326337.m222;v07643/EN.Certific\
    ate.RowMoves326337.m191 v10458/EN.Certificate.RowMoves326337.m222;v07636/EN.Certificate.RowMov\
    es326337.m191 v10444/EN.Certificate.RowMoves326337.m222;v07642/EN.Certificate.RowMoves326337.m\
    192 v10437/EN.Certificate.RowMoves326337.m222;v07635/EN.Certificate.RowMoves326337.m192 v10430\
    /EN.Certificate.RowMoves326337.m222;v07647/EN.Certificate.RowMoves326337.m192 v10472/EN.Certif\
    icate.RowMoves326337.m222;v07300/EN.Certificate.RowMoves326337.m196 v10056/EN.Certificate.RowM\
    oves326337.m225;v07318/EN.Certificate.RowMoves326337.m196 v10096/EN.Certificate.RowMoves326337\
    .m225;v07312/EN.Certificate.RowMoves326337.m196 v10082/EN.Certificate.RowMoves326337.m225;v073\
    06/EN.Certificate.RowMoves326337.m196 v10075/EN.Certificate.RowMoves326337.m225;v07306/EN.Cert\
    ificate.RowMoves326337.m197 v10061/EN.Certificate.RowMoves326337.m226;v07323/EN.Certificate.Ro\
    wMoves326337.m196 v10110/EN.Certificate.RowMoves326337.m225;v07871/EN.Certificate.RowMoves3263\
    37.m198 v10731/EN.Certificate.RowMoves326337.m228;v07903/EN.Certificate.RowMoves326337.m198 v1\
    0778/EN.Certificate.RowMoves326337.m228;v07896/EN.Certificate.RowMoves326337.m198 v10764/EN.Ce\
    rtificate.RowMoves326337.m228;v07890/EN.Certificate.RowMoves326337.m198 v10757/EN.Certificate.\
    RowMoves326337.m228;v07883/EN.Certificate.RowMoves326337.m198 v10750/EN.Certificate.RowMoves32\
    6337.m228;v07877/EN.Certificate.RowMoves326337.m198 v10736/EN.Certificate.RowMoves326337.m229;\
    v07909/EN.Certificate.RowMoves326337.m198 v10792/EN.Certificate.RowMoves326337.m228;v09804/EN.\
    Certificate.RowMoves326337.m199 v11079/EN.Certificate.RowMoves326337.m231;v09832/EN.Certificat\
    e.RowMoves326337.m199 v11112/EN.Certificate.RowMoves326337.m231;v09811/EN.Certificate.RowMoves\
    326337.m199 v11086/EN.Certificate.RowMoves326337.m231;v09818/EN.Certificate.RowMoves326337.m19\
    9 v11092/EN.Certificate.RowMoves326337.m231;v09846/EN.Certificate.RowMoves326337.m199 v11099/E\
    N.Certificate.RowMoves326337.m231;v09853/EN.Certificate.RowMoves326337.m199 v11105/EN.Certific\
    ate.RowMoves326337.m231;v10416/EN.Certificate.RowMoves326337.m200 v11484/EN.Certificate.RowMov\
    es326337.m237;v10451/EN.Certificate.RowMoves326337.m200 v11522/EN.Certificate.RowMoves326337.m\
    237;v10444/EN.Certificate.RowMoves326337.m200 v11503/EN.Certificate.RowMoves326337.m237;v10423\
    /EN.Certificate.RowMoves326337.m200 v11491/EN.Certificate.RowMoves326337.m237;v10430/EN.Certif\
    icate.RowMoves326337.m200 v11497/EN.Certificate.RowMoves326337.m237;v10465/EN.Certificate.RowM\
    oves326337.m200 v11509/EN.Certificate.RowMoves326337.m237;v10472/EN.Certificate.RowMoves326337\
    .m200 v11515/EN.Certificate.RowMoves326337.m237;v10056/EN.Certificate.RowMoves326337.m201 v113\
    04/EN.Certificate.RowMoves326337.m240;v10089/EN.Certificate.RowMoves326337.m201 v11337/EN.Cert\
    ificate.RowMoves326337.m240;v10068/EN.Certificate.RowMoves326337.m201 v11311/EN.Certificate.Ro\
    wMoves326337.m240;v10075/EN.Certificate.RowMoves326337.m201 v11317/EN.Certificate.RowMoves3263\
    37.m240;v10061/EN.Certificate.RowMoves326337.m202 v11265/EN.Certificate.RowMoves326337.m240;v1\
    0103/EN.Certificate.RowMoves326337.m201 v11324/EN.Certificate.RowMoves326337.m240;v10110/EN.Ce\
    rtificate.RowMoves326337.m201 v11330/EN.Certificate.RowMoves326337.m240;v10731/EN.Certificate.\
    RowMoves326337.m203 v11639/EN.Certificate.RowMoves326337.m246;v10771/EN.Certificate.RowMoves32\
    6337.m203 v11677/EN.Certificate.RowMoves326337.m246;v10764/EN.Certificate.RowMoves326337.m203 \
    v11658/EN.Certificate.RowMoves326337.m246;v10743/EN.Certificate.RowMoves326337.m203 v11646/EN.\
    Certificate.RowMoves326337.m246;v10750/EN.Certificate.RowMoves326337.m203 v11652/EN.Certificat\
    e.RowMoves326337.m246;v10736/EN.Certificate.RowMoves326337.m204 v11614/EN.Certificate.RowMoves\
    326337.m246;v10785/EN.Certificate.RowMoves326337.m203 v11664/EN.Certificate.RowMoves326337.m24\
    6;v10792/EN.Certificate.RowMoves326337.m203 v11670/EN.Certificate.RowMoves326337.m246;v01453/E\
    N.Certificate.RowMoves326337.m8;v01509/EN.Certificate.RowMoves326337.m8;v01472/EN.Certificate.\
    RowMoves326337.m8;v01490/EN.Certificate.RowMoves326337.m8"

/-- The block column at an offset from column 000 in row 022. -/
noncomputable def Row022From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 022 from column 000. -/
def Row022From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 22) (Row022From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row022From000Witnesses[j.val]?.getD []) (Row022From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 022 from column 000. -/
abbrev Row022From000Claim (j : Fin 116) : Prop := Row022From000Test j = true

theorem Row022From000Tail : ∀ j : Fin 94, Row022From000Claim (indexAfter (n := 116) 22 j) := by
  exact RowCheck326337.sound (fun j : Fin 94 => Row022From000Test (indexAfter (n := 116) 22 j))
    (by checked_rfl)

theorem Row022From000Check : ∀ j : Fin 116, 22 ≤ j.val + 0 → Row022From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 22) Row022From000Tail j hupper


theorem Row022From000OK (j : Fin 116) (hupper : 22 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 22).val] = some F ∧
      decodeFlag root block.flags[(Row022From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row022From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row022From000Check j hupper)



/-- The pattern keys and flag relabelings for row 023 starting at column 000. -/
noncomputable def Row023From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;v04440 v06997;v04446 v06984;v04416 v06933;v04434 v06958;v04423 v06901;v\
    01512;v05287 v08407;v01670;v05371 v08441;v01591;v05245 v08367;v01649;v05350 v08427;v05378 v084\
    48;v06436 v09208;v06590 v09323;v06597 v09309;v06485 v09249;v06562 v09289;v06611 v09336;v05724 \
    v08505;v05800 v08526;v05723 v08503;v05788 v08521;v05764 v08511;v05806 v08530;v06841 v09393;v06\
    971 v09473;v06977 v09466;v06887 v09430;v06952 v09454;v06894 v09399;v06991 v09485;v01510;v0712\
    1 v09839;v01668;v07194 v10014;v01589;v07173 v09965;v01647;v07147 v09930;v07207 v10028;v07643 v\
    10458;v07684 v10689;v07660 v10640;v07695 v10605;v07670 v10563;v07706 v10703;v07318 v10096;v073\
    89 v10209;v07371 v10175;v07348 v10162;v07348 v10109;v07400 v10214;v07903 v10778;v08046 v10922;\
    v08033 v10889;v08006 v10869;v07973 v10856;v07941 v10791;v08059 v10927;v09832 v11112;v09986 v11\
    247;v09881 v11160;v09923 v11193;v10000 v11220;v10007 v11240;v10451 v11522;v10661 v11599;v1063\
    3 v11522;v10507 v11567;v10556 v11592;v10675 v11567;v10682 v11592;v10089 v11337;v10183 v11472;v\
    10129 v11385;v10155 v11418;v10102 v11298;v10195 v11445;v10202 v11465;v10771 v11677;v10896 v117\
    54;v10882 v11677;v10816 v11722;v10849 v11747;v10784 v11634;v10908 v11722;v10915 v11747;v01509;\
    v01667;v01588;v01646"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v04440/EN.Certificate.RowMoves326337.m169 v06997/EN.Certificate.RowMove\
    s326337.m208;v04446/EN.Certificate.RowMoves326337.m170 v06984/EN.Certificate.RowMoves326337.m2\
    09;v04416/EN.Certificate.RowMoves326337.m169 v06933/EN.Certificate.RowMoves326337.m208;v04434/\
    EN.Certificate.RowMoves326337.m169 v06958/EN.Certificate.RowMoves326337.m208;v04423/EN.Certifi\
    cate.RowMoves326337.m171 v06901/EN.Certificate.RowMoves326337.m209;v01512/EN.Certificate.RowMo\
    ves326337.m8;v05287/EN.Certificate.RowMoves326337.m173 v08407/EN.Certificate.RowMoves326337.m2\
    10;v01670/EN.Certificate.RowMoves326337.m8;v05371/EN.Certificate.RowMoves326337.m173 v08441/EN\
    .Certificate.RowMoves326337.m210;v01591/EN.Certificate.RowMoves326337.m8;v05245/EN.Certificate\
    .RowMoves326337.m173 v08367/EN.Certificate.RowMoves326337.m210;v01649/EN.Certificate.RowMoves3\
    26337.m8;v05350/EN.Certificate.RowMoves326337.m173 v08427/EN.Certificate.RowMoves326337.m210;v\
    05378/EN.Certificate.RowMoves326337.m173 v08448/EN.Certificate.RowMoves326337.m210;v06436/EN.C\
    ertificate.RowMoves326337.m176 v09208/EN.Certificate.RowMoves326337.m211;v06590/EN.Certificate\
    .RowMoves326337.m176 v09323/EN.Certificate.RowMoves326337.m211;v06597/EN.Certificate.RowMoves3\
    26337.m176 v09309/EN.Certificate.RowMoves326337.m211;v06485/EN.Certificate.RowMoves326337.m17\
    6 v09249/EN.Certificate.RowMoves326337.m211;v06562/EN.Certificate.RowMoves326337.m176 v09289/E\
    N.Certificate.RowMoves326337.m211;v06611/EN.Certificate.RowMoves326337.m176 v09336/EN.Certific\
    ate.RowMoves326337.m211;v05724/EN.Certificate.RowMoves326337.m179 v08505/EN.Certificate.RowMov\
    es326337.m212;v05800/EN.Certificate.RowMoves326337.m180 v08526/EN.Certificate.RowMoves326337.m\
    214;v05723/EN.Certificate.RowMoves326337.m180 v08503/EN.Certificate.RowMoves326337.m214;v05788\
    /EN.Certificate.RowMoves326337.m180 v08521/EN.Certificate.RowMoves326337.m214;v05764/EN.Certif\
    icate.RowMoves326337.m179 v08511/EN.Certificate.RowMoves326337.m213;v05806/EN.Certificate.RowM\
    oves326337.m180 v08530/EN.Certificate.RowMoves326337.m215;v06841/EN.Certificate.RowMoves326337\
    .m188 v09393/EN.Certificate.RowMoves326337.m216;v06971/EN.Certificate.RowMoves326337.m188 v094\
    73/EN.Certificate.RowMoves326337.m216;v06977/EN.Certificate.RowMoves326337.m188 v09466/EN.Cert\
    ificate.RowMoves326337.m216;v06887/EN.Certificate.RowMoves326337.m188 v09430/EN.Certificate.Ro\
    wMoves326337.m216;v06952/EN.Certificate.RowMoves326337.m188 v09454/EN.Certificate.RowMoves3263\
    37.m216;v06894/EN.Certificate.RowMoves326337.m189 v09399/EN.Certificate.RowMoves326337.m217;v0\
    6991/EN.Certificate.RowMoves326337.m188 v09485/EN.Certificate.RowMoves326337.m217;v01510/EN.Ce\
    rtificate.RowMoves326337.m8;v07121/EN.Certificate.RowMoves326337.m190 v09839/EN.Certificate.Ro\
    wMoves326337.m220;v01668/EN.Certificate.RowMoves326337.m8;v07194/EN.Certificate.RowMoves326337\
    .m190 v10014/EN.Certificate.RowMoves326337.m220;v01589/EN.Certificate.RowMoves326337.m8;v07173\
    /EN.Certificate.RowMoves326337.m190 v09965/EN.Certificate.RowMoves326337.m220;v01647/EN.Certif\
    icate.RowMoves326337.m8;v07147/EN.Certificate.RowMoves326337.m190 v09930/EN.Certificate.RowMov\
    es326337.m220;v07207/EN.Certificate.RowMoves326337.m190 v10028/EN.Certificate.RowMoves326337.m\
    220;v07643/EN.Certificate.RowMoves326337.m191 v10458/EN.Certificate.RowMoves326337.m222;v07684\
    /EN.Certificate.RowMoves326337.m191 v10689/EN.Certificate.RowMoves326337.m222;v07660/EN.Certif\
    icate.RowMoves326337.m191 v10640/EN.Certificate.RowMoves326337.m222;v07695/EN.Certificate.RowM\
    oves326337.m192 v10605/EN.Certificate.RowMoves326337.m222;v07670/EN.Certificate.RowMoves326337\
    .m192 v10563/EN.Certificate.RowMoves326337.m222;v07706/EN.Certificate.RowMoves326337.m191 v107\
    03/EN.Certificate.RowMoves326337.m222;v07318/EN.Certificate.RowMoves326337.m196 v10096/EN.Cert\
    ificate.RowMoves326337.m225;v07389/EN.Certificate.RowMoves326337.m196 v10209/EN.Certificate.Ro\
    wMoves326337.m225;v07371/EN.Certificate.RowMoves326337.m196 v10175/EN.Certificate.RowMoves3263\
    37.m226;v07348/EN.Certificate.RowMoves326337.m196 v10162/EN.Certificate.RowMoves326337.m225;v0\
    7348/EN.Certificate.RowMoves326337.m197 v10109/EN.Certificate.RowMoves326337.m226;v07400/EN.Ce\
    rtificate.RowMoves326337.m196 v10214/EN.Certificate.RowMoves326337.m226;v07903/EN.Certificate.\
    RowMoves326337.m198 v10778/EN.Certificate.RowMoves326337.m228;v08046/EN.Certificate.RowMoves32\
    6337.m198 v10922/EN.Certificate.RowMoves326337.m228;v08033/EN.Certificate.RowMoves326337.m198 \
    v10889/EN.Certificate.RowMoves326337.m228;v08006/EN.Certificate.RowMoves326337.m198 v10869/EN.\
    Certificate.RowMoves326337.m229;v07973/EN.Certificate.RowMoves326337.m198 v10856/EN.Certificat\
    e.RowMoves326337.m228;v07941/EN.Certificate.RowMoves326337.m198 v10791/EN.Certificate.RowMoves\
    326337.m229;v08059/EN.Certificate.RowMoves326337.m198 v10927/EN.Certificate.RowMoves326337.m22\
    9;v09832/EN.Certificate.RowMoves326337.m199 v11112/EN.Certificate.RowMoves326337.m231;v09986/E\
    N.Certificate.RowMoves326337.m199 v11247/EN.Certificate.RowMoves326337.m231;v09881/EN.Certific\
    ate.RowMoves326337.m199 v11160/EN.Certificate.RowMoves326337.m231;v09923/EN.Certificate.RowMov\
    es326337.m199 v11193/EN.Certificate.RowMoves326337.m231;v10000/EN.Certificate.RowMoves326337.m\
    199 v11220/EN.Certificate.RowMoves326337.m231;v10007/EN.Certificate.RowMoves326337.m199 v11240\
    /EN.Certificate.RowMoves326337.m231;v10451/EN.Certificate.RowMoves326337.m200 v11522/EN.Certif\
    icate.RowMoves326337.m237;v10661/EN.Certificate.RowMoves326337.m200 v11599/EN.Certificate.RowM\
    oves326337.m237;v10633/EN.Certificate.RowMoves326337.m200 v11522/EN.Certificate.RowMoves326337\
    .m238;v10507/EN.Certificate.RowMoves326337.m200 v11567/EN.Certificate.RowMoves326337.m237;v105\
    56/EN.Certificate.RowMoves326337.m200 v11592/EN.Certificate.RowMoves326337.m237;v10675/EN.Cert\
    ificate.RowMoves326337.m200 v11567/EN.Certificate.RowMoves326337.m238;v10682/EN.Certificate.Ro\
    wMoves326337.m200 v11592/EN.Certificate.RowMoves326337.m238;v10089/EN.Certificate.RowMoves3263\
    37.m201 v11337/EN.Certificate.RowMoves326337.m240;v10183/EN.Certificate.RowMoves326337.m201 v1\
    1472/EN.Certificate.RowMoves326337.m240;v10129/EN.Certificate.RowMoves326337.m201 v11385/EN.Ce\
    rtificate.RowMoves326337.m240;v10155/EN.Certificate.RowMoves326337.m201 v11418/EN.Certificate.\
    RowMoves326337.m240;v10102/EN.Certificate.RowMoves326337.m202 v11298/EN.Certificate.RowMoves32\
    6337.m240;v10195/EN.Certificate.RowMoves326337.m202 v11445/EN.Certificate.RowMoves326337.m240;\
    v10202/EN.Certificate.RowMoves326337.m201 v11465/EN.Certificate.RowMoves326337.m240;v10771/EN.\
    Certificate.RowMoves326337.m203 v11677/EN.Certificate.RowMoves326337.m246;v10896/EN.Certificat\
    e.RowMoves326337.m203 v11754/EN.Certificate.RowMoves326337.m246;v10882/EN.Certificate.RowMoves\
    326337.m203 v11677/EN.Certificate.RowMoves326337.m247;v10816/EN.Certificate.RowMoves326337.m20\
    3 v11722/EN.Certificate.RowMoves326337.m246;v10849/EN.Certificate.RowMoves326337.m203 v11747/E\
    N.Certificate.RowMoves326337.m246;v10784/EN.Certificate.RowMoves326337.m204 v11634/EN.Certific\
    ate.RowMoves326337.m246;v10908/EN.Certificate.RowMoves326337.m204 v11722/EN.Certificate.RowMov\
    es326337.m247;v10915/EN.Certificate.RowMoves326337.m203 v11747/EN.Certificate.RowMoves326337.m\
    247;v01509/EN.Certificate.RowMoves326337.m8;v01667/EN.Certificate.RowMoves326337.m8;v01588/EN.\
    Certificate.RowMoves326337.m8;v01646/EN.Certificate.RowMoves326337.m8"

/-- The block column at an offset from column 000 in row 023. -/
noncomputable def Row023From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 023 from column 000. -/
def Row023From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 23) (Row023From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row023From000Witnesses[j.val]?.getD []) (Row023From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 023 from column 000. -/
abbrev Row023From000Claim (j : Fin 116) : Prop := Row023From000Test j = true

theorem Row023From000Tail : ∀ j : Fin 93, Row023From000Claim (indexAfter (n := 116) 23 j) := by
  exact RowCheck326337.sound (fun j : Fin 93 => Row023From000Test (indexAfter (n := 116) 23 j))
    (by checked_rfl)

theorem Row023From000Check : ∀ j : Fin 116, 23 ≤ j.val + 0 → Row023From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 23) Row023From000Tail j hupper


theorem Row023From000OK (j : Fin 116) (hupper : 23 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 23).val] = some F ∧
      decodeFlag root block.flags[(Row023From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row023From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row023From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows016From000

end
