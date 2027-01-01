/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P000
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P002
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block004.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007095
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block016Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock017.B0004

/-! Check a group of gluing witnesses for block 017. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block017.Rows008From000

open EN.Certificate.ReplayGluingRows.Block017



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v01446 v02276;v01483 v02308;v01462 v02292;v01499 v02324;v00270;v01954 v02717;v0032\
    9;v01864 v02641;v01917 v02751;v02420 v02924;v02436 v02945;v02436 v02819;v02477 v02979;v02552 v\
    03089;v02565 v03126;v02565 v03147;v02607 v03176;v02785 v03335;v02819 v03372;v02806 v03286;v028\
    61 v03393;v02903 v03422;v01477 v02303;v04132 v04647 v05705 v06862;v04138 v04652 v05698 v06868;\
    v01514 v02339;v04144 v04658 v05726 v06903;v00285;v01114 v02038;v03967 v05213 v05213 v07497;v00\
    344;v01151 v02075;v03992 v05248 v05248 v07522;v01156 v02117;v03979 v05227 v05234 v07503;v0145\
    3 v02283;v04255 v05884 v06403 v08908;v01490 v02315;v04266 v05895 v06424 v08928;v01472 v02298;v\
    04259 v05888 v06417 v08921;v01509 v02334;v04259 v05888 v06445 v08942;v04266 v05895 v06438 v089\
    49;v00290;v01964 v02732"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v01446/m128 v02276/m161;v01483/m128 v02308/m161;v01462/m129 v02292/m162;v01499/m12\
    9 v02324/m162;v00270/m10;v01954/m132 v02717/m173;v00329/m10;v01864/m132 v02641/m173;v01917/m13\
    2 v02751/m173;v02420/m136 v02924/m177;v02436/m138 v02945/m178;v02436/m137 v02819/m177;v02477/m\
    136 v02979/m177;v02552/m145 v03089/m181;v02565/m145 v03126/m181;v02565/m146 v03147/m181;v02607\
    /m145 v03176/m181;v02785/m149 v03335/m186;v02819/m149 v03372/m186;v02806/m149 v03286/m186;v028\
    61/m149 v03393/m186;v02903/m149 v03422/m186;v01477/m129 v02303/m162;v04132/m775 v04647/m788 v0\
    5705/m226 v06862/m235;v04138/m776 v04652/m789 v05698/m226 v06868/m235;v01514/m129 v02339/m162;\
    v04144/m775 v04658/m788 v05726/m226 v06903/m235;v00285/m10;v01114/m124 v02038/m157;v03967/m77\
    9 v05213/m795 v05213/m802 v07497/m809;v00344/m10;v01151/m124 v02075/m157;v03992/m779 v05248/m7\
    95 v05248/m802 v07522/m809;v01156/m125 v02117/m157;v03979/m779 v05227/m795 v05234/m802 v07503/\
    m809;v01453/m128 v02283/m161;v04255/m782 v05884/m797 v06403/m805 v08908/m812;v01490/m128 v0231\
    5/m161;v04266/m782 v05895/m797 v06424/m805 v08928/m812;v01472/m129 v02298/m164;v04259/m783 v05\
    888/m798 v06417/m805 v08921/m812;v01509/m129 v02334/m162;v04259/m785 v05888/m800 v06445/m805 v\
    08942/m812;v04266/m784 v05895/m799 v06438/m805 v08949/m812;v00290/m10;v01964/m132 v02732/m173"

/-- The block column at an offset from column 000 in row 012. -/
noncomputable def Row012From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 012 from column 000. -/
def Row012From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 12) (Row012From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row012From000Witnesses[j.val]?.getD []) (Row012From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 012 from column 000. -/
abbrev Row012From000Claim (j : Fin 58) : Prop := Row012From000Test j = true

theorem Row012From000Tail : ∀ j : Fin 46, Row012From000Claim (indexAfter (n := 58) 12 j) := by
  exact RowCheck000325.sound (fun j : Fin 46 => Row012From000Test (indexAfter (n := 58) 12 j))
    (by checked_rfl)

theorem Row012From000Check : ∀ j : Fin 58, 12 ≤ j.val + 0 → Row012From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 12) Row012From000Tail j hupper


theorem Row012From000OK (j : Fin 58) (hupper : 12 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 12).val] = some F ∧
      decodeFlag root block.flags[(Row012From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row012From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row012From000Check j hupper)



/-- The pattern keys and flag relabelings for row 013 starting at column 000. -/
noncomputable def Row013From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;v01620 v02361;v01557 v02308;v01636 v02372;v00329;v01864 v02641;v00399;v0183\
      2 v02620;v01848 v02696;v02436 v02945;v02420 v02924;v02449 v02840;v02461 v03000;v02565 v0\
      3126;v02620 v03218;v02662 v03176;v02696 v03234;v02819 v03372;v02924 v03464;v02840 v03307\
      \x3bv02958 v03422;v03000 v03480;v01572 v02319;v04161 v04652 v05752 v06875;v04186 v04674 \
      v05752 v06916;v01651 v02383;v04191 v04678 v05790 v06960;v00344;v01151 v02075;v03992 v052\
      48 v05248 v07522;v00405;v01248 v02155;v04062 v05388 v05388 v07559;v01266 v02191;v04043 v\
      05325 v05353 v07552;v01490 v02315;v04266 v05895 v06424 v08928;v01627 v02364;v04308 v0594\
      8 v06550 v09002;v01567 v02311;v04285 v05918 v06515 v08976;v01646 v02378;v04301 v05934 v0\
      6571 v09014;v04314 v05954 v06564 v09021;v00349;v01874 v02656"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;v01620/m128 v02361/m161;v01557/m129 v02308/m164;v01636/m129 v02372/m162;v00329/m1\
    0;v01864/m132 v02641/m173;v00399/m10;v01832/m132 v02620/m173;v01848/m132 v02696/m173;v02436/m1\
    38 v02945/m178;v02420/m138 v02924/m178;v02449/m138 v02840/m177;v02461/m138 v03000/m178;v02565/\
    m145 v03126/m181;v02620/m145 v03218/m181;v02662/m145 v03176/m183;v02696/m145 v03234/m181;v0281\
    9/m149 v03372/m186;v02924/m149 v03464/m186;v02840/m150 v03307/m186;v02958/m149 v03422/m188;v03\
    000/m149 v03480/m186;v01572/m129 v02319/m164;v04161/m775 v04652/m790 v05752/m227 v06875/m807;v\
    04186/m203 v04674/m216 v05752/m226 v06916/m235;v01651/m129 v02383/m162;v04191/m775 v04678/m78\
    8 v05790/m226 v06960/m235;v00344/m10;v01151/m124 v02075/m157;v03992/m779 v05248/m795 v05248/m8\
    02 v07522/m809;v00405/m11;v01248/m124 v02155/m158;v04062/m779 v05388/m795 v05388/m802 v07559/m\
    809;v01266/m124 v02191/m157;v04043/m779 v05325/m795 v05353/m802 v07552/m809;v01490/m128 v02315\
    /m161;v04266/m782 v05895/m797 v06424/m805 v08928/m812;v01627/m128 v02364/m165;v04308/m782 v059\
    48/m797 v06550/m805 v09002/m812;v01567/m129 v02311/m165;v04285/m783 v05918/m798 v06515/m805 v0\
    8976/m812;v01646/m129 v02378/m164;v04301/m785 v05934/m800 v06571/m805 v09014/m812;v04314/m782 \
    v05954/m797 v06564/m805 v09021/m812;v00349/m10;v01874/m132 v02656/m173"

/-- The block column at an offset from column 000 in row 013. -/
noncomputable def Row013From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 013 from column 000. -/
def Row013From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 13) (Row013From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row013From000Witnesses[j.val]?.getD []) (Row013From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 013 from column 000. -/
abbrev Row013From000Claim (j : Fin 58) : Prop := Row013From000Test j = true

theorem Row013From000Tail : ∀ j : Fin 45, Row013From000Claim (indexAfter (n := 58) 13 j) := by
  exact RowCheck000325.sound (fun j : Fin 45 => Row013From000Test (indexAfter (n := 58) 13 j))
    (by checked_rfl)

theorem Row013From000Check : ∀ j : Fin 58, 13 ≤ j.val + 0 → Row013From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 13) Row013From000Tail j hupper


theorem Row013From000OK (j : Fin 58) (hupper : 13 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 13).val] = some F ∧
      decodeFlag root block.flags[(Row013From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row013From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row013From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block017.Rows008From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block017.Rows008From000

open EN.Certificate.ReplayGluingRows.Block017



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v01541 v02292;v01599 v02345;v00305;v01975 v02586;v00329;v01864 v02565;v0191\
      7 v02607;v02449 v02840;v02436 v02819;v02436 v02806;v02477 v02903;v02586 v03110;v02641 v0\
      3126;v02675 v03163;v02751 v03176;v02840 v03356;v02945 v03372;v02819 v03286;v02958 v03409\
      \x3bv02979 v03422;v01552 v02303;v04156 v04647 v05698 v06817;v04161 v04652 v05705 v06824;\
      v01614 v02356;v04174 v04664 v05733 v06849;v00311;v01130 v02055;v03986 v05241 v05241 v075\
      10;v00335;v01193 v02071;v04056 v05374 v05374 v07522;v01227 v02134;v04036 v05318 v05346 v\
      07515;v01472 v02298;v04259 v05888 v06410 v08915;v01567 v02311;v04285 v05918 v06473 v0892\
      8;v01548 v02295;v04279 v05912 v06466 v08921;v01609 v02348;v04297 v05930 v06494 v08956;v0\
      4301 v05934 v06487 v08963;v00318;v01982 v02601"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v01541/m128 v02292/m165;v01599/m128 v02345/m163;v00305/m10;v01975/m132 v02586/m1\
    73;v00329/m11;v01864/m133 v02565/m173;v01917/m133 v02607/m173;v02449/m136 v02840/m178;v02436/m\
    140 v02819/m178;v02436/m142 v02806/m178;v02477/m141 v02903/m178;v02586/m145 v03110/m181;v02641\
    /m145 v03126/m182;v02675/m146 v03163/m182;v02751/m145 v03176/m182;v02840/m149 v03356/m186;v029\
    45/m149 v03372/m187;v02819/m150 v03286/m187;v02958/m150 v03409/m187;v02979/m150 v03422/m187;v0\
    1552/m128 v02303/m165;v04156/m203 v04647/m792 v05698/m227 v06817/m807;v04161/m776 v04652/m791 \
    v05705/m227 v06824/m235;v01614/m128 v02356/m163;v04174/m203 v04664/m217 v05733/m227 v06849/m23\
    5;v00311/m11;v01130/m124 v02055/m158;v03986/m779 v05241/m795 v05241/m802 v07510/m809;v00335/m1\
    1;v01193/m124 v02071/m158;v04056/m779 v05374/m795 v05374/m802 v07522/m810;v01227/m124 v02134/m\
    158;v04036/m779 v05318/m795 v05346/m802 v07515/m810;v01472/m128 v02298/m163;v04259/m782 v05888\
    /m797 v06410/m805 v08915/m812;v01567/m128 v02311/m773;v04285/m782 v05918/m797 v06473/m805 v089\
    28/m813;v01548/m128 v02295/m165;v04279/m782 v05912/m797 v06466/m805 v08921/m813;v01609/m128 v0\
    2348/m773;v04297/m782 v05930/m797 v06494/m805 v08956/m813;v04301/m782 v05934/m797 v06487/m805 \
    v08963/m813;v00318/m10;v01982/m132 v02601/m173"

/-- The block column at an offset from column 000 in row 014. -/
noncomputable def Row014From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 014 from column 000. -/
def Row014From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 14) (Row014From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row014From000Witnesses[j.val]?.getD []) (Row014From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 014 from column 000. -/
abbrev Row014From000Claim (j : Fin 58) : Prop := Row014From000Test j = true

theorem Row014From000Tail : ∀ j : Fin 44, Row014From000Claim (indexAfter (n := 58) 14 j) := by
  exact RowCheck000325.sound (fun j : Fin 44 => Row014From000Test (indexAfter (n := 58) 14 j))
    (by checked_rfl)

theorem Row014From000Check : ∀ j : Fin 58, 14 ≤ j.val + 0 → Row014From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 14) Row014From000Tail j hupper


theorem Row014From000OK (j : Fin 58) (hupper : 14 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 14).val] = some F ∧
      decodeFlag root block.flags[(Row014From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row014From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row014From000Check j hupper)



/-- The pattern keys and flag relabelings for row 015 starting at column 000. -/
noncomputable def Row015From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;v01678 v02404;v00364;v01991 v02738;v00423;v01885 v02675;v01938 v02751;v024\
      61 v03000;v02477 v02979;v02477 v02903;v02505 v03076;v02586 v03197;v02675 v03246;v02641 v\
      03197;v02751 v03246;v02882 v03443;v02979 v03492;v02903 v03323;v03034 v03443;v03076 v0349\
      2;v01614 v02356;v04174 v04664 v05759 v06889;v04191 v04678 v05759 v06922;v01689 v02415;v0\
      4204 v04689 v05802 v06986;v00379;v01135 v02096;v03973 v05220 v05220 v07479;v00429;v0123\
      2 v02171;v04017 v05290 v05290 v07492;v01198 v02228;v04004 v05269 v05276 v07485;v01509 v0\
      2334;v04259 v05888 v06431 v08935;v01646 v02378;v04301 v05934 v06557 v09008;v01609 v02348\
      \x3bv04297 v05930 v06522 v08982;v01685 v02411;v04279 v05912 v06599 v09034;v04285 v05918 \
      v06592 v09041;v00384;v02001 v02745"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v01678/m128 v02404/m161;v00364/m10;v01991/m132 v02738/m173;v00423/m10;v018\
      85/m132 v02675/m173;v01938/m132 v02751/m174;v02461/m136 v03000/m177;v02477/m138 v02979/m\
      178;v02477/m139 v02903/m177;v02505/m138 v03076/m178;v02586/m146 v03197/m181;v02675/m145 \
      v03246/m181;v02641/m146 v03197/m183;v02751/m146 v03246/m183;v02882/m149 v03443/m186;v029\
      79/m149 v03492/m186;v02903/m150 v03323/m186;v03034/m149 v03443/m188;v03076/m149 v03492/m\
      188;v01614/m129 v02356/m164;v04174/m775 v04664/m790 v05759/m227 v06889/m807;v04191/m776 \
      v04678/m789 v05759/m226 v06922/m235;v01689/m128 v02415/m161;v04204/m203 v04689/m216 v058\
      02/m226 v06986/m235;v00379/m10;v01135/m125 v02096/m157;v03973/m779 v05220/m795 v05220/m8\
      02 v07479/m809;v00429/m11;v01232/m125 v02171/m158;v04017/m779 v05290/m795 v05290/m802 v0\
      7492/m809;v01198/m125 v02228/m157;v04004/m779 v05269/m795 v05276/m802 v07485/m809;v01509\
      /m128 v02334/m161;v04259/m784 v05888/m799 v06431/m805 v08935/m812;v01646/m128 v02378/m16\
      3;v04301/m784 v05934/m799 v06557/m805 v09008/m812;v01609/m129 v02348/m165;v04297/m783 v0\
      5930/m798 v06522/m805 v08982/m812;v01685/m128 v02411/m161;v04279/m784 v05912/m799 v06599\
      /m805 v09034/m812;v04285/m784 v05918/m799 v06592/m805 v09041/m812;v00384/m10;v02001/m13\
      2 v02745/m174"

/-- The block column at an offset from column 000 in row 015. -/
noncomputable def Row015From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 015 from column 000. -/
def Row015From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 15) (Row015From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row015From000Witnesses[j.val]?.getD []) (Row015From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 015 from column 000. -/
abbrev Row015From000Claim (j : Fin 58) : Prop := Row015From000Test j = true

theorem Row015From000Tail : ∀ j : Fin 43, Row015From000Claim (indexAfter (n := 58) 15 j) := by
  exact RowCheck000325.sound (fun j : Fin 43 => Row015From000Test (indexAfter (n := 58) 15 j))
    (by checked_rfl)

theorem Row015From000Check : ∀ j : Fin 58, 15 ≤ j.val + 0 → Row015From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 15) Row015From000Tail j hupper


theorem Row015From000OK (j : Fin 58) (hupper : 15 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 15).val] = some F ∧
      decodeFlag root block.flags[(Row015From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row015From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row015From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block017.Rows008From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block017.Rows016From000

open EN.Certificate.ReplayGluingRows.Block017



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v00014;v00225;v00049;v00190;v00256;v00402;v00338;v00332;v00426;v00471;v00490;v\
    00495;v00514;v00576;v00611;v00541;v00635;v00659;v00318;v00893;v00905;v00384;v00926;v00022;v001\
    68;v00753;v00053;v00191;v00790;v00203;v00771;v00280;v01108;v00339;v01142;v00309;v01121;v00374;\
    v01123;v01144;v00029;v00241"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;v00014/m0;v00225/m12;v00049/m0;v00190/m12;v00256/m12;v00402/m15;v00338/m14;v00\
    332/m15;v00426/m15;v00471/m16;v00490/m16;v00495/m19;v00514/m16;v00576/m23;v00611/m23;v00541/m2\
    3;v00635/m23;v00659/m23;v00318/m10;v00893/m119;v00905/m119;v00384/m10;v00926/m119;v00022/m0;v0\
    0168/m8;v00753/m122;v00053/m1;v00191/m8;v00790/m122;v00203/m9;v00771/m122;v00280/m10;v01108/m1\
    24;v00339/m10;v01142/m124;v00309/m11;v01121/m124;v00374/m10;v01123/m125;v01144/m125;v00029/m0;\
    v00241/m12"

/-- The block column at an offset from column 000 in row 016. -/
noncomputable def Row016From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 016 from column 000. -/
def Row016From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 16) (Row016From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row016From000Witnesses[j.val]?.getD []) (Row016From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 016 from column 000. -/
abbrev Row016From000Claim (j : Fin 58) : Prop := Row016From000Test j = true

theorem Row016From000Tail : ∀ j : Fin 42, Row016From000Claim (indexAfter (n := 58) 16 j) := by
  exact RowCheck000325.sound (fun j : Fin 42 => Row016From000Test (indexAfter (n := 58) 16 j))
    (by checked_rfl)

theorem Row016From000Check : ∀ j : Fin 58, 16 ≤ j.val + 0 → Row016From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 16) Row016From000Tail j hupper


theorem Row016From000OK (j : Fin 58) (hupper : 16 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 16).val] = some F ∧
      decodeFlag root block.flags[(Row016From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row016From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row016From000Check j hupper)



/-- The pattern keys and flag relabelings for row 017 starting at column 000. -/
noncomputable def Row017From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;v00860 v01901;v00190;v00786 v01848;v00839 v01917;v01238 v02149;v01141 v02065;\
    v01183 v02065;v01217 v02165;v01409 v02772;v01330 v02696;v01430 v02696;v01351 v02607;v02239 v03\
    055;v02107 v03034;v02218 v02882;v02260 v03000;v02128 v02903;v01982 v02601;v04789 v05504 v0722\
    1 v07717;v04795 v05588 v07226 v07755;v02001 v02745;v04809 v05602 v07240 v07775;v00217;v01012 v\
    02516;v03897 v05409 v05409 v07564;v00182;v01046 v02527;v03910 v05442 v05442 v07588;v01033 v025\
    35;v03903 v05416 v05421 v07570;v01960 v02718;v05066 v08227 v09508 v10354;v01870 v02642;v05087 \
    v08253 v09513 v10366;v01978 v02587;v05101 v08246 v09520 v10359;v01997 v02739;v05073 v08234 v09\
    520 v10359;v05080 v08239 v09513 v10366;v00241;v00867 v01912"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v00860/m253 v01901/m281;v00190/m12;v00786/m253 v01848/m281;v00839/m254 v01917\
    /m282;v01238/m255 v02149/m283;v01141/m255 v02065/m283;v01183/m255 v02065/m284;v01217/m256 v021\
    65/m283;v01409/m259 v02772/m291;v01330/m259 v02696/m291;v01430/m259 v02696/m290;v01351/m260 v0\
    2607/m291;v02239/m263 v03055/m295;v02107/m263 v03034/m295;v02218/m263 v02882/m295;v02260/m263 \
    v03000/m296;v02128/m264 v02903/m296;v01982/m249 v02601/m278;v04789/m310 v05504/m321 v07221/m33\
    2 v07717/m343;v04795/m310 v05588/m321 v07226/m843 v07755/m854;v02001/m249 v02745/m824;v04809/m\
    310 v05602/m321 v07240/m332 v07775/m343;v00217/m12;v01012/m245 v02516/m271;v03897/m831 v05409/\
    m837 v05409/m847 v07564/m857;v00182/m12;v01046/m246 v02527/m821;v03910/m831 v05442/m837 v05442\
    /m847 v07588/m857;v01033/m245 v02535/m272;v03903/m831 v05416/m837 v05421/m847 v07570/m857;v019\
    60/m249 v02718/m278;v05066/m834 v08227/m840 v09508/m850 v10354/m859;v01870/m249 v02642/m278;v0\
    5087/m834 v08253/m840 v09513/m850 v10366/m859;v01978/m814 v02587/m278;v05101/m834 v08246/m840 \
    v09520/m850 v10359/m859;v01997/m249 v02739/m278;v05073/m834 v08234/m840 v09520/m851 v10359/m86\
    0;v05080/m834 v08239/m840 v09513/m851 v10366/m860;v00241/m12;v00867/m253 v01912/m281"

/-- The block column at an offset from column 000 in row 017. -/
noncomputable def Row017From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 017 from column 000. -/
def Row017From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 17) (Row017From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row017From000Witnesses[j.val]?.getD []) (Row017From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 017 from column 000. -/
abbrev Row017From000Claim (j : Fin 58) : Prop := Row017From000Test j = true

theorem Row017From000Tail : ∀ j : Fin 41, Row017From000Claim (indexAfter (n := 58) 17 j) := by
  exact RowCheck000325.sound (fun j : Fin 41 => Row017From000Test (indexAfter (n := 58) 17 j))
    (by checked_rfl)

theorem Row017From000Check : ∀ j : Fin 58, 17 ≤ j.val + 0 → Row017From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 17) Row017From000Tail j hupper


theorem Row017From000OK (j : Fin 58) (hupper : 17 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 17).val] = some F ∧
      decodeFlag root block.flags[(Row017From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row017From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row017From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block017.Rows016From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block017.Rows016From000

open EN.Certificate.ReplayGluingRows.Block017



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v00021;v00167;v00200;v00338;v00279;v00308;v00373;v00490;v00474;v00514;v\
      00502;v00611;v00579;v00544;v00659;v00638;v00349;v00907;v00958;v00436;v00972;v00053;v0019\
      1;v00790;v00019;v00226;v00864;v00257;v00845;v00339;v01142;v00403;v01239;v00333;v01184;v0\
      0427;v01220;v01260;v00058;v00206"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v00021/m1;v00167/m12;v00200/m13;v00338/m14;v00279/m14;v00308/m15;v00373\
      /m14;v00490/m16;v00474/m17;v00514/m236;v00502/m20;v00611/m23;v00579/m24;v00544/m24;v0065\
      9/m25;v00638/m24;v00349/m11;v00907/m120;v00958/m119;v00436/m10;v00972/m42;v00053/m1;v001\
      91/m8;v00790/m122;v00019/m1;v00226/m8;v00864/m122;v00257/m8;v00845/m122;v00339/m10;v0114\
      2/m124;v00403/m11;v01239/m124;v00333/m11;v01184/m124;v00427/m11;v01220/m125;v01260/m124;\
      v00058/m0;v00206/m12"

/-- The block column at an offset from column 000 in row 018. -/
noncomputable def Row018From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 018 from column 000. -/
def Row018From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 18) (Row018From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row018From000Witnesses[j.val]?.getD []) (Row018From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 018 from column 000. -/
abbrev Row018From000Claim (j : Fin 58) : Prop := Row018From000Test j = true

theorem Row018From000Tail : ∀ j : Fin 40, Row018From000Claim (indexAfter (n := 58) 18 j) := by
  exact RowCheck000325.sound (fun j : Fin 40 => Row018From000Test (indexAfter (n := 58) 18 j))
    (by checked_rfl)

theorem Row018From000Check : ∀ j : Fin 58, 18 ≤ j.val + 0 → Row018From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 18) Row018From000Tail j hupper


theorem Row018From000OK (j : Fin 58) (hupper : 18 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 18).val] = some F ∧
      decodeFlag root block.flags[(Row018From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row018From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row018From000Check j hupper)



/-- The pattern keys and flag relabelings for row 019 starting at column 000. -/
noncomputable def Row019From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;v00749 v01832;v00765 v01864;v01141 v02065;v01107 v02028;v01120 v02049;\
      v01120 v02086;v01330 v02696;v01272 v02620;v01351 v02662;v01293 v02565;v02107 v03034;v020\
      28 v03021;v02086 v02861;v02128 v02958;v02049 v02861;v01874 v02580;v04757 v05497 v07226 v\
      07723;v04764 v05553 v07252 v07788;v01892 v02690;v04776 v05567 v07269 v07815;v00182;v0104\
      6 v02527;v03910 v05442 v05442 v07588;v00163;v01007 v02514;v03949 v05478 v05478 v07623;v0\
      1062 v02542;v03935 v05435 v05459 v07616;v01870 v02642;v05087 v08253 v09513 v10366;v0183\
      5 v02621;v05171 v08313 v09534 v10399;v01867 v02566;v05185 v08301 v09541 v10380;v01888 v0\
      2676;v05122 v08260 v09553 v10392;v05150 v08284 v09548 v10406;v00206;v00793 v01859"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v00749/m253 v01832/m281;v00765/m254 v01864/m282;v01141/m255 v02065/m28\
      3;v01107/m255 v02028/m283;v01120/m255 v02049/m283;v01120/m256 v02086/m283;v01330/m259 v0\
      2696/m291;v01272/m259 v02620/m291;v01351/m259 v02662/m291;v01293/m259 v02565/m291;v02107\
      /m263 v03034/m295;v02028/m263 v03021/m295;v02086/m263 v02861/m295;v02128/m263 v02958/m29\
      6;v02049/m263 v02861/m296;v01874/m814 v02580/m278;v04757/m827 v05497/m321 v07226/m844 v0\
      7723/m343;v04764/m310 v05553/m321 v07252/m332 v07788/m343;v01892/m249 v02690/m278;v04776\
      /m310 v05567/m321 v07269/m332 v07815/m343;v00182/m12;v01046/m246 v02527/m821;v03910/m83\
      1 v05442/m837 v05442/m847 v07588/m857;v00163/m12;v01007/m246 v02514/m821;v03949/m831 v05\
      478/m838 v05478/m848 v07623/m856;v01062/m246 v02542/m823;v03935/m831 v05435/m838 v05459/\
      m848 v07616/m857;v01870/m249 v02642/m278;v05087/m834 v08253/m840 v09513/m850 v10366/m859\
      \x3bv01835/m814 v02621/m278;v05171/m834 v08313/m840 v09534/m850 v10399/m859;v01867/m814 \
      v02566/m278;v05185/m834 v08301/m840 v09541/m850 v10380/m859;v01888/m814 v02676/m278;v051\
      22/m834 v08260/m841 v09553/m850 v10392/m860;v05150/m834 v08284/m840 v09548/m850 v10406/m\
      859;v00206/m12;v00793/m253 v01859/m281"

/-- The block column at an offset from column 000 in row 019. -/
noncomputable def Row019From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 019 from column 000. -/
def Row019From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 19) (Row019From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row019From000Witnesses[j.val]?.getD []) (Row019From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 019 from column 000. -/
abbrev Row019From000Claim (j : Fin 58) : Prop := Row019From000Test j = true

theorem Row019From000Tail : ∀ j : Fin 39, Row019From000Claim (indexAfter (n := 58) 19 j) := by
  exact RowCheck000325.sound (fun j : Fin 39 => Row019From000Test (indexAfter (n := 58) 19 j))
    (by checked_rfl)

theorem Row019From000Check : ∀ j : Fin 58, 19 ≤ j.val + 0 → Row019From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 19) Row019From000Tail j hupper


theorem Row019From000OK (j : Fin 58) (hupper : 19 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 19).val] = some F ∧
      decodeFlag root block.flags[(Row019From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row019From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row019From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block017.Rows016From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block017.Rows016From000

open EN.Certificate.ReplayGluingRows.Block017



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v00823 v01975;v01259 v02181;v01141 v02107;v01217 v02128;v01183 v02218\
      \x3bv01388 v02751;v01309 v02641;v01388 v02675;v01309 v02586;v02181 v03076;v02065 v03034;\
      v02165 v02903;v02181 v02979;v02065 v02882;v01927 v02614;v04802 v05532 v07233 v07736;v048\
      22 v05637 v07263 v07808;v01945 v02761;v04840 v05672 v07286 v07854;v00252;v01067 v02546;v\
      03916 v05428 v05428 v07577;v00187;v01028 v02530;v03955 v05471 v05471 v07588;v01101 v0254\
      6;v03942 v05428 v05454 v07581;v01923 v02752;v05094 v08267 v09527 v10319;v01851 v02697;v0\
      5178 v08325 v09567 v10347;v01920 v02608;v05199 v08308 v09593 v10340;v01941 v02752;v0512\
      9 v08267 v09586 v10326;v05157 v08291 v09560 v10333;v00266;v00849 v01932"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v00823/m253 v01975/m281;v01259/m255 v02181/m283;v01141/m256 v02107/m283;v0\
    1217/m255 v02128/m284;v01183/m256 v02218/m283;v01388/m259 v02751/m291;v01309/m259 v02641/m291;\
    v01388/m260 v02675/m290;v01309/m260 v02586/m291;v02181/m263 v03076/m295;v02065/m263 v03034/m29\
    6;v02165/m263 v02903/m295;v02181/m264 v02979/m296;v02065/m264 v02882/m296;v01927/m814 v02614/m\
    824;v04802/m827 v05532/m321 v07233/m844 v07736/m343;v04822/m310 v05637/m321 v07263/m843 v07808\
    /m854;v01945/m249 v02761/m824;v04840/m310 v05672/m321 v07286/m332 v07854/m343;v00252/m12;v0106\
    7/m245 v02546/m822;v03916/m831 v05428/m837 v05428/m847 v07577/m856;v00187/m13;v01028/m246 v025\
    30/m273;v03955/m831 v05471/m838 v05471/m848 v07588/m856;v01101/m246 v02546/m275;v03942/m831 v0\
    5428/m838 v05454/m848 v07581/m856;v01923/m249 v02752/m278;v05094/m834 v08267/m840 v09527/m851 \
    v10319/m860;v01851/m814 v02697/m278;v05178/m834 v08325/m840 v09567/m850 v10347/m860;v01920/m81\
    4 v02608/m278;v05199/m834 v08308/m840 v09593/m850 v10340/m860;v01941/m814 v02752/m824;v05129/m\
    834 v08267/m841 v09586/m851 v10326/m860;v05157/m834 v08291/m840 v09560/m851 v10333/m860;v00266\
    /m12;v00849/m253 v01932/m281"

/-- The block column at an offset from column 000 in row 020. -/
noncomputable def Row020From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 020 from column 000. -/
def Row020From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 20) (Row020From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row020From000Witnesses[j.val]?.getD []) (Row020From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 020 from column 000. -/
abbrev Row020From000Claim (j : Fin 58) : Prop := Row020From000Test j = true

theorem Row020From000Tail : ∀ j : Fin 38, Row020From000Claim (indexAfter (n := 58) 20 j) := by
  exact RowCheck000325.sound (fun j : Fin 38 => Row020From000Test (indexAfter (n := 58) 20 j))
    (by checked_rfl)

theorem Row020From000Check : ∀ j : Fin 58, 20 ≤ j.val + 0 → Row020From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 20) Row020From000Tail j hupper


theorem Row020From000OK (j : Fin 58) (hupper : 20 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 20).val] = some F ∧
      decodeFlag root block.flags[(Row020From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row020From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row020From000Check j hupper)



/-- The pattern keys and flag relabelings for row 021 starting at column 000. -/
noncomputable def Row021From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;v01620 v02361;v01483 v02308;v01557 v02308;v01636 v02372;v02620 v0321\
      8;v02565 v03126;v02696 v03234;v02662 v03176;v02924 v03464;v02819 v03372;v02840 v03307;v0\
      3000 v03480;v02958 v03422;v02457 v02855;v04863 v05705 v07331 v07917;v04868 v05752 v0733\
      6 v07955;v02472 v03015;v04874 v05773 v07350 v07975;v00400;v01843 v02623;v04492 v06207 v0\
      6207 v07822;v00330;v01879 v02644;v04503 v06249 v06249 v07835;v01859 v02699;v04497 v0621\
      4 v06221 v07828;v02427 v02927;v06069 v08656 v09612 v10621;v02440 v02946;v06087 v08691 v0\
      9624 v10635;v02450 v02841;v06094 v08684 v09631 v10628;v02468 v03003;v06075 v08663 v0964\
      5 v10642;v06081 v08670 v09638 v10649;v00414;v01253 v02160"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v01620/m257 v02361/m285;v01483/m257 v02308/m285;v01557/m258 v02308/m\
      288;v01636/m258 v02372/m286;v02620/m261 v03218/m292;v02565/m261 v03126/m292;v02696/m261 \
      v03234/m292;v02662/m261 v03176/m294;v02924/m265 v03464/m297;v02819/m265 v03372/m297;v028\
      40/m266 v03307/m297;v03000/m265 v03480/m297;v02958/m265 v03422/m299;v02457/m250 v02855/m\
      280;v04863/m311 v05705/m323 v07331/m333 v07917/m344;v04868/m311 v05752/m322 v07336/m845 \
      v07955/m855;v02472/m250 v03015/m279;v04874/m311 v05773/m322 v07350/m333 v07975/m344;v004\
      00/m14;v01843/m247 v02623/m276;v04492/m832 v06207/m839 v06207/m849 v07822/m858;v00330/m1\
      4;v01879/m247 v02644/m276;v04503/m832 v06249/m839 v06249/m849 v07835/m858;v01859/m247 v0\
      2699/m276;v04497/m832 v06214/m839 v06221/m849 v07828/m858;v02427/m250 v02927/m279;v06069\
      /m835 v08656/m842 v09612/m852 v10621/m861;v02440/m252 v02946/m280;v06087/m835 v08691/m84\
      2 v09624/m852 v10635/m861;v02450/m818 v02841/m280;v06094/m835 v08684/m842 v09631/m852 v1\
      0628/m861;v02468/m250 v03003/m279;v06075/m835 v08663/m842 v09645/m852 v10642/m861;v06081\
      /m835 v08670/m842 v09638/m852 v10649/m861;v00414/m15;v01253/m820 v02160/m825"

/-- The block column at an offset from column 000 in row 021. -/
noncomputable def Row021From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 021 from column 000. -/
def Row021From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 21) (Row021From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row021From000Witnesses[j.val]?.getD []) (Row021From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 021 from column 000. -/
abbrev Row021From000Claim (j : Fin 58) : Prop := Row021From000Test j = true

theorem Row021From000Tail : ∀ j : Fin 37, Row021From000Claim (indexAfter (n := 58) 21 j) := by
  exact RowCheck000325.sound (fun j : Fin 37 => Row021From000Test (indexAfter (n := 58) 21 j))
    (by checked_rfl)

theorem Row021From000Check : ∀ j : Fin 58, 21 ≤ j.val + 0 → Row021From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 21) Row021From000Tail j hupper


theorem Row021From000OK (j : Fin 58) (hupper : 21 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 21).val] = some F ∧
      decodeFlag root block.flags[(Row021From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row021From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row021From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block017.Rows016From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block017.Rows016From000

open EN.Certificate.ReplayGluingRows.Block017



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v01446 v02276;v01462 v02292;v01499 v02324;v02565 v03126;v02552 v03089;v0\
    2607 v03176;v02565 v03147;v02819 v03372;v02785 v03335;v02806 v03286;v02903 v03422;v02861 v0339\
    3;v02445 v02834;v04858 v05698 v07336 v07923;v04868 v05752 v07362 v07988;v02488 v02994;v04880 v\
    05766 v07379 v08015;v00330;v01879 v02644;v04503 v06249 v06249 v07835;v00271;v01969 v02720;v045\
    38 v06396 v06396 v07861;v01932 v02754;v04525 v06291 v06326 v07854;v02440 v02946;v06087 v08691 \
    v09624 v10635;v02423 v02925;v06162 v08866 v09666 v10684;v02437 v02820;v06175 v08845 v09673 v10\
    663;v02480 v02980;v06118 v08740 v09685 v10691;v06143 v08782 v09678 v10698;v00354;v01156 v02080"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v01446/m257 v02276/m285;v01462/m258 v02292/m286;v01499/m258 v02324/m286;\
    v02565/m261 v03126/m292;v02552/m261 v03089/m292;v02607/m261 v03176/m292;v02565/m262 v03147/m29\
    2;v02819/m265 v03372/m297;v02785/m265 v03335/m297;v02806/m265 v03286/m297;v02903/m265 v03422/m\
    297;v02861/m265 v03393/m297;v02445/m816 v02834/m280;v04858/m829 v05698/m323 v07336/m846 v07923\
    /m344;v04868/m313 v05752/m323 v07362/m333 v07988/m344;v02488/m252 v02994/m280;v04880/m313 v057\
    66/m323 v07379/m333 v08015/m344;v00330/m14;v01879/m247 v02644/m276;v04503/m832 v06249/m839 v06\
    249/m849 v07835/m858;v00271/m14;v01969/m247 v02720/m276;v04538/m832 v06396/m839 v06396/m849 v0\
    7861/m858;v01932/m247 v02754/m276;v04525/m832 v06291/m839 v06326/m849 v07854/m858;v02440/m252 \
    v02946/m280;v06087/m835 v08691/m842 v09624/m852 v10635/m861;v02423/m816 v02925/m280;v06162/m83\
    5 v08866/m842 v09666/m852 v10684/m861;v02437/m818 v02820/m280;v06175/m835 v08845/m842 v09673/m\
    852 v10663/m861;v02480/m816 v02980/m280;v06118/m835 v08740/m842 v09685/m852 v10691/m861;v06143\
    /m835 v08782/m842 v09678/m852 v10698/m861;v00354/m14;v01156/m820 v02080/m825"

/-- The block column at an offset from column 000 in row 022. -/
noncomputable def Row022From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 022 from column 000. -/
def Row022From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 22) (Row022From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row022From000Witnesses[j.val]?.getD []) (Row022From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 022 from column 000. -/
abbrev Row022From000Claim (j : Fin 58) : Prop := Row022From000Test j = true

theorem Row022From000Tail : ∀ j : Fin 36, Row022From000Claim (indexAfter (n := 58) 22 j) := by
  exact RowCheck000325.sound (fun j : Fin 36 => Row022From000Test (indexAfter (n := 58) 22 j))
    (by checked_rfl)

theorem Row022From000Check : ∀ j : Fin 58, 22 ≤ j.val + 0 → Row022From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 22) Row022From000Tail j hupper


theorem Row022From000OK (j : Fin 58) (hupper : 22 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 22).val] = some F ∧
      decodeFlag root block.flags[(Row022From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row022From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row022From000Check j hupper)



/-- The pattern keys and flag relabelings for row 023 starting at column 000. -/
noncomputable def Row023From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;v01541 v02292;v01599 v02345;v02641 v03126;v02586 v03110;v02751 v03\
      176;v02675 v03163;v02945 v03372;v02840 v03356;v02819 v03286;v02979 v03422;v02958 v03409;\
      v02445 v02815;v04858 v05693 v07302 v07873;v04868 v05712 v07308 v07885;v02488 v02918;v048\
      80 v05733 v07320 v07905;v00330;v01879 v02568;v04503 v06228 v06228 v07730;v00306;v01986 v\
      02589;v04544 v06354 v06354 v07743;v01932 v02610;v04525 v06270 v06305 v07736;v02440 v0282\
      2;v06087 v08677 v09619 v10439;v02452 v02843;v06169 v08817 v09631 v10453;v02437 v02807;v0\
      6175 v08810 v09624 v10446;v02480 v02906;v06118 v08726 v09659 v10460;v06143 v08768 v0965\
      2 v10467;v00351;v01198 v02080"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v01541/m257 v02292/m289;v01599/m257 v02345/m287;v02641/m261 v03126\
      /m293;v02586/m261 v03110/m292;v02751/m261 v03176/m293;v02675/m262 v03163/m293;v02945/m26\
      5 v03372/m298;v02840/m265 v03356/m297;v02819/m266 v03286/m298;v02979/m266 v03422/m298;v0\
      2958/m266 v03409/m298;v02445/m817 v02815/m279;v04858/m830 v05693/m322 v07302/m846 v07873\
      /m344;v04868/m828 v05712/m322 v07308/m845 v07885/m855;v02488/m815 v02918/m279;v04880/m82\
      8 v05733/m322 v07320/m333 v07905/m344;v00330/m15;v01879/m248 v02568/m276;v04503/m833 v06\
      228/m839 v06228/m849 v07730/m858;v00306/m14;v01986/m247 v02589/m276;v04544/m832 v06354/m\
      839 v06354/m849 v07743/m858;v01932/m248 v02610/m276;v04525/m833 v06270/m839 v06305/m849 \
      v07736/m858;v02440/m815 v02822/m279;v06087/m836 v08677/m842 v09619/m852 v10439/m861;v024\
      52/m816 v02843/m279;v06169/m835 v08817/m842 v09631/m853 v10453/m861;v02437/m819 v02807/m\
      280;v06175/m836 v08810/m842 v09624/m853 v10446/m861;v02480/m817 v02906/m279;v06118/m836 \
      v08726/m842 v09659/m853 v10460/m861;v06143/m836 v08768/m842 v09652/m853 v10467/m861;v003\
      51/m15;v01198/m820 v02080/m826"

/-- The block column at an offset from column 000 in row 023. -/
noncomputable def Row023From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 023 from column 000. -/
def Row023From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 23) (Row023From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row023From000Witnesses[j.val]?.getD []) (Row023From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 023 from column 000. -/
abbrev Row023From000Claim (j : Fin 58) : Prop := Row023From000Test j = true

theorem Row023From000Tail : ∀ j : Fin 35, Row023From000Claim (indexAfter (n := 58) 23 j) := by
  exact RowCheck000325.sound (fun j : Fin 35 => Row023From000Test (indexAfter (n := 58) 23 j))
    (by checked_rfl)

theorem Row023From000Check : ∀ j : Fin 58, 23 ≤ j.val + 0 → Row023From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 23) Row023From000Tail j hupper


theorem Row023From000OK (j : Fin 58) (hupper : 23 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 23).val] = some F ∧
      decodeFlag root block.flags[(Row023From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row023From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row023From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block017.Rows016From000

end
