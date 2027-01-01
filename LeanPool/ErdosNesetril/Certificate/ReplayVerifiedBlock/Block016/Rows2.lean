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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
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
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size7Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0006843
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block016Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock016.B0004

/-! Check a group of gluing witnesses for block 016. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block016.Rows008From000

open EN.Certificate.ReplayGluingRows.Block016



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v01446 v02276;v01483 v02308;v01462 v02292;v01499 v02324;v00270;v01954 v02717;v0032\
    9;v01864 v02641;v01917 v02751;v02420 v02924;v02436 v02945;v02436 v02819;v02477 v02979;v02552 v\
    03089;v02565 v03126;v02565 v03147;v02607 v03176;v02785 v03335;v02819 v03372;v02806 v03286;v028\
    61 v03393;v02903 v03422;v00299;v00887 v01535;v03834 v04150 v04150 v04394;v00358;v00919 v01572;\
    v03843 v04161 v04161 v04406;v00919 v01552;v03843 v04156 v04161 v04400;v00295;v01114 v02043;v00\
    883 v01526;v03967 v04560 v05213 v06459;v00354;v01156 v02080;v00914 v01563;v03979 v04571 v0523\
    4 v06473;v00914 v01544;v03979 v04571 v05227 v06466;v01151 v02122;v03992 v04584 v05248 v06501;v\
    01457 v02287;v04127 v04642 v05686 v06855;v01494 v02319;v04138 v04652 v05712 v06875"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v01446/m128 v02276/m161;v01483/m128 v02308/m161;v01462/m129 v02292/m162;v01499/m12\
    9 v02324/m162;v00270/m10;v01954/m132 v02717/m173;v00329/m10;v01864/m132 v02641/m173;v01917/m13\
    2 v02751/m173;v02420/m136 v02924/m177;v02436/m138 v02945/m178;v02436/m137 v02819/m177;v02477/m\
    136 v02979/m177;v02552/m145 v03089/m181;v02565/m145 v03126/m181;v02565/m146 v03147/m181;v02607\
    /m145 v03176/m181;v02785/m149 v03335/m186;v02819/m149 v03372/m186;v02806/m149 v03286/m186;v028\
    61/m149 v03393/m186;v02903/m149 v03422/m186;v00299/m10;v00887/m42 v01535/m153;v03834/m191 v041\
    50/m206 v04150/m220 v04394/m230;v00358/m10;v00919/m42 v01572/m153;v03843/m191 v04161/m206 v041\
    61/m220 v04406/m230;v00919/m119 v01552/m153;v03843/m192 v04156/m206 v04161/m221 v04400/m230;v0\
    0295/m10;v01114/m125 v02043/m157;v00883/m42 v01526/m153;v03967/m200 v04560/m211 v05213/m224 v0\
    6459/m233;v00354/m10;v01156/m124 v02080/m157;v00914/m42 v01563/m153;v03979/m200 v04571/m211 v0\
    5234/m224 v06473/m233;v00914/m119 v01544/m154;v03979/m201 v04571/m212 v05227/m224 v06466/m233;\
    v01151/m125 v02122/m157;v03992/m200 v04584/m211 v05248/m224 v06501/m233;v01457/m128 v02287/m16\
    1;v04127/m203 v04642/m216 v05686/m226 v06855/m235;v01494/m128 v02319/m161;v04138/m203 v04652/m\
    216 v05712/m226 v06875/m235"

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
    ";;;;;;;;;;;;;v01620 v02361;v01557 v02308;v01636 v02372;v00329;v01864 v02641;v00399;v01832 v026\
    20;v01848 v02696;v02436 v02945;v02420 v02924;v02449 v02840;v02461 v03000;v02565 v03126;v02620 \
    v03218;v02662 v03176;v02696 v03234;v02819 v03372;v02924 v03464;v02840 v03307;v02958 v03422;v03\
    000 v03480;v00358;v00919 v01572;v03843 v04161 v04161 v04406;v00418;v00952 v01631;v03854 v0418\
    0 v04180 v04425;v00965 v01572;v03859 v04161 v04186 v04406;v00354;v01156 v02080;v00914 v01563;v\
    03979 v04571 v05234 v06473;v00414;v01253 v02160;v00947 v01623;v04023 v04596 v05339 v06550;v009\
    61 v01560;v04030 v04602 v05311 v06515;v01266 v02196;v04043 v04613 v05353 v06578;v01494 v02319;\
    v04138 v04652 v05712 v06875;v01631 v02368;v04180 v04669 v05780 v06941"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;v01620/m128 v02361/m161;v01557/m129 v02308/m164;v01636/m129 v02372/m162;v003\
      29/m10;v01864/m132 v02641/m173;v00399/m10;v01832/m132 v02620/m173;v01848/m132 v02696/m17\
      3;v02436/m138 v02945/m178;v02420/m138 v02924/m178;v02449/m138 v02840/m177;v02461/m138 v0\
      3000/m178;v02565/m145 v03126/m181;v02620/m145 v03218/m181;v02662/m145 v03176/m183;v02696\
      /m145 v03234/m181;v02819/m149 v03372/m186;v02924/m149 v03464/m186;v02840/m150 v03307/m18\
      6;v02958/m149 v03422/m188;v03000/m149 v03480/m186;v00358/m10;v00919/m42 v01572/m153;v038\
      43/m191 v04161/m206 v04161/m220 v04406/m230;v00418/m10;v00952/m42 v01631/m153;v03854/m19\
      1 v04180/m206 v04180/m220 v04425/m230;v00965/m42 v01572/m154;v03859/m191 v04161/m207 v04\
      186/m220 v04406/m231;v00354/m10;v01156/m124 v02080/m157;v00914/m42 v01563/m153;v03979/m2\
      00 v04571/m211 v05234/m224 v06473/m233;v00414/m11;v01253/m124 v02160/m157;v00947/m120 v0\
      1623/m154;v04023/m200 v04596/m211 v05339/m224 v06550/m233;v00961/m120 v01560/m154;v04030\
      /m200 v04602/m211 v05311/m224 v06515/m233;v01266/m125 v02196/m157;v04043/m200 v04613/m21\
      1 v05353/m224 v06578/m233;v01494/m128 v02319/m161;v04138/m203 v04652/m216 v05712/m226 v0\
      6875/m235;v01631/m128 v02368/m161;v04180/m203 v04669/m216 v05780/m226 v06941/m235"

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

end EN.Certificate.ReplayGluingRows.Block016.Rows008From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block016.Rows008From000

open EN.Certificate.ReplayGluingRows.Block016



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v01541 v02292;v01599 v02345;v00305;v01975 v02586;v00329;v01864 v02565;v01917 v02\
    607;v02449 v02840;v02436 v02819;v02436 v02806;v02477 v02903;v02586 v03110;v02641 v03126;v0267\
    5 v03163;v02751 v03176;v02840 v03356;v02945 v03372;v02819 v03286;v02958 v03409;v02979 v03422;v\
    00324;v00900 v01477;v03839 v04132 v04132 v04377;v00358;v00919 v01494;v03843 v04138 v04138 v043\
    83;v00919 v01477;v03843 v04132 v04138 v04377;v00320;v01135 v02060;v00896 v01468;v03973 v04566 \
    v05220 v06410;v00351;v01198 v02080;v00910 v01486;v04004 v04571 v05276 v06424;v00910 v01465;v04\
    004 v04571 v05269 v06417;v01232 v02143;v04017 v04590 v05290 v06452;v01477 v02303;v04132 v0464\
    7 v05693 v06817;v01572 v02319;v04161 v04652 v05712 v06830"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v01541/m128 v02292/m165;v01599/m128 v02345/m163;v00305/m10;v01975/m132 v025\
      86/m173;v00329/m11;v01864/m133 v02565/m173;v01917/m133 v02607/m173;v02449/m136 v02840/m1\
      78;v02436/m140 v02819/m178;v02436/m142 v02806/m178;v02477/m141 v02903/m178;v02586/m145 v\
      03110/m181;v02641/m145 v03126/m182;v02675/m146 v03163/m182;v02751/m145 v03176/m182;v0284\
      0/m149 v03356/m186;v02945/m149 v03372/m187;v02819/m150 v03286/m187;v02958/m150 v03409/m1\
      87;v02979/m150 v03422/m187;v00324/m10;v00900/m42 v01477/m153;v03839/m191 v04132/m206 v04\
      132/m220 v04377/m230;v00358/m11;v00919/m120 v01494/m153;v03843/m193 v04138/m206 v04138/m\
      220 v04383/m230;v00919/m121 v01477/m154;v03843/m194 v04132/m207 v04138/m221 v04377/m231;\
      v00320/m11;v01135/m124 v02060/m157;v00896/m120 v01468/m153;v03973/m200 v04566/m211 v0522\
      0/m224 v06410/m233;v00351/m11;v01198/m124 v02080/m158;v00910/m120 v01486/m154;v04004/m20\
      0 v04571/m213 v05276/m224 v06424/m233;v00910/m121 v01465/m154;v04004/m201 v04571/m214 v0\
      5269/m224 v06417/m233;v01232/m124 v02143/m158;v04017/m200 v04590/m213 v05290/m224 v06452\
      /m233;v01477/m128 v02303/m161;v04132/m203 v04647/m216 v05693/m226 v06817/m235;v01572/m12\
      8 v02319/m163;v04161/m203 v04652/m217 v05712/m227 v06830/m235"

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
      2;v00393;v00936 v01593;v03849 v04168 v04168 v04412;v00442;v00980 v01651;v03864 v04191 v0\
      4191 v04430;v00980 v01614;v03864 v04174 v04191 v04418;v00389;v01130 v02101;v00932 v01584\
      \x3bv03986 v04578 v05241 v06480;v00438;v01227 v02176;v00975 v01642;v04036 v04607 v05346 \
      v06557;v00975 v01602;v04036 v04607 v05318 v06522;v01193 v02233;v04056 v04625 v05374 v066\
      06;v01514 v02339;v04144 v04658 v05719 v06882;v01651 v02383;v04191 v04678 v05785 v06947"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v01678/m128 v02404/m161;v00364/m10;v01991/m132 v02738/m173;v00423/m10;v01885/m1\
    32 v02675/m173;v01938/m132 v02751/m174;v02461/m136 v03000/m177;v02477/m138 v02979/m178;v02477/\
    m139 v02903/m177;v02505/m138 v03076/m178;v02586/m146 v03197/m181;v02675/m145 v03246/m181;v0264\
    1/m146 v03197/m183;v02751/m146 v03246/m183;v02882/m149 v03443/m186;v02979/m149 v03492/m186;v02\
    903/m150 v03323/m186;v03034/m149 v03443/m188;v03076/m149 v03492/m188;v00393/m10;v00936/m42 v01\
    593/m153;v03849/m191 v04168/m206 v04168/m220 v04412/m230;v00442/m10;v00980/m42 v01651/m153;v03\
    864/m191 v04191/m206 v04191/m220 v04430/m230;v00980/m119 v01614/m154;v03864/m192 v04174/m207 v\
    04191/m221 v04418/m231;v00389/m10;v01130/m125 v02101/m157;v00932/m42 v01584/m153;v03986/m200 v\
    04578/m211 v05241/m224 v06480/m233;v00438/m11;v01227/m125 v02176/m157;v00975/m120 v01642/m153;\
    v04036/m200 v04607/m211 v05346/m224 v06557/m233;v00975/m121 v01602/m154;v04036/m201 v04607/m21\
    2 v05318/m224 v06522/m233;v01193/m125 v02233/m157;v04056/m200 v04625/m211 v05374/m224 v06606/m\
    233;v01514/m128 v02339/m161;v04144/m203 v04658/m216 v05719/m226 v06882/m235;v01651/m128 v02383\
    /m161;v04191/m203 v04678/m216 v05785/m226 v06947/m235"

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

end EN.Certificate.ReplayGluingRows.Block016.Rows008From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block016.Rows016From000

open EN.Certificate.ReplayGluingRows.Block016



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v00014;v00225;v00049;v00190;v00256;v00402;v00338;v00332;v00426;v00471;v00490;v\
    00495;v00514;v00576;v00611;v00541;v00635;v00659;v00038;v00127;v00727;v00063;v00153;v00741;v001\
    51;v00738;v00032;v00170;v00120;v00750;v00060;v00201;v00147;v00768;v00142;v00766;v00193;v00787;\
    v00290;v00877;v00349;v00907"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;v00014/m0;v00225/m12;v00049/m0;v00190/m12;v00256/m12;v00402/m15;v00338/m14;v00\
    332/m15;v00426/m15;v00471/m16;v00490/m16;v00495/m19;v00514/m16;v00576/m23;v00611/m23;v00541/m2\
    3;v00635/m23;v00659/m23;v00038/m0;v00127/m3;v00727/m238;v00063/m0;v00153/m2;v00741/m27;v00151/\
    m3;v00738/m237;v00032/m0;v00170/m9;v00120/m3;v00750/m41;v00060/m0;v00201/m8;v00147/m2;v00768/m\
    40;v00142/m5;v00766/m41;v00193/m9;v00787/m41;v00290/m10;v00877/m119;v00349/m10;v00907/m42"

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
    055;v02107 v03034;v02218 v02882;v02260 v03000;v02128 v02903;v00245;v00817 v01383;v03811 v0409\
    8 v04098 v04349;v00210;v00780 v01324;v03800 v04079 v04079 v04330;v00834 v01324;v03817 v04079 v\
    04104 v04330;v00236;v01003 v02516;v00805 v01373;v04694 v05409 v07011 v07564;v00201;v01043 v025\
    35;v00768 v01310;v04701 v05416 v07017 v07570;v00824 v01310;v04706 v05421 v07017 v07570;v01024 \
    v02527;v04713 v05442 v07031 v07588;v01964 v02732;v04782 v05581 v07215 v07749;v01874 v02656;v04\
    757 v05546 v07226 v07755"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v00860/m253 v01901/m281;v00190/m12;v00786/m253 v01848/m281;v00839/m254 v01917\
    /m282;v01238/m255 v02149/m283;v01141/m255 v02065/m283;v01183/m255 v02065/m284;v01217/m256 v021\
    65/m283;v01409/m259 v02772/m291;v01330/m259 v02696/m291;v01430/m259 v02696/m290;v01351/m260 v0\
    2607/m291;v02239/m263 v03055/m295;v02107/m263 v03034/m295;v02218/m263 v02882/m295;v02260/m263 \
    v03000/m296;v02128/m264 v02903/m296;v00245/m12;v00817/m239 v01383/m267;v03811/m300 v04098/m31\
    4 v04098/m324 v04349/m334;v00210/m12;v00780/m239 v01324/m267;v03800/m300 v04079/m314 v04079/m3\
    24 v04330/m334;v00834/m239 v01324/m268;v03817/m300 v04079/m315 v04104/m324 v04330/m335;v00236/\
    m12;v01003/m245 v02516/m272;v00805/m239 v01373/m267;v04694/m306 v05409/m318 v07011/m328 v07564\
    /m338;v00201/m12;v01043/m246 v02535/m271;v00768/m239 v01310/m267;v04701/m307 v05416/m318 v0701\
    7/m328 v07570/m338;v00824/m240 v01310/m268;v04706/m306 v05421/m318 v07017/m329 v07570/m339;v01\
    024/m245 v02527/m274;v04713/m306 v05442/m318 v07031/m328 v07588/m338;v01964/m249 v02732/m278;v\
    04782/m310 v05581/m321 v07215/m332 v07749/m343;v01874/m249 v02656/m278;v04757/m310 v05546/m32\
    1 v07226/m332 v07755/m343"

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

end EN.Certificate.ReplayGluingRows.Block016.Rows016From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block016.Rows016From000

open EN.Certificate.ReplayGluingRows.Block016



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v00021;v00167;v00200;v00338;v00279;v00308;v00373;v00490;v00474;v00514;v\
      00502;v00611;v00579;v00544;v00659;v00638;v00063;v00153;v00741;v00040;v00130;v00730;v0015\
      3;v00741;v00060;v00201;v00147;v00768;v00032;v00236;v00120;v00805;v00142;v00824;v00259;v0\
      0842;v00349;v00907;v00412;v00944"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v00021/m1;v00167/m12;v00200/m13;v00338/m14;v00279/m14;v00308/m15;v00373/m14;\
    v00490/m16;v00474/m17;v00514/m236;v00502/m20;v00611/m23;v00579/m24;v00544/m24;v00659/m25;v0063\
    8/m24;v00063/m0;v00153/m2;v00741/m27;v00040/m1;v00130/m4;v00730/m30;v00153/m7;v00741/m33;v0006\
    0/m0;v00201/m8;v00147/m2;v00768/m40;v00032/m1;v00236/m8;v00120/m6;v00805/m40;v00142/m7;v00824/\
    m41;v00259/m9;v00842/m40;v00349/m10;v00907/m42;v00412/m10;v00944/m42"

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
    ";;;;;;;;;;;;;;;;;;;v00749 v01832;v00765 v01864;v01141 v02065;v01107 v02028;v01120 v02049;v0112\
    0 v02086;v01330 v02696;v01272 v02620;v01351 v02662;v01293 v02565;v02107 v03034;v02028 v03021;v\
    02086 v02861;v02128 v02958;v02049 v02861;v00210;v00780 v01324;v03800 v04079 v04079 v04330;v001\
    73;v00760 v01287;v03795 v04068 v04068 v04318;v00780 v01304;v03800 v04074 v04079 v04324;v00201;\
    v01043 v02535;v00768 v01310;v04701 v05416 v07017 v07570;v00170;v01003 v02516;v00750 v01273;v04\
    694 v05409 v07037 v07594;v00766 v01294;v04706 v05421 v07044 v07601;v01058 v02542;v04720 v0543\
    5 v07064 v07616;v01874 v02656;v04757 v05546 v07226 v07755;v01839 v02635;v04751 v05539 v07246 v\
    07781"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v00749/m253 v01832/m281;v00765/m254 v01864/m282;v01141/m255 v02065/m28\
      3;v01107/m255 v02028/m283;v01120/m255 v02049/m283;v01120/m256 v02086/m283;v01330/m259 v0\
      2696/m291;v01272/m259 v02620/m291;v01351/m259 v02662/m291;v01293/m259 v02565/m291;v02107\
      /m263 v03034/m295;v02028/m263 v03021/m295;v02086/m263 v02861/m295;v02128/m263 v02958/m29\
      6;v02049/m263 v02861/m296;v00210/m12;v00780/m239 v01324/m267;v03800/m300 v04079/m314 v04\
      079/m324 v04330/m334;v00173/m13;v00760/m239 v01287/m267;v03795/m300 v04068/m314 v04068/m\
      324 v04318/m334;v00780/m240 v01304/m267;v03800/m301 v04074/m314 v04079/m325 v04324/m334;\
      v00201/m12;v01043/m246 v02535/m271;v00768/m239 v01310/m267;v04701/m307 v05416/m318 v0701\
      7/m328 v07570/m338;v00170/m13;v01003/m246 v02516/m273;v00750/m240 v01273/m267;v04694/m30\
      7 v05409/m319 v07037/m328 v07594/m338;v00766/m240 v01294/m267;v04706/m307 v05421/m319 v0\
      7044/m328 v07601/m338;v01058/m246 v02542/m273;v04720/m307 v05435/m319 v07064/m328 v07616\
      /m338;v01874/m249 v02656/m278;v04757/m310 v05546/m321 v07226/m332 v07755/m343;v01839/m24\
      9 v02635/m278;v04751/m310 v05539/m321 v07246/m332 v07781/m343"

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

end EN.Certificate.ReplayGluingRows.Block016.Rows016From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block016.Rows016From000

open EN.Certificate.ReplayGluingRows.Block016



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v00823 v01975;v01259 v02181;v01141 v02107;v01217 v02128;v01183 v02218\
      \x3bv01388 v02751;v01309 v02641;v01388 v02675;v01309 v02586;v02181 v03076;v02065 v03034;\
      v02165 v02903;v02181 v02979;v02065 v02882;v00262;v00854 v01403;v03823 v04109 v04109 v043\
      54;v00196;v00797 v01345;v03806 v04086 v04086 v04336;v00854 v01366;v03823 v04092 v04109 v\
      04342;v00259;v01058 v02542;v00842 v01389;v04720 v05435 v07024 v07581;v00193;v01024 v0252\
      7;v00787 v01331;v04713 v05442 v07050 v07607;v00840 v01352;v04732 v05459 v07057 v07612;v0\
      1098 v02540;v04746 v05485 v07084 v07616;v01927 v02766;v04802 v05609 v07233 v07768;v0185\
      5 v02711;v04770 v05574 v07257 v07801"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v00823/m253 v01975/m281;v01259/m255 v02181/m283;v01141/m256 v02107/m283;v0\
    1217/m255 v02128/m284;v01183/m256 v02218/m283;v01388/m259 v02751/m291;v01309/m259 v02641/m291;\
    v01388/m260 v02675/m290;v01309/m260 v02586/m291;v02181/m263 v03076/m295;v02065/m263 v03034/m29\
    6;v02165/m263 v02903/m295;v02181/m264 v02979/m296;v02065/m264 v02882/m296;v00262/m13;v00854/m2\
    39 v01403/m267;v03823/m300 v04109/m314 v04109/m324 v04354/m334;v00196/m13;v00797/m239 v01345/m\
    267;v03806/m300 v04086/m314 v04086/m324 v04336/m334;v00854/m240 v01366/m268;v03823/m301 v04092\
    /m315 v04109/m325 v04342/m335;v00259/m13;v01058/m245 v02542/m272;v00842/m239 v01389/m267;v0472\
    0/m306 v05435/m318 v07024/m328 v07581/m338;v00193/m13;v01024/m246 v02527/m275;v00787/m240 v013\
    31/m267;v04713/m307 v05442/m319 v07050/m328 v07607/m340;v00840/m240 v01352/m268;v04732/m307 v0\
    5459/m318 v07057/m329 v07612/m340;v01098/m246 v02540/m274;v04746/m307 v05485/m318 v07084/m328 \
    v07616/m340;v01927/m249 v02766/m278;v04802/m310 v05609/m321 v07233/m332 v07768/m343;v01855/m24\
    9 v02711/m278;v04770/m310 v05574/m321 v07257/m332 v07801/m343"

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
      3000 v03480;v02958 v03422;v00418;v00952 v01631;v03854 v04180 v04180 v04425;v00358;v0091\
      9 v01572;v03843 v04161 v04161 v04406;v00965 v01572;v03859 v04161 v04186 v04406;v00412;v0\
      1839 v02635;v00944 v01621;v04751 v05539 v07129 v07648;v00349;v01874 v02656;v00907 v01558\
      \x3bv04757 v05546 v07135 v07654;v00958 v01558;v04764 v05553 v07135 v07654;v01855 v02711;\
      v04770 v05574 v07149 v07672;v02431 v02939;v04852 v05740 v07325 v07949;v02445 v02954;v048\
      58 v05747 v07336 v07955"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v01620/m257 v02361/m285;v01483/m257 v02308/m285;v01557/m258 v02308/m\
      288;v01636/m258 v02372/m286;v02620/m261 v03218/m292;v02565/m261 v03126/m292;v02696/m261 \
      v03234/m292;v02662/m261 v03176/m294;v02924/m265 v03464/m297;v02819/m265 v03372/m297;v028\
      40/m266 v03307/m297;v03000/m265 v03480/m297;v02958/m265 v03422/m299;v00418/m14;v00952/m2\
      41 v01631/m269;v03854/m302 v04180/m316 v04180/m326 v04425/m336;v00358/m14;v00919/m241 v0\
      1572/m269;v03843/m302 v04161/m316 v04161/m326 v04406/m336;v00965/m241 v01572/m270;v03859\
      /m302 v04161/m317 v04186/m326 v04406/m337;v00412/m14;v01839/m247 v02635/m276;v00944/m24\
      1 v01621/m269;v04751/m308 v05539/m320 v07129/m330 v07648/m341;v00349/m14;v01874/m247 v02\
      656/m276;v00907/m241 v01558/m269;v04757/m308 v05546/m320 v07135/m330 v07654/m341;v00958/\
      m243 v01558/m270;v04764/m308 v05553/m320 v07135/m331 v07654/m342;v01855/m247 v02711/m276\
      \x3bv04770/m308 v05574/m320 v07149/m330 v07672/m341;v02431/m250 v02939/m279;v04852/m311 \
      v05740/m322 v07325/m333 v07949/m344;v02445/m250 v02954/m279;v04858/m311 v05747/m322 v073\
      36/m333 v07955/m344"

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

end EN.Certificate.ReplayGluingRows.Block016.Rows016From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block016.Rows016From000

open EN.Certificate.ReplayGluingRows.Block016



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v01446 v02276;v01462 v02292;v01499 v02324;v02565 v03126;v02552 v03089;v0\
    2607 v03176;v02565 v03147;v02819 v03372;v02785 v03335;v02806 v03286;v02903 v03422;v02861 v0339\
    3;v00358;v00919 v01572;v03843 v04161 v04161 v04406;v00299;v00887 v01535;v03834 v04150 v04150 v\
    04394;v00919 v01552;v03843 v04156 v04161 v04400;v00349;v01874 v02656;v00907 v01558;v04757 v055\
    46 v07135 v07654;v00290;v01964 v02732;v00877 v01521;v04782 v05581 v07155 v07678;v00905 v01542;\
    v04795 v05588 v07162 v07685;v01927 v02766;v04802 v05609 v07182 v07700;v02445 v02954;v04858 v05\
    747 v07336 v07955;v02431 v02939;v04852 v05740 v07356 v07981"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v01446/m257 v02276/m285;v01462/m258 v02292/m286;v01499/m258 v02324/m286;\
    v02565/m261 v03126/m292;v02552/m261 v03089/m292;v02607/m261 v03176/m292;v02565/m262 v03147/m29\
    2;v02819/m265 v03372/m297;v02785/m265 v03335/m297;v02806/m265 v03286/m297;v02903/m265 v03422/m\
    297;v02861/m265 v03393/m297;v00358/m14;v00919/m241 v01572/m269;v03843/m302 v04161/m316 v04161/\
    m326 v04406/m336;v00299/m14;v00887/m241 v01535/m269;v03834/m302 v04150/m316 v04150/m326 v04394\
    /m336;v00919/m243 v01552/m269;v03843/m304 v04156/m316 v04161/m327 v04400/m336;v00349/m14;v0187\
    4/m247 v02656/m276;v00907/m241 v01558/m269;v04757/m308 v05546/m320 v07135/m330 v07654/m341;v00\
    290/m14;v01964/m247 v02732/m276;v00877/m243 v01521/m269;v04782/m308 v05581/m320 v07155/m330 v0\
    7678/m341;v00905/m243 v01542/m269;v04795/m308 v05588/m320 v07162/m330 v07685/m341;v01927/m247 \
    v02766/m276;v04802/m308 v05609/m320 v07182/m330 v07700/m341;v02445/m250 v02954/m279;v04858/m31\
    1 v05747/m322 v07336/m333 v07955/m344;v02431/m252 v02939/m280;v04852/m313 v05740/m323 v07356/m\
    333 v07981/m344"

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
    ";;;;;;;;;;;;;;;;;;;;;;;v01541 v02292;v01599 v02345;v02641 v03126;v02586 v03110;v02751 v03176;v\
    02675 v03163;v02945 v03372;v02840 v03356;v02819 v03286;v02979 v03422;v02958 v03409;v00358;v009\
    19 v01494;v03843 v04138 v04138 v04383;v00324;v00900 v01477;v03839 v04132 v04132 v04377;v00919 \
    v01477;v03843 v04132 v04138 v04377;v00349;v01874 v02580;v00907 v01484;v04757 v05497 v07103 v07\
    631;v00318;v01982 v02601;v00893 v01463;v04789 v05504 v07109 v07637;v00905 v01463;v04795 v0551\
    1 v07109 v07637;v01927 v02614;v04802 v05532 v07123 v07644;v02445 v02834;v04858 v05698 v07302 v\
    07879;v02457 v02855;v04863 v05705 v07308 v07885"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v01541/m257 v02292/m289;v01599/m257 v02345/m287;v02641/m261 v03126\
      /m293;v02586/m261 v03110/m292;v02751/m261 v03176/m293;v02675/m262 v03163/m293;v02945/m26\
      5 v03372/m298;v02840/m265 v03356/m297;v02819/m266 v03286/m298;v02979/m266 v03422/m298;v0\
      2958/m266 v03409/m298;v00358/m15;v00919/m242 v01494/m269;v03843/m303 v04138/m316 v04138/\
      m326 v04383/m336;v00324/m14;v00900/m241 v01477/m269;v03839/m302 v04132/m316 v04132/m326 \
      v04377/m336;v00919/m244 v01477/m270;v03843/m305 v04132/m317 v04138/m327 v04377/m337;v003\
      49/m15;v01874/m248 v02580/m276;v00907/m242 v01484/m269;v04757/m309 v05497/m320 v07103/m3\
      30 v07631/m341;v00318/m14;v01982/m247 v02601/m276;v00893/m243 v01463/m269;v04789/m308 v0\
      5504/m320 v07109/m330 v07637/m341;v00905/m244 v01463/m270;v04795/m309 v05511/m320 v07109\
      /m331 v07637/m342;v01927/m248 v02614/m277;v04802/m309 v05532/m320 v07123/m330 v07644/m34\
      1;v02445/m251 v02834/m279;v04858/m312 v05698/m322 v07302/m333 v07879/m344;v02457/m252 v0\
      2855/m279;v04863/m313 v05705/m322 v07308/m333 v07885/m344"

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

end EN.Certificate.ReplayGluingRows.Block016.Rows016From000

end
