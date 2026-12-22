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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0006843
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042486
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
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
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock018.B0003 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows032From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 036 starting at column 000. -/
noncomputable def Row036From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00042;v00179;v00132;v00763;v00155;v00784;v00209;v00800;v0\
    0361;v00923;v00302;v00890;v00326;v00902;v00923;v00396;v00939;v00510;v01306;v00488;v01290;v0132\
    7"

/-- The serialization and relabeling witnesses for row 036 from column 000. -/
noncomputable def Row036From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00042/m1;v00179/m13;v00132/m4;v00763/m239;v00155/m7;v0078\
    4/m240;v00209/m13;v00800/m239;v00361/m14;v00923/m241;v00302/m14;v00890/m241;v00326/m15;v00902/\
    m242;v00923/m243;v00396/m14;v00939/m241;v00510/m16;v01306/m345;v00488/m20;v01290/m346;v01327/m\
    346"

/-- The block column at an offset from column 000 in row 036. -/
noncomputable def Row036From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 036 from column 000. -/
def Row036From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 36) (Row036From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row036From000Witnesses[j.val]?.getD []) (Row036From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 036 from column 000. -/
abbrev Row036From000Claim (j : Fin 58) : Prop := Row036From000Test j = true

theorem Row036From000Tail : ∀ j : Fin 22, Row036From000Claim (indexAfter (n := 58) 36 j) := by
  exact RowCheck000325.sound (fun j : Fin 22 => Row036From000Test (indexAfter (n := 58) 36 j))
    (by checked_rfl)

theorem Row036From000Check : ∀ j : Fin 58, 36 ≤ j.val + 0 → Row036From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 36) Row036From000Tail j hupper


theorem Row036From000OK (j : Fin 58) (hupper : 36 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 36).val] = some F ∧
      decodeFlag root block.flags[(Row036From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row036From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row036From000Check j hupper)



/-- The pattern keys and flag relabelings for row 037 starting at column 000. -/
noncomputable def Row037From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00759 v01847;v00763 v01290;v03875 v04496 v04993 v06213;v\
    00784 v01306;v03881 v04502 v05000 v06220;v00779 v01884;v03880 v04508 v05006 v06255;v01161 v020\
    85;v03985 v04577 v05517 v06681;v01118 v02048;v03972 v04565 v05496 v06661;v01140 v02064;v03978 \
    v04570 v05510 v06667;v03985 v04577 v05503 v06674;v01134 v02106;v03991 v04583 v05531 v06709;v01\
    339 v02701;v05000 v06220 v09753 v10287;v01281 v02625;v04993 v06213 v09746 v10280;v05007 v0622\
    7 v09753 v10287"

/-- The serialization and relabeling witnesses for row 037 from column 000. -/
noncomputable def Row037From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00759/m253 v01847/m281;v00763/m239 v01290/m267;v03875/m1\
    242 v04496/m1255 v04993/m1276 v06213/m1285;v00784/m240 v01306/m268;v03881/m1241 v04502/m1257 v\
    05000/m1275 v06220/m1285;v00779/m254 v01884/m282;v03880/m1243 v04508/m1256 v05006/m1276 v06255\
    /m1285;v01161/m255 v02085/m283;v03985/m1247 v04577/m1262 v05517/m1278 v06681/m1287;v01118/m25\
    6 v02048/m283;v03972/m1247 v04565/m1262 v05496/m1278 v06661/m1287;v01140/m255 v02064/m283;v039\
    78/m1247 v04570/m1262 v05510/m1278 v06667/m1287;v03985/m1248 v04577/m1264 v05503/m1278 v06674/\
    m1287;v01134/m256 v02106/m283;v03991/m1247 v04583/m1262 v05531/m1278 v06709/m1287;v01339/m259 \
    v02701/m291;v05000/m1252 v06220/m1272 v09753/m1281 v10287/m1291;v01281/m259 v02625/m291;v04993\
    /m1253 v06213/m1272 v09746/m1283 v10280/m1292;v05007/m1252 v06227/m1272 v09753/m1282 v10287/m1\
    292"

/-- The block column at an offset from column 000 in row 037. -/
noncomputable def Row037From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 037 from column 000. -/
def Row037From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 37) (Row037From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row037From000Witnesses[j.val]?.getD []) (Row037From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 037 from column 000. -/
abbrev Row037From000Claim (j : Fin 58) : Prop := Row037From000Test j = true

theorem Row037From000Tail : ∀ j : Fin 21, Row037From000Claim (indexAfter (n := 58) 37 j) := by
  exact RowCheck000325.sound (fun j : Fin 21 => Row037From000Test (indexAfter (n := 58) 37 j))
    (by checked_rfl)

theorem Row037From000Check : ∀ j : Fin 58, 37 ≤ j.val + 0 → Row037From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 37) Row037From000Tail j hupper


theorem Row037From000OK (j : Fin 58) (hupper : 37 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 37).val] = some F ∧
      decodeFlag root block.flags[(Row037From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row037From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row037From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block018.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows032From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 038 starting at column 000. -/
noncomputable def Row038From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00732 v00946;v03798 v04071 v04755 v05542;v00743 v00909;\
    v03804 v04083 v04762 v05549;v00800 v01348;v03809 v04089 v04774 v05577;v00923 v01575;v03847 v04\
    165 v04872 v05755;v00890 v01538;v03837 v04153 v04856 v05743;v00902 v01480;v03841 v04135 v0486\
    5 v05707;v03847 v04165 v04861 v05749;v00939 v01596;v03852 v04171 v04878 v05776;v01306 v01723;v\
    04076 v04327 v07253 v07789;v01290 v01707;v04071 v04321 v07248 v07783;v04083 v04333 v07228 v077\
    57"

/-- The serialization and relabeling witnesses for row 038 from column 000. -/
noncomputable def Row038From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00732/m30 v00946/m61;v03798/m1142 v04071/m1158 v04755/m\
    1171 v05542/m1183;v00743/m34 v00909/m62;v03804/m1145 v04083/m1160 v04762/m1172 v05549/m1183;v0\
    0800/m49 v01348/m67;v03809/m1142 v04089/m1158 v04774/m1171 v05577/m1183;v00923/m51 v01575/m69;\
    v03847/m1147 v04165/m1162 v04872/m1173 v05755/m1184;v00890/m51 v01538/m69;v03837/m1147 v04153/\
    m1162 v04856/m1173 v05743/m1184;v00902/m52 v01480/m69;v03841/m1149 v04135/m1162 v04865/m1178 v\
    05707/m1185;v03847/m1151 v04165/m1164 v04861/m1176 v05749/m1185;v00939/m51 v01596/m69;v03852/m\
    1147 v04171/m1162 v04878/m1173 v05776/m1184;v01306/m55 v01723/m71;v04076/m1154 v04327/m1166 v0\
    7253/m1179 v07789/m1186;v01290/m56 v01707/m73;v04071/m1156 v04321/m1168 v07248/m1181 v07783/m1\
    187;v04083/m1157 v04333/m1168 v07228/m1182 v07757/m1187"

/-- The block column at an offset from column 000 in row 038. -/
noncomputable def Row038From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 038 from column 000. -/
def Row038From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 38) (Row038From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row038From000Witnesses[j.val]?.getD []) (Row038From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 038 from column 000. -/
abbrev Row038From000Claim (j : Fin 58) : Prop := Row038From000Test j = true

theorem Row038From000Tail : ∀ j : Fin 20, Row038From000Claim (indexAfter (n := 58) 38 j) := by
  exact RowCheck000325.sound (fun j : Fin 20 => Row038From000Test (indexAfter (n := 58) 38 j))
    (by checked_rfl)

theorem Row038From000Check : ∀ j : Fin 58, 38 ≤ j.val + 0 → Row038From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 38) Row038From000Tail j hupper


theorem Row038From000OK (j : Fin 58) (hupper : 38 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 38).val] = some F ∧
      decodeFlag root block.flags[(Row038From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row038From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row038From000Check j hupper)



/-- The pattern keys and flag relabelings for row 039 starting at column 000. -/
noncomputable def Row039From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15956 v16140 v16260 v16550 v16260 v16550 v18277 v1870\
    9 v16398 v21692 v18019 v22190 v18019 v22190 v25641 v26292;v03804 v04076 v04762 v05500;v15957 v\
    16141 v16261 v16551 v16262 v16552 v18278 v18710 v16400 v21686 v18020 v22182 v18021 v22191 v256\
    42 v26284;v03880 v04508 v04999 v06234;v15958 v16142 v16264 v16556 v16263 v16553 v18280 v18713 \
    v16399 v21695 v18024 v22197 v18023 v22195 v25644 v26296;v03985 v04577 v05240 v06479;v15977 v16\
    154 v16350 v16619 v16307 v16589 v18310 v18749 v16747 v21717 v18256 v22368 v18159 v22292 v2569\
    9 v26347;v03972 v04565 v05219 v06465;v15975 v16152 v16347 v16616 v16304 v16587 v18307 v18746 v\
    16744 v21715 v18252 v22365 v18155 v22290 v25695 v26346;v03978 v04570 v05226 v06416;v15976 v161\
    53 v16349 v16617 v16305 v16580 v18299 v18737 v16746 v21716 v18255 v22366 v18157 v22282 v25698 \
    v26319;v15977 v16154 v16348 v16618 v16307 v16589 v18308 v18747 v16745 v21709 v18253 v22358 v18\
    158 v22291 v25696 v26329;v03991 v04583 v05247 v06486;v15978 v16155 v16352 v16623 v16308 v1659\
    0 v18311 v18751 v16748 v21719 v18258 v22373 v18160 v22295 v25700 v26350;v05000 v06220 v07419 v\
    07833;v16261 v16551 v18278 v18710 v17057 v17322 v20207 v20465 v22082 v25165 v27475 v28545 v247\
    59 v25374 v29711 v30009;v04993 v06213 v07412 v07826;v16260 v16550 v18277 v18709 v17056 v17321 \
    v20205 v20463 v22079 v25164 v27474 v28543 v24756 v25372 v29709 v30008;v16262 v16552 v18278 v18\
    710 v17058 v17323 v20206 v20464 v22084 v25156 v27466 v28534 v24758 v25373 v29700 v29990"

/-- The serialization and relabeling witnesses for row 039 from column 000. -/
noncomputable def Row039From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15956/m1401 v16140/m1410 v16260/m1420 v16550/m142\
      4 v16260/m1429 v16550/m1434 v18277/m1439 v18709/m1442 v16398/m1445 v21692/m1452 v18019/m\
      1460 v22190/m1464 v18019/m1468 v22190/m1471 v25641/m1474 v26292/m1479;v03804/m1370 v0407\
      6/m1378 v04762/m1392 v05500/m1397;v15957/m1404 v16141/m1413 v16261/m1420 v16551/m1424 v1\
      6262/m1430 v16552/m1435 v18278/m1439 v18710/m1442 v16400/m1446 v21686/m1453 v18020/m146\
      0 v22182/m1464 v18021/m1468 v22191/m1471 v25642/m1475 v26284/m1479;v03880/m1374 v04508/m\
      1385 v04999/m1394 v06234/m1398;v15958/m1403 v16142/m1412 v16264/m1420 v16556/m1424 v1626\
      3/m1429 v16553/m1434 v18280/m1439 v18713/m1442 v16399/m1447 v21695/m1454 v18024/m1460 v2\
      2197/m1464 v18023/m1468 v22195/m1471 v25644/m1475 v26296/m1479;v03985/m1375 v04577/m138\
      6 v05240/m1395 v06479/m1399;v15977/m1405 v16154/m1414 v16350/m1421 v16619/m1425 v16307/m\
      1431 v16589/m1436 v18310/m1440 v18749/m1443 v16747/m1448 v21717/m1455 v18256/m1461 v2236\
      8/m1465 v18159/m1469 v22292/m1472 v25699/m1476 v26347/m1480;v03972/m1375 v04565/m1386 v0\
      5219/m1395 v06465/m1399;v15975/m1405 v16152/m1414 v16347/m1421 v16616/m1425 v16304/m143\
      1 v16587/m1436 v18307/m1440 v18746/m1443 v16744/m1448 v21715/m1455 v18252/m1461 v22365/m\
      1465 v18155/m1469 v22290/m1472 v25695/m1476 v26346/m1480;v03978/m1375 v04570/m1386 v0522\
      6/m1395 v06416/m1399;v15976/m1405 v16153/m1414 v16349/m1421 v16617/m1425 v16305/m1431 v1\
      6580/m1436 v18299/m1440 v18737/m1443 v16746/m1448 v21716/m1455 v18255/m1461 v22366/m146\
      5 v18157/m1469 v22282/m1472 v25698/m1476 v26319/m1480;v15977/m1407 v16154/m1417 v16348/m\
      1421 v16618/m1425 v16307/m1432 v16589/m1437 v18308/m1440 v18747/m1443 v16745/m1449 v2170\
      9/m1456 v18253/m1461 v22358/m1465 v18158/m1469 v22291/m1472 v25696/m1476 v26329/m1480;v0\
      3991/m1375 v04583/m1386 v05247/m1395 v06486/m1399;v15978/m1405 v16155/m1414 v16352/m142\
      1 v16623/m1425 v16308/m1431 v16590/m1436 v18311/m1440 v18751/m1443 v16748/m1448 v21719/m\
      1455 v18258/m1461 v22373/m1465 v18160/m1469 v22295/m1472 v25700/m1476 v26350/m1480;v0500\
      0/m1376 v06220/m1388 v07419/m1396 v07833/m1400;v16261/m1408 v16551/m1418 v18278/m1422 v1\
      8710/m1427 v17057/m1433 v17322/m1438 v20207/m1441 v20465/m1444 v22082/m1450 v25165/m145\
      8 v27475/m1463 v28545/m1467 v24759/m1470 v25374/m1473 v29711/m1478 v30009/m1481;v04993/m\
      1377 v06213/m1388 v07412/m1396 v07826/m1400;v16260/m1408 v16550/m1418 v18277/m1423 v1870\
      9/m1428 v17056/m1433 v17321/m1438 v20205/m1441 v20463/m1444 v22079/m1450 v25164/m1458 v2\
      7474/m1463 v28543/m1467 v24756/m1470 v25372/m1473 v29709/m1478 v30008/m1481;v16262/m140\
      9 v16552/m1419 v18278/m1423 v18710/m1428 v17058/m1433 v17323/m1438 v20206/m1441 v20464/m\
      1444 v22084/m1451 v25156/m1459 v27466/m1463 v28534/m1467 v24758/m1470 v25373/m1473 v2970\
      0/m1478 v29990/m1481"

/-- The block column at an offset from column 000 in row 039. -/
noncomputable def Row039From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 039 from column 000. -/
def Row039From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 39) (Row039From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row039From000Witnesses[j.val]?.getD []) (Row039From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 039 from column 000. -/
abbrev Row039From000Claim (j : Fin 58) : Prop := Row039From000Test j = true

theorem Row039From000Tail : ∀ j : Fin 19, Row039From000Claim (indexAfter (n := 58) 39 j) := by
  exact RowCheck000325.sound (fun j : Fin 19 => Row039From000Test (indexAfter (n := 58) 39 j))
    (by checked_rfl)

theorem Row039From000Check : ∀ j : Fin 58, 39 ≤ j.val + 0 → Row039From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 39) Row039From000Tail j hupper


theorem Row039From000OK (j : Fin 58) (hupper : 39 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 39).val] = some F ∧
      decodeFlag root block.flags[(Row039From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row039From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row039From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block018.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows040From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 040 starting at column 000. -/
noncomputable def Row040From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00739 v00894;v03821 v04082 v04793 v05507;v00858 v0136\
    8;v03827 v04094 v04807 v05535;v00967 v01574;v03862 v04164 v04871 v05715;v00923 v01554;v03847 v\
    04158 v04861 v05701;v00922 v01479;v03846 v04134 v04860 v05695;v03862 v04164 v04866 v05708;v009\
    83 v01616;v03867 v04176 v04883 v05736;v01326 v01722;v04082 v04326 v07227 v07724;v01327 v01723;\
    v04083 v04327 v07228 v07725;v04106 v04332 v07222 v07718"

/-- The serialization and relabeling witnesses for row 040 from column 000. -/
noncomputable def Row040From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00739/m35 v00894/m59;v03821/m1146 v04082/m1161 v04793\
    /m1171 v05507/m1183;v00858/m50 v01368/m68;v03827/m1144 v04094/m1159 v04807/m1171 v05535/m1183;\
    v00967/m52 v01574/m70;v03862/m1149 v04164/m1163 v04871/m1177 v05715/m1184;v00923/m53 v01554/m7\
    0;v03847/m1150 v04158/m1163 v04861/m1175 v05701/m1184;v00922/m54 v01479/m70;v03846/m1152 v0413\
    4/m1163 v04860/m1178 v05695/m1185;v03862/m1482 v04164/m1165 v04866/m1177 v05708/m1184;v00983/m\
    54 v01616/m70;v03867/m1152 v04176/m1163 v04883/m1177 v05736/m1184;v01326/m55 v01722/m72;v04082\
    /m1154 v04326/m1167 v07227/m1179 v07724/m1186;v01327/m56 v01723/m75;v04083/m1156 v04327/m1170 \
    v07228/m1181 v07725/m1187;v04106/m1154 v04332/m1169 v07222/m1179 v07718/m1186"

/-- The block column at an offset from column 000 in row 040. -/
noncomputable def Row040From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 040 from column 000. -/
def Row040From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 40) (Row040From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row040From000Witnesses[j.val]?.getD []) (Row040From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 040 from column 000. -/
abbrev Row040From000Claim (j : Fin 58) : Prop := Row040From000Test j = true

theorem Row040From000Tail : ∀ j : Fin 18, Row040From000Claim (indexAfter (n := 58) 40 j) := by
  exact RowCheck000325.sound (fun j : Fin 18 => Row040From000Test (indexAfter (n := 58) 40 j))
    (by checked_rfl)

theorem Row040From000Check : ∀ j : Fin 58, 40 ≤ j.val + 0 → Row040From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 40) Row040From000Tail j hupper


theorem Row040From000OK (j : Fin 58) (hupper : 40 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 40).val] = some F ∧
      decodeFlag root block.flags[(Row040From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row040From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row040From000Check j hupper)



/-- The pattern keys and flag relabelings for row 041 starting at column 000. -/
noncomputable def Row041From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15960 v16145 v16267 v16558 v16267 v16558 v18283 v187\
    16 v16409 v21687 v18028 v22183 v18028 v22183 v25648 v26283;v03896 v04531 v05029 v06276;v15961 \
    v16146 v16274 v16568 v16268 v16559 v18287 v18721 v16405 v21690 v18037 v22204 v18030 v22187 v25\
    651 v26290;v04035 v04606 v05317 v06521;v15985 v16159 v16366 v16630 v16318 v16595 v18323 v1876\
    4 v16754 v21711 v18263 v22375 v18167 v22275 v25707 v26339;v03985 v04577 v05233 v06472;v15977 v\
    16154 v16350 v16619 v16306 v16588 v18309 v18748 v16745 v21709 v18254 v22367 v18156 v22273 v256\
    97 v26338;v04010 v04577 v05275 v06423;v15981 v16154 v16361 v16619 v16312 v16581 v18301 v18739 \
    v16753 v21709 v18262 v22367 v18165 v22272 v25706 v26318;v15985 v16159 v16356 v16625 v16318 v16\
    595 v18316 v18756 v16752 v21710 v18255 v22359 v18166 v22274 v25698 v26328;v04042 v04612 v0532\
    4 v06528;v15986 v16160 v16368 v16633 v16319 v16596 v18324 v18766 v16755 v21713 v18265 v22379 v\
    18168 v22278 v25708 v26342;v05025 v06269 v07450 v07852;v16267 v16558 v18284 v18717 v17063 v173\
    29 v20219 v20479 v22099 v25158 v27483 v28553 v24767 v25365 v29719 v30001;v05007 v06227 v07419 \
    v07833;v16262 v16552 v18279 v18711 v17057 v17322 v20207 v20465 v22084 v25156 v27476 v28544 v24\
    757 v25363 v29710 v30000;v16272 v16564 v18284 v18717 v17064 v17330 v20213 v20472 v22105 v2515\
    7 v27468 v28535 v24766 v25364 v29701 v29989"

/-- The serialization and relabeling witnesses for row 041 from column 000. -/
noncomputable def Row041From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15960/m1502 v16145/m1512 v16267/m1523 v16558/m1528 v\
    16267/m1430 v16558/m1435 v18283/m1439 v18716/m1442 v16409/m1445 v21687/m1452 v18028/m1460 v221\
    83/m1464 v18028/m1468 v22183/m1471 v25648/m1474 v26283/m1479;v03896/m1374 v04531/m1487 v05029/\
    m1394 v06276/m1398;v15961/m1501 v16146/m1511 v16274/m1523 v16568/m1528 v16268/m1429 v16559/m14\
    34 v18287/m1543 v18721/m1547 v16405/m1447 v21690/m1454 v18037/m1460 v22204/m1464 v18030/m1468 \
    v22187/m1471 v25651/m1474 v26290/m1579;v04035/m1375 v04606/m1386 v05317/m1395 v06521/m1399;v15\
    985/m1405 v16159/m1414 v16366/m1421 v16630/m1425 v16318/m1431 v16595/m1436 v18323/m1440 v18764\
    /m1443 v16754/m1448 v21711/m1455 v18263/m1461 v22375/m1465 v18167/m1469 v22275/m1472 v25707/m1\
    476 v26339/m1480;v03985/m1483 v04577/m1488 v05233/m1395 v06472/m1399;v15977/m1503 v16154/m151\
    3 v16350/m1524 v16619/m1529 v16306/m1431 v16588/m1436 v18309/m1440 v18748/m1443 v16745/m1448 v\
    21709/m1455 v18254/m1461 v22367/m1465 v18156/m1469 v22273/m1472 v25697/m1476 v26338/m1480;v040\
    10/m1483 v04577/m1489 v05275/m1395 v06423/m1399;v15981/m1503 v16154/m1514 v16361/m1524 v16619/\
    m1530 v16312/m1431 v16581/m1436 v18301/m1440 v18739/m1443 v16753/m1448 v21709/m1457 v18262/m14\
    61 v22367/m1466 v18165/m1469 v22272/m1472 v25706/m1476 v26318/m1480;v15985/m1504 v16159/m1515 \
    v16356/m1524 v16625/m1529 v16318/m1432 v16595/m1437 v18316/m1440 v18756/m1443 v16752/m1448 v21\
    710/m1455 v18255/m1462 v22359/m1465 v18166/m1469 v22274/m1472 v25698/m1477 v26328/m1480;v04042\
    /m1483 v04612/m1488 v05324/m1395 v06528/m1399;v15986/m1503 v16160/m1513 v16368/m1524 v16633/m1\
    529 v16319/m1431 v16596/m1436 v18324/m1440 v18766/m1443 v16755/m1448 v21713/m1455 v18265/m146\
    1 v22379/m1465 v18168/m1469 v22278/m1472 v25708/m1476 v26342/m1480;v05025/m1376 v06269/m1388 v\
    07450/m1396 v07852/m1400;v16267/m1408 v16558/m1418 v18284/m1422 v18717/m1427 v17063/m1433 v173\
    29/m1438 v20219/m1441 v20479/m1444 v22099/m1450 v25158/m1458 v27483/m1463 v28553/m1467 v24767/\
    m1470 v25365/m1473 v29719/m1478 v30001/m1481;v05007/m1376 v06227/m1388 v07419/m1496 v07833/m14\
    99;v16262/m1408 v16552/m1418 v18279/m1423 v18711/m1428 v17057/m1537 v17322/m1541 v20207/m1545 \
    v20465/m1549 v22084/m1450 v25156/m1458 v27476/m1463 v28544/m1467 v24757/m1470 v25363/m1473 v29\
    710/m1478 v30000/m1481;v16272/m1408 v16564/m1418 v18284/m1423 v18717/m1428 v17064/m1537 v17330\
    /m1541 v20213/m1545 v20472/m1549 v22105/m1450 v25157/m1458 v27468/m1463 v28535/m1467 v24766/m1\
    470 v25364/m1473 v29701/m1478 v29989/m1481"

/-- The block column at an offset from column 000 in row 041. -/
noncomputable def Row041From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 041 from column 000. -/
def Row041From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 41) (Row041From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row041From000Witnesses[j.val]?.getD []) (Row041From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 041 from column 000. -/
abbrev Row041From000Claim (j : Fin 58) : Prop := Row041From000Test j = true

theorem Row041From000Tail : ∀ j : Fin 17, Row041From000Claim (indexAfter (n := 58) 41 j) := by
  exact RowCheck000325.sound (fun j : Fin 17 => Row041From000Test (indexAfter (n := 58) 41 j))
    (by checked_rfl)

theorem Row041From000Check : ∀ j : Fin 58, 41 ≤ j.val + 0 → Row041From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 41) Row041From000Tail j hupper


theorem Row041From000OK (j : Fin 58) (hupper : 41 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 41).val] = some F ∧
      decodeFlag root block.flags[(Row041From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row041From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row041From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block018.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows040From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 042 starting at column 000. -/
noncomputable def Row042From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00833 v01990;v03891 v04548 v05024 v06360;v01270 v02\
    201;v04049 v04619 v05629 v06753;v01155 v02127;v03997 v04589 v05524 v06688;v01237 v02148;v0402\
    2 v04595 v05601 v06695;v04049 v04619 v05566 v06728;v01197 v02238;v04061 v04630 v05657 v06792;v\
    01397 v02756;v05036 v06297 v09773 v10332;v01318 v02646;v05006 v06255 v09750 v10299;v05054 v063\
    32 v09784 v10346"

/-- The serialization and relabeling witnesses for row 042 from column 000. -/
noncomputable def Row042From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00833/m253 v01990/m281;v03891/m1242 v04548/m1255 v0\
    5024/m1276 v06360/m1285;v01270/m256 v02201/m283;v04049/m1247 v04619/m1262 v05629/m1278 v06753/\
    m1287;v01155/m256 v02127/m283;v03997/m1247 v04589/m1262 v05524/m1278 v06688/m1287;v01237/m255 \
    v02148/m284;v04022/m1247 v04595/m1263 v05601/m1278 v06695/m1288;v04049/m1248 v04619/m1264 v055\
    66/m1278 v06728/m1287;v01197/m256 v02238/m283;v04061/m1247 v04630/m1262 v05657/m1278 v06792/m1\
    287;v01397/m259 v02756/m291;v05036/m1252 v06297/m1272 v09773/m1283 v10332/m1291;v01318/m259 v0\
    2646/m291;v05006/m1253 v06255/m1272 v09750/m1283 v10299/m1291;v05054/m1253 v06332/m1272 v09784\
    /m1283 v10346/m1292"

/-- The block column at an offset from column 000 in row 042. -/
noncomputable def Row042From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 042 from column 000. -/
def Row042From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 42) (Row042From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row042From000Witnesses[j.val]?.getD []) (Row042From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 042 from column 000. -/
abbrev Row042From000Claim (j : Fin 58) : Prop := Row042From000Test j = true

theorem Row042From000Tail : ∀ j : Fin 16, Row042From000Claim (indexAfter (n := 58) 42 j) := by
  exact RowCheck000325.sound (fun j : Fin 16 => Row042From000Test (indexAfter (n := 58) 42 j))
    (by checked_rfl)

theorem Row042From000Check : ∀ j : Fin 58, 42 ≤ j.val + 0 → Row042From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 42) Row042From000Tail j hupper


theorem Row042From000OK (j : Fin 58) (hupper : 42 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 42).val] = some F ∧
      decodeFlag root block.flags[(Row042From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row042From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row042From000Check j hupper)



/-- The pattern keys and flag relabelings for row 043 starting at column 000. -/
noncomputable def Row043From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15963 v16149 v16277 v16572 v16277 v16572 v18294 v1\
    8732 v16404 v21705 v18046 v22222 v18046 v22222 v25660 v26313;v04049 v04619 v05359 v06584;v1598\
    7 v16161 v16367 v16631 v16325 v16605 v18331 v18774 v16765 v21725 v18269 v22383 v18187 v22310 v\
    25715 v26359;v03997 v04589 v05254 v06507;v15979 v16156 v16351 v16620 v16309 v16593 v18313 v187\
    53 v16749 v21720 v18257 v22371 v18161 v22297 v25701 v26352;v04022 v04595 v05296 v06458;v15983 \
    v16157 v16362 v16621 v16315 v16586 v18305 v18744 v16761 v21721 v18266 v22372 v18176 v22289 v25\
    711 v26325;v15987 v16161 v16357 v16626 v16325 v16605 v18320 v18761 v16756 v21714 v18259 v2236\
    3 v18182 v22304 v25703 v26335;v04061 v04630 v05380 v06612;v15989 v16163 v16371 v16637 v16328 v\
    16609 v18335 v18783 v16768 v21730 v18272 v22394 v18191 v22322 v25718 v26374;v05036 v06297 v074\
    68 v07859;v16269 v16562 v18285 v18719 v17068 v17335 v20223 v20484 v22093 v25176 v27488 v28566 \
    v24784 v25389 v29732 v30018;v05006 v06255 v07437 v07839;v16264 v16556 v18280 v18713 v17061 v17\
    327 v20210 v20469 v22081 v25170 v27481 v28551 v24763 v25379 v29717 v30013;v16274 v16568 v1828\
    7 v18721 v17072 v17340 v20216 v20476 v22095 v25163 v27473 v28542 v24778 v25385 v29708 v29997"

/-- The serialization and relabeling witnesses for row 043 from column 000. -/
noncomputable def Row043From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15963/m1401 v16149/m1410 v16277/m1420 v16572/m142\
    4 v16277/m1429 v16572/m1434 v18294/m1439 v18732/m1442 v16404/m1445 v21705/m1452 v18046/m1460 v\
    22222/m1464 v18046/m1468 v22222/m1471 v25660/m1474 v26313/m1479;v04049/m1375 v04619/m1386 v053\
    59/m1395 v06584/m1399;v15987/m1405 v16161/m1414 v16367/m1421 v16631/m1425 v16325/m1431 v16605/\
    m1436 v18331/m1440 v18774/m1443 v16765/m1448 v21725/m1455 v18269/m1461 v22383/m1465 v18187/m14\
    69 v22310/m1472 v25715/m1476 v26359/m1480;v03997/m1375 v04589/m1386 v05254/m1395 v06507/m1399;\
    v15979/m1405 v16156/m1414 v16351/m1421 v16620/m1425 v16309/m1431 v16593/m1436 v18313/m1440 v18\
    753/m1443 v16749/m1448 v21720/m1455 v18257/m1461 v22371/m1465 v18161/m1469 v22297/m1472 v25701\
    /m1476 v26352/m1480;v04022/m1375 v04595/m1387 v05296/m1395 v06458/m1399;v15983/m1405 v16157/m1\
    416 v16362/m1421 v16621/m1426 v16315/m1431 v16586/m1436 v18305/m1440 v18744/m1443 v16761/m144\
    8 v21721/m1457 v18266/m1462 v22372/m1466 v18176/m1469 v22289/m1472 v25711/m1477 v26325/m1480;v\
    15987/m1407 v16161/m1417 v16357/m1421 v16626/m1425 v16325/m1432 v16605/m1437 v18320/m1440 v187\
    61/m1443 v16756/m1449 v21714/m1456 v18259/m1462 v22363/m1465 v18182/m1469 v22304/m1472 v25703/\
    m1477 v26335/m1480;v04061/m1375 v04630/m1386 v05380/m1395 v06612/m1399;v15989/m1405 v16163/m14\
    14 v16371/m1421 v16637/m1425 v16328/m1431 v16609/m1436 v18335/m1440 v18783/m1443 v16768/m1448 \
    v21730/m1455 v18272/m1461 v22394/m1465 v18191/m1469 v22322/m1472 v25718/m1476 v26374/m1480;v05\
    036/m1376 v06297/m1388 v07468/m1396 v07859/m1400;v16269/m1408 v16562/m1418 v18285/m1422 v18719\
    /m1427 v17068/m1433 v17335/m1438 v20223/m1441 v20484/m1444 v22093/m1450 v25176/m1458 v27488/m1\
    463 v28566/m1467 v24784/m1470 v25389/m1473 v29732/m1478 v30018/m1481;v05006/m1377 v06255/m138\
    8 v07437/m1396 v07839/m1400;v16264/m1408 v16556/m1418 v18280/m1422 v18713/m1427 v17061/m1433 v\
    17327/m1438 v20210/m1441 v20469/m1444 v22081/m1450 v25170/m1458 v27481/m1463 v28551/m1467 v247\
    63/m1470 v25379/m1473 v29717/m1478 v30013/m1481;v16274/m1409 v16568/m1419 v18287/m1423 v18721/\
    m1428 v17072/m1433 v17340/m1438 v20216/m1441 v20476/m1444 v22095/m1451 v25163/m1459 v27473/m14\
    63 v28542/m1467 v24778/m1470 v25385/m1473 v29708/m1478 v29997/m1481"

/-- The block column at an offset from column 000 in row 043. -/
noncomputable def Row043From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 043 from column 000. -/
def Row043From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 43) (Row043From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row043From000Witnesses[j.val]?.getD []) (Row043From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 043 from column 000. -/
abbrev Row043From000Claim (j : Fin 58) : Prop := Row043From000Test j = true

theorem Row043From000Tail : ∀ j : Fin 15, Row043From000Claim (indexAfter (n := 58) 43 j) := by
  exact RowCheck000325.sound (fun j : Fin 15 => Row043From000Test (indexAfter (n := 58) 43 j))
    (by checked_rfl)

theorem Row043From000Check : ∀ j : Fin 58, 43 ≤ j.val + 0 → Row043From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 43) Row043From000Tail j hupper


theorem Row043From000OK (j : Fin 58) (hupper : 43 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 43).val] = some F ∧
      decodeFlag root block.flags[(Row043From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row043From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row043From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block018.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows040From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 044 starting at column 000. -/
noncomputable def Row044From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01635 v02371;v04185 v04673 v05784 v06946;v01498 v\
    02323;v04143 v04657 v05718 v06881;v01577 v02323;v04167 v04657 v05758 v06881;v04190 v04677 v057\
    58 v06921;v01656 v02387;v04197 v04683 v05796 v06965;v02640 v03233;v05545 v06715 v09910 v10536;\
    v02585 v03146;v05503 v06674 v09868 v10487;v05559 v06721 v09917 v10543"

/-- The serialization and relabeling witnesses for row 044 from column 000. -/
noncomputable def Row044From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01635/m257 v02371/m285;v04185/m1249 v04673/m1265 \
    v05784/m1279 v06946/m1289;v01498/m257 v02323/m285;v04143/m1249 v04657/m1265 v05718/m1279 v0688\
    1/m1289;v01577/m258 v02323/m288;v04167/m1250 v04657/m1268 v05758/m1280 v06881/m1290;v04190/m12\
    49 v04677/m1265 v05758/m1279 v06921/m1289;v01656/m258 v02387/m286;v04197/m1250 v04683/m1266 v0\
    5796/m1279 v06965/m1289;v02640/m261 v03233/m292;v05545/m1254 v06715/m1273 v09910/m1284 v10536/\
    m1293;v02585/m261 v03146/m292;v05503/m1254 v06674/m1273 v09868/m1284 v10487/m1293;v05559/m125\
    4 v06721/m1273 v09917/m1284 v10543/m1293"

/-- The block column at an offset from column 000 in row 044. -/
noncomputable def Row044From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 044 from column 000. -/
def Row044From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 44) (Row044From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row044From000Witnesses[j.val]?.getD []) (Row044From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 044 from column 000. -/
abbrev Row044From000Claim (j : Fin 58) : Prop := Row044From000Test j = true

theorem Row044From000Tail : ∀ j : Fin 14, Row044From000Claim (indexAfter (n := 58) 44 j) := by
  exact RowCheck000325.sound (fun j : Fin 14 => Row044From000Test (indexAfter (n := 58) 44 j))
    (by checked_rfl)

theorem Row044From000Check : ∀ j : Fin 58, 44 ≤ j.val + 0 → Row044From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 44) Row044From000Tail j hupper


theorem Row044From000OK (j : Fin 58) (hupper : 44 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 44).val] = some F ∧
      decodeFlag root block.flags[(Row044From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row044From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row044From000Check j hupper)



/-- The pattern keys and flag relabelings for row 045 starting at column 000. -/
noncomputable def Row045From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16010 v16171 v16390 v16661 v16390 v16661 v18365 \
    v18816 v16852 v21745 v18365 v22467 v18365 v22467 v25733 v26410;v04143 v04657 v05718 v06881;v16\
    003 v16168 v16380 v16651 v16380 v16651 v18355 v18804 v16837 v21741 v18348 v22455 v18348 v2245\
    5 v25729 v26405;v04167 v04657 v05718 v06835;v16007 v16168 v16386 v16651 v16380 v16644 v18348 v\
    18796 v16848 v21741 v18360 v22455 v18355 v22447 v25729 v26387;v16011 v16172 v16386 v16657 v163\
    91 v16662 v18360 v18810 v16843 v21736 v18348 v22439 v18360 v22462 v25729 v26397;v04197 v04683 \
    v05789 v06953;v16012 v16173 v16393 v16665 v16392 v16663 v18366 v18818 v16853 v21747 v18367 v22\
    471 v18366 v22470 v25734 v26413;v05545 v06715 v07787 v08112;v16354 v16624 v18315 v18755 v1717\
    9 v17399 v20296 v20574 v24578 v25254 v27662 v28813 v25004 v25506 v29840 v30109;v05503 v06674 v\
    07729 v08084;v16348 v16618 v18308 v18747 v17168 v17393 v20285 v20561 v24564 v25248 v27647 v287\
    98 v24990 v25492 v29833 v30101;v16356 v16625 v18316 v18756 v17181 v17401 v20291 v20568 v24572 \
    v25241 v27638 v28779 v24998 v25500 v29824 v30082"

/-- The serialization and relabeling witnesses for row 045 from column 000. -/
noncomputable def Row045From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16010/m1505 v16171/m1516 v16390/m1525 v1666\
      1/m1531 v16390/m1534 v16661/m1539 v18365/m1544 v18816/m1548 v16852/m1551 v21745/m1556 v1\
      8365/m1562 v22467/m1565 v18365/m1568 v22467/m1570 v25733/m1575 v26410/m1580;v04143/m148\
      4 v04657/m1490 v05718/m1494 v06881/m1498;v16003/m1505 v16168/m1516 v16380/m1525 v16651/m\
      1531 v16380/m1534 v16651/m1539 v18355/m1544 v18804/m1548 v16837/m1551 v21741/m1556 v1834\
      8/m1562 v22455/m1565 v18348/m1568 v22455/m1570 v25729/m1572 v26405/m1580;v04167/m1485 v0\
      4657/m1492 v05718/m1495 v06835/m1498;v16007/m1507 v16168/m1519 v16386/m1526 v16651/m153\
      2 v16380/m1535 v16644/m1539 v18348/m1544 v18796/m1548 v16848/m1553 v21741/m1559 v18360/m\
      1563 v22455/m1566 v18355/m1568 v22447/m1570 v25729/m1576 v26387/m1580;v16011/m1506 v1617\
      2/m1517 v16386/m1525 v16657/m1531 v16391/m1534 v16662/m1539 v18360/m1544 v18810/m1548 v1\
      6843/m1552 v21736/m1557 v18348/m1563 v22439/m1565 v18360/m1568 v22462/m1570 v25729/m157\
      4 v26397/m1580;v04197/m1485 v04683/m1491 v05789/m1494 v06953/m1498;v16012/m1507 v16173/m\
      1518 v16393/m1525 v16665/m1531 v16392/m1534 v16663/m1539 v18366/m1544 v18818/m1548 v1685\
      3/m1553 v21747/m1558 v18367/m1562 v22471/m1565 v18366/m1568 v22470/m1570 v25734/m1573 v2\
      6413/m1580;v05545/m1486 v06715/m1493 v07787/m1497 v08112/m1500;v16354/m1509 v16624/m152\
      1 v18315/m1527 v18755/m1533 v17179/m1538 v17399/m1542 v20296/m1546 v20574/m1550 v24578/m\
      1554 v25254/m1560 v27662/m1564 v28813/m1567 v25004/m1569 v25506/m1571 v29840/m1578 v3010\
      9/m1581;v05503/m1486 v06674/m1493 v07729/m1497 v08084/m1500;v16348/m1509 v16618/m1521 v1\
      8308/m1527 v18747/m1533 v17168/m1538 v17393/m1542 v20285/m1546 v20561/m1550 v24564/m155\
      4 v25248/m1560 v27647/m1564 v28798/m1567 v24990/m1569 v25492/m1571 v29833/m1577 v30101/m\
      1581;v16356/m1510 v16625/m1522 v18316/m1527 v18756/m1533 v17181/m1538 v17401/m1542 v2029\
      1/m1546 v20568/m1550 v24572/m1555 v25241/m1561 v27638/m1564 v28779/m1567 v24998/m1569 v2\
      5500/m1571 v29824/m1577 v30082/m1581"

/-- The block column at an offset from column 000 in row 045. -/
noncomputable def Row045From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 045 from column 000. -/
def Row045From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 45) (Row045From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row045From000Witnesses[j.val]?.getD []) (Row045From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 045 from column 000. -/
abbrev Row045From000Claim (j : Fin 58) : Prop := Row045From000Test j = true

theorem Row045From000Tail : ∀ j : Fin 13, Row045From000Claim (indexAfter (n := 58) 45 j) := by
  exact RowCheck000325.sound (fun j : Fin 13 => Row045From000Test (indexAfter (n := 58) 45 j))
    (by checked_rfl)

theorem Row045From000Check : ∀ j : Fin 58, 45 ≤ j.val + 0 → Row045From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 45) Row045From000Tail j hupper


theorem Row045From000OK (j : Fin 58) (hupper : 45 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 45).val] = some F ∧
      decodeFlag root block.flags[(Row045From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row045From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row045From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block018.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows040From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 046 starting at column 000. -/
noncomputable def Row046From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01461 v02291;v04131 v04646 v05692 v06861;v0148\
    2 v02307;v04137 v04651 v05711 v06867;v04143 v04657 v05704 v06874;v01519 v02344;v04149 v04663 v\
    05732 v06909;v02585 v03146;v05503 v06674 v09868 v10487;v02563 v03109;v05496 v06661 v09861 v104\
    80;v05517 v06681 v09875 v10494"

/-- The serialization and relabeling witnesses for row 046 from column 000. -/
noncomputable def Row046From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01461/m257 v02291/m285;v04131/m1249 v04646/m126\
    5 v05692/m1279 v06861/m1289;v01482/m258 v02307/m286;v04137/m1250 v04651/m1266 v05711/m1279 v06\
    867/m1289;v04143/m1251 v04657/m1270 v05704/m1279 v06874/m1289;v01519/m258 v02344/m286;v04149/m\
    1250 v04663/m1266 v05732/m1279 v06909/m1289;v02585/m261 v03146/m292;v05503/m1254 v06674/m1273 \
    v09868/m1284 v10487/m1293;v02563/m262 v03109/m292;v05496/m1254 v06661/m1273 v09861/m1284 v1048\
    0/m1293;v05517/m1254 v06681/m1273 v09875/m1284 v10494/m1293"

/-- The block column at an offset from column 000 in row 046. -/
noncomputable def Row046From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 046 from column 000. -/
def Row046From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 46) (Row046From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row046From000Witnesses[j.val]?.getD []) (Row046From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 046 from column 000. -/
abbrev Row046From000Claim (j : Fin 58) : Prop := Row046From000Test j = true

theorem Row046From000Tail : ∀ j : Fin 12, Row046From000Claim (indexAfter (n := 58) 46 j) := by
  exact RowCheck000325.sound (fun j : Fin 12 => Row046From000Test (indexAfter (n := 58) 46 j))
    (by checked_rfl)

theorem Row046From000Check : ∀ j : Fin 58, 46 ≤ j.val + 0 → Row046From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 46) Row046From000Tail j hupper


theorem Row046From000OK (j : Fin 58) (hupper : 46 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 46).val] = some F ∧
      decodeFlag root block.flags[(Row046From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row046From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row046From000Check j hupper)



/-- The pattern keys and flag relabelings for row 047 starting at column 000. -/
noncomputable def Row047From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16001 v16166 v16376 v16648 v16376 v16648 v1835\
    3 v18802 v16834 v21739 v18343 v22452 v18343 v22452 v25726 v26404;v04137 v04651 v05697 v06823;v\
    16002 v16167 v16379 v16649 v16377 v16642 v18345 v18793 v16836 v21740 v18347 v22453 v18345 v224\
    45 v25728 v26386;v16003 v16168 v16378 v16650 v16380 v16651 v18354 v18803 v16835 v21734 v18344 \
    v22437 v18346 v22454 v25727 v26396;v04149 v04663 v05725 v06888;v16004 v16169 v16382 v16655 v16\
    381 v16652 v18356 v18806 v16838 v21743 v18350 v22460 v18349 v22458 v25730 v26408;v05503 v0667\
    4 v07729 v08084;v16348 v16618 v18308 v18747 v17168 v17393 v20285 v20561 v24564 v25248 v27647 v\
    28798 v24990 v25492 v29833 v30101;v05496 v06661 v07716 v08072;v16347 v16616 v18307 v18746 v171\
    66 v17391 v20283 v20559 v24562 v25246 v27645 v28796 v24986 v25489 v29831 v30100;v16350 v16619 \
    v18309 v18748 v17169 v17394 v20284 v20560 v24563 v25239 v27636 v28777 v24988 v25491 v29822 v30\
    081"

/-- The serialization and relabeling witnesses for row 047 from column 000. -/
noncomputable def Row047From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16001/m1505 v16166/m1516 v16376/m1525 v16\
      648/m1531 v16376/m1534 v16648/m1539 v18353/m1544 v18802/m1548 v16834/m1551 v21739/m1556 \
      v18343/m1562 v22452/m1565 v18343/m1568 v22452/m1570 v25726/m1572 v26404/m1580;v04137/m14\
      85 v04651/m1491 v05697/m1494 v06823/m1498;v16002/m1507 v16167/m1518 v16379/m1525 v16649/\
      m1531 v16377/m1534 v16642/m1539 v18345/m1544 v18793/m1548 v16836/m1553 v21740/m1558 v183\
      47/m1562 v22453/m1565 v18345/m1568 v22445/m1570 v25728/m1573 v26386/m1580;v16003/m1508 v\
      16168/m1520 v16378/m1525 v16650/m1531 v16380/m1536 v16651/m1540 v18354/m1544 v18803/m154\
      8 v16835/m1552 v21734/m1557 v18344/m1562 v22437/m1565 v18346/m1568 v22454/m1570 v25727/m\
      1573 v26396/m1580;v04149/m1485 v04663/m1491 v05725/m1494 v06888/m1498;v16004/m1507 v1616\
      9/m1518 v16382/m1525 v16655/m1531 v16381/m1534 v16652/m1539 v18356/m1544 v18806/m1548 v1\
      6838/m1553 v21743/m1558 v18350/m1562 v22460/m1565 v18349/m1568 v22458/m1570 v25730/m157\
      3 v26408/m1580;v05503/m1486 v06674/m1493 v07729/m1497 v08084/m1500;v16348/m1509 v16618/m\
      1521 v18308/m1527 v18747/m1533 v17168/m1538 v17393/m1542 v20285/m1546 v20561/m1550 v2456\
      4/m1554 v25248/m1560 v27647/m1564 v28798/m1567 v24990/m1569 v25492/m1571 v29833/m1577 v3\
      0101/m1581;v05496/m1486 v06661/m1493 v07716/m1497 v08072/m1500;v16347/m1509 v16616/m152\
      1 v18307/m1527 v18746/m1533 v17166/m1538 v17391/m1542 v20283/m1546 v20559/m1550 v24562/m\
      1554 v25246/m1560 v27645/m1564 v28796/m1567 v24986/m1569 v25489/m1571 v29831/m1577 v3010\
      0/m1581;v16350/m1510 v16619/m1522 v18309/m1527 v18748/m1533 v17169/m1538 v17394/m1542 v2\
      0284/m1546 v20560/m1550 v24563/m1555 v25239/m1561 v27636/m1564 v28777/m1567 v24988/m156\
      9 v25491/m1571 v29822/m1577 v30081/m1581"

/-- The block column at an offset from column 000 in row 047. -/
noncomputable def Row047From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 047 from column 000. -/
def Row047From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 47) (Row047From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row047From000Witnesses[j.val]?.getD []) (Row047From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 047 from column 000. -/
abbrev Row047From000Claim (j : Fin 58) : Prop := Row047From000Test j = true

theorem Row047From000Tail : ∀ j : Fin 11, Row047From000Claim (indexAfter (n := 58) 47 j) := by
  exact RowCheck000325.sound (fun j : Fin 11 => Row047From000Test (indexAfter (n := 58) 47 j))
    (by checked_rfl)

theorem Row047From000Check : ∀ j : Fin 58, 47 ≤ j.val + 0 → Row047From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 47) Row047From000Tail j hupper


theorem Row047From000OK (j : Fin 58) (hupper : 47 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 47).val] = some F ∧
      decodeFlag root block.flags[(Row047From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row047From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row047From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block018.Rows040From000
end
end
end

/- ENReplay.Batches.GluingBlock018.B0004 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows048From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 048 starting at column 000. -/
noncomputable def Row048From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01556 v02307;v04160 v04651 v05704 v06823;v041\
    67 v04657 v05711 v06829;v01619 v02360;v04179 v04668 v05739 v06854;v02661 v03146;v05552 v06674 \
    v09819 v10431;v02606 v03125;v05510 v06667 v09812 v10424;v05594 v06681 v09826 v10438"

/-- The serialization and relabeling witnesses for row 048 from column 000. -/
noncomputable def Row048From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01556/m257 v02307/m289;v04160/m1249 v04651/m1\
    269 v05704/m1280 v06823/m1290;v04167/m1251 v04657/m1271 v05711/m1280 v06829/m1289;v01619/m257 \
    v02360/m287;v04179/m1249 v04668/m1267 v05739/m1280 v06854/m1289;v02661/m261 v03146/m293;v05552\
    /m1254 v06674/m1274 v09819/m1284 v10431/m1293;v02606/m261 v03125/m292;v05510/m1254 v06667/m127\
    3 v09812/m1284 v10424/m1293;v05594/m1254 v06681/m1274 v09826/m1284 v10438/m1293"

/-- The block column at an offset from column 000 in row 048. -/
noncomputable def Row048From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 048 from column 000. -/
def Row048From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 48) (Row048From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row048From000Witnesses[j.val]?.getD []) (Row048From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 048 from column 000. -/
abbrev Row048From000Claim (j : Fin 58) : Prop := Row048From000Test j = true

theorem Row048From000Tail : ∀ j : Fin 10, Row048From000Claim (indexAfter (n := 58) 48 j) := by
  exact RowCheck000325.sound (fun j : Fin 10 => Row048From000Test (indexAfter (n := 58) 48 j))
    (by checked_rfl)

theorem Row048From000Check : ∀ j : Fin 58, 48 ≤ j.val + 0 → Row048From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 48) Row048From000Tail j hupper


theorem Row048From000OK (j : Fin 58) (hupper : 48 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 48).val] = some F ∧
      decodeFlag root block.flags[(Row048From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row048From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row048From000Check j hupper)



/-- The pattern keys and flag relabelings for row 049 starting at column 000. -/
noncomputable def Row049From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16006 v16167 v16378 v16642 v16378 v16642 v18\
    344 v18792 v16847 v21740 v18354 v22445 v18354 v22445 v25727 v26383;v16007 v16168 v16379 v1664\
    3 v16386 v16651 v18347 v18795 v16842 v21734 v18345 v22436 v18359 v22454 v25728 v26385;v04179 v\
    04668 v05765 v06895;v16009 v16170 v16383 v16647 v16387 v16653 v18351 v18800 v16850 v21744 v183\
    57 v22451 v18363 v22459 v25732 v26392;v05552 v06674 v07761 v08084;v16355 v16618 v18300 v18738 \
    v17174 v17393 v20278 v20553 v24579 v25248 v27655 v28789 v24998 v25492 v29824 v30071;v05510 v06\
    667 v07722 v08077;v16349 v16617 v18299 v18737 v17167 v17392 v20276 v20551 v24565 v25247 v2764\
    6 v28787 v24989 v25490 v29823 v30070;v16361 v16619 v18301 v18739 v17175 v17394 v20277 v20552 v\
    24573 v25239 v27637 v28776 v24997 v25491 v29821 v30068"

/-- The serialization and relabeling witnesses for row 049 from column 000. -/
noncomputable def Row049From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16006/m1505 v16167/m1599 v16378/m1526 v16642\
    /m1532 v16378/m1535 v16642/m1614 v18344/m1544 v18792/m1548 v16847/m1551 v21740/m1629 v18354/m1\
    563 v22445/m1566 v18354/m1636 v22445/m1639 v25727/m1643 v26383/m1580;v16007/m1508 v16168/m160\
    1 v16379/m1526 v16643/m1531 v16386/m1611 v16651/m1615 v18347/m1619 v18795/m1622 v16842/m1552 v\
    21734/m1628 v18345/m1563 v22436/m1565 v18359/m1568 v22454/m1639 v25728/m1643 v26385/m1645;v041\
    79/m1484 v04668/m1584 v05765/m1495 v06895/m1590;v16009/m1505 v16170/m1598 v16383/m1526 v16647/\
    m1531 v16387/m1535 v16653/m1614 v18351/m1619 v18800/m1622 v16850/m1551 v21744/m1627 v18357/m15\
    62 v22451/m1565 v18363/m1636 v22459/m1639 v25732/m1643 v26392/m1645;v05552/m1486 v06674/m1586 \
    v07761/m1497 v08084/m1591;v16355/m1509 v16618/m1603 v18300/m1527 v18738/m1533 v17174/m1538 v17\
    393/m1616 v20278/m1546 v20553/m1550 v24579/m1554 v25248/m1630 v27655/m1564 v28789/m1567 v24998\
    /m1637 v25492/m1640 v29824/m1578 v30071/m1581;v05510/m1486 v06667/m1493 v07722/m1497 v08077/m1\
    500;v16349/m1509 v16617/m1521 v18299/m1527 v18737/m1533 v17167/m1538 v17392/m1542 v20276/m154\
    6 v20551/m1550 v24565/m1554 v25247/m1560 v27646/m1564 v28787/m1567 v24989/m1569 v25490/m1571 v\
    29823/m1578 v30070/m1581;v16361/m1510 v16619/m1604 v18301/m1527 v18739/m1533 v17175/m1538 v173\
    94/m1616 v20277/m1546 v20552/m1550 v24573/m1555 v25239/m1631 v27637/m1564 v28776/m1567 v24997/\
    m1569 v25491/m1640 v29821/m1578 v30068/m1581"

/-- The block column at an offset from column 000 in row 049. -/
noncomputable def Row049From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 049 from column 000. -/
def Row049From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 49) (Row049From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row049From000Witnesses[j.val]?.getD []) (Row049From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 049 from column 000. -/
abbrev Row049From000Claim (j : Fin 58) : Prop := Row049From000Test j = true

theorem Row049From000Tail : ∀ j : Fin 9, Row049From000Claim (indexAfter (n := 58) 49 j) := by
  exact RowCheck000325.sound (fun j : Fin 9 => Row049From000Test (indexAfter (n := 58) 49 j))
    (by checked_rfl)

theorem Row049From000Check : ∀ j : Fin 58, 49 ≤ j.val + 0 → Row049From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 49) Row049From000Tail j hupper


theorem Row049From000OK (j : Fin 58) (hupper : 49 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 49).val] = some F ∧
      decodeFlag root block.flags[(Row049From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row049From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row049From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block018.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows048From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 050 starting at column 000. -/
noncomputable def Row050From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16011 v16172 v16386 v16657 v16386 v16657 v1\
    8359 v18809 v16841 v21735 v18347 v22438 v18347 v22438 v25728 v26395;v04197 v04683 v05765 v0692\
    8;v16012 v16173 v16393 v16665 v16387 v16658 v18363 v18814 v16844 v21738 v18362 v22466 v18351 v\
    22442 v25732 v26402;v05559 v06721 v07793 v08117;v16356 v16625 v18317 v18757 v17180 v17400 v202\
    97 v20575 v24572 v25241 v27663 v28806 v24990 v25483 v29833 v30092;v05517 v06681 v07729 v08084;\
    v16350 v16619 v18310 v18749 v17168 v17393 v20285 v20561 v24563 v25239 v27648 v28797 v24987 v25\
    481 v29832 v30091;v16366 v16630 v18323 v18764 v17181 v17401 v20291 v20568 v24571 v25240 v2763\
    9 v28778 v24989 v25482 v29823 v30080"

/-- The serialization and relabeling witnesses for row 050 from column 000. -/
noncomputable def Row050From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16011/m1595 v16172/m1602 v16386/m1607 v1665\
    7/m1609 v16386/m1536 v16657/m1540 v18359/m1544 v18809/m1548 v16841/m1551 v21735/m1556 v18347/m\
    1563 v22438/m1565 v18347/m1636 v22438/m1570 v25728/m1642 v26395/m1580;v04197/m1582 v04683/m158\
    5 v05765/m1494 v06928/m1498;v16012/m1594 v16173/m1600 v16393/m1607 v16665/m1609 v16387/m1534 v\
    16658/m1539 v18363/m1619 v18814/m1622 v16844/m1553 v21738/m1558 v18362/m1562 v22466/m1565 v183\
    51/m1636 v22442/m1570 v25732/m1642 v26402/m1645;v05559/m1486 v06721/m1493 v07793/m1497 v08117/\
    m1500;v16356/m1509 v16625/m1521 v18317/m1527 v18757/m1533 v17180/m1538 v17400/m1542 v20297/m15\
    46 v20575/m1550 v24572/m1554 v25241/m1560 v27663/m1564 v28806/m1567 v24990/m1637 v25483/m1571 \
    v29833/m1578 v30092/m1581;v05517/m1486 v06681/m1493 v07729/m1588 v08084/m1592;v16350/m1509 v16\
    619/m1521 v18310/m1527 v18749/m1533 v17168/m1612 v17393/m1617 v20285/m1620 v20561/m1623 v24563\
    /m1554 v25239/m1560 v27648/m1564 v28797/m1567 v24987/m1569 v25481/m1571 v29832/m1578 v30091/m1\
    581;v16366/m1509 v16630/m1521 v18323/m1527 v18764/m1533 v17181/m1612 v17401/m1617 v20291/m162\
    0 v20568/m1623 v24571/m1554 v25240/m1560 v27639/m1564 v28778/m1567 v24989/m1637 v25482/m1571 v\
    29823/m1577 v30080/m1581"

/-- The block column at an offset from column 000 in row 050. -/
noncomputable def Row050From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 050 from column 000. -/
def Row050From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 50) (Row050From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row050From000Witnesses[j.val]?.getD []) (Row050From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 050 from column 000. -/
abbrev Row050From000Claim (j : Fin 58) : Prop := Row050From000Test j = true

theorem Row050From000Tail : ∀ j : Fin 8, Row050From000Claim (indexAfter (n := 58) 50 j) := by
  exact RowCheck000325.sound (fun j : Fin 8 => Row050From000Test (indexAfter (n := 58) 50 j))
    (by checked_rfl)

theorem Row050From000Check : ∀ j : Fin 58, 50 ≤ j.val + 0 → Row050From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 50) Row050From000Tail j hupper


theorem Row050From000OK (j : Fin 58) (hupper : 50 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 50).val] = some F ∧
      decodeFlag root block.flags[(Row050From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row050From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row050From000Check j hupper)



/-- The pattern keys and flag relabelings for row 051 starting at column 000. -/
noncomputable def Row051From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01693 v02419;v04208 v04693 v05808 v06992;v\
    02695 v03261;v05573 v06740 v09924 v10557;v02600 v03217;v05531 v06709 v09882 v10508;v05636 v067\
    65 v09959 v10599"

/-- The serialization and relabeling witnesses for row 051 from column 000. -/
noncomputable def Row051From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01693/m257 v02419/m285;v04208/m1249 v04693\
    /m1265 v05808/m1279 v06992/m1289;v02695/m261 v03261/m292;v05573/m1254 v06740/m1273 v09924/m128\
    4 v10557/m1293;v02600/m262 v03217/m292;v05531/m1254 v06709/m1273 v09882/m1284 v10508/m1293;v05\
    636/m1254 v06765/m1273 v09959/m1284 v10599/m1293"

/-- The block column at an offset from column 000 in row 051. -/
noncomputable def Row051From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 051 from column 000. -/
def Row051From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 51) (Row051From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row051From000Witnesses[j.val]?.getD []) (Row051From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 051 from column 000. -/
abbrev Row051From000Claim (j : Fin 58) : Prop := Row051From000Test j = true

theorem Row051From000Tail : ∀ j : Fin 7, Row051From000Claim (indexAfter (n := 58) 51 j) := by
  exact RowCheck000325.sound (fun j : Fin 7 => Row051From000Test (indexAfter (n := 58) 51 j))
    (by checked_rfl)

theorem Row051From000Check : ∀ j : Fin 58, 51 ≤ j.val + 0 → Row051From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 51) Row051From000Tail j hupper


theorem Row051From000OK (j : Fin 58) (hupper : 51 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 51).val] = some F ∧
      decodeFlag root block.flags[(Row051From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row051From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row051From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block018.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows048From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 052 starting at column 000. -/
noncomputable def Row052From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16014 v16175 v16395 v16669 v16395 v16669 \
    v18370 v18825 v16856 v21751 v18369 v22481 v18369 v22481 v25736 v26425;v05573 v06740 v07821 v08\
    132;v16358 v16628 v18318 v18759 v17185 v17405 v20301 v20580 v24581 v25258 v27668 v28819 v2500\
    7 v25511 v29844 v30115;v05531 v06709 v07748 v08106;v16352 v16623 v18311 v18751 v17172 v17398 v\
    20288 v20565 v24567 v25253 v27653 v28804 v24994 v25498 v29839 v30107;v16368 v16633 v18324 v187\
    66 v17189 v17409 v20294 v20572 v24575 v25245 v27644 v28785 v25002 v25505 v29830 v30088"

/-- The serialization and relabeling witnesses for row 052 from column 000. -/
noncomputable def Row052From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16014/m1505 v16175/m1516 v16395/m1525 v16\
    669/m1531 v16395/m1534 v16669/m1539 v18370/m1544 v18825/m1548 v16856/m1551 v21751/m1556 v18369\
    /m1562 v22481/m1565 v18369/m1568 v22481/m1570 v25736/m1572 v26425/m1580;v05573/m1486 v06740/m1\
    493 v07821/m1497 v08132/m1500;v16358/m1509 v16628/m1521 v18318/m1527 v18759/m1533 v17185/m153\
    8 v17405/m1542 v20301/m1546 v20580/m1550 v24581/m1554 v25258/m1560 v27668/m1564 v28819/m1567 v\
    25007/m1569 v25511/m1571 v29844/m1578 v30115/m1581;v05531/m1486 v06709/m1493 v07748/m1497 v081\
    06/m1500;v16352/m1509 v16623/m1521 v18311/m1527 v18751/m1533 v17172/m1538 v17398/m1542 v20288/\
    m1546 v20565/m1550 v24567/m1554 v25253/m1560 v27653/m1564 v28804/m1567 v24994/m1569 v25498/m15\
    71 v29839/m1577 v30107/m1581;v16368/m1510 v16633/m1522 v18324/m1527 v18766/m1533 v17189/m1538 \
    v17409/m1542 v20294/m1546 v20572/m1550 v24575/m1555 v25245/m1561 v27644/m1564 v28785/m1567 v25\
    002/m1569 v25505/m1571 v29830/m1577 v30088/m1581"

/-- The block column at an offset from column 000 in row 052. -/
noncomputable def Row052From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 052 from column 000. -/
def Row052From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 52) (Row052From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row052From000Witnesses[j.val]?.getD []) (Row052From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 052 from column 000. -/
abbrev Row052From000Claim (j : Fin 58) : Prop := Row052From000Test j = true

theorem Row052From000Tail : ∀ j : Fin 6, Row052From000Claim (indexAfter (n := 58) 52 j) := by
  exact RowCheck000325.sound (fun j : Fin 6 => Row052From000Test (indexAfter (n := 58) 52 j))
    (by checked_rfl)

theorem Row052From000Check : ∀ j : Fin 58, 52 ≤ j.val + 0 → Row052From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 52) Row052From000Tail j hupper


theorem Row052From000OK (j : Fin 58) (hupper : 52 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 52).val] = some F ∧
      decodeFlag root block.flags[(Row052From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row052From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row052From000Check j hupper)



/-- The pattern keys and flag relabelings for row 053 starting at column 000. -/
noncomputable def Row053From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01700 v03220;v07410 v09093 v10932 v\
      11201;v01732 v03236;v07423 v09098 v10938 v11207;v07435 v09104 v10945 v11214"

/-- The serialization and relabeling witnesses for row 053 from column 000. -/
noncomputable def Row053From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01700/m357 v03220/m398;v07410/m1318 v090\
    93/m1328 v10932/m1346 v11201/m1363;v01732/m357 v03236/m398;v07423/m1318 v09098/m1328 v10938/m1\
    342 v11207/m1363;v07435/m1318 v09104/m1328 v10945/m1342 v11214/m1363"

/-- The block column at an offset from column 000 in row 053. -/
noncomputable def Row053From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 053 from column 000. -/
def Row053From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 53) (Row053From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row053From000Witnesses[j.val]?.getD []) (Row053From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 053 from column 000. -/
abbrev Row053From000Claim (j : Fin 58) : Prop := Row053From000Test j = true

theorem Row053From000Tail : ∀ j : Fin 5, Row053From000Claim (indexAfter (n := 58) 53 j) := by
  exact RowCheck000325.sound (fun j : Fin 5 => Row053From000Test (indexAfter (n := 58) 53 j))
    (by checked_rfl)

theorem Row053From000Check : ∀ j : Fin 58, 53 ≤ j.val + 0 → Row053From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 53) Row053From000Tail j hupper


theorem Row053From000OK (j : Fin 58) (hupper : 53 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 53).val] = some F ∧
      decodeFlag root block.flags[(Row053From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row053From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row053From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block018.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows048From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 054 starting at column 000. -/
noncomputable def Row054From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17667 v17851 v19198 v19726 v19198 v1972\
    6 v21167 v21275 v23611 v34784 v33085 v35265 v33085 v35265 v36148 v36260;v07423 v09098 v10938 v\
    11207;v17668 v17852 v19199 v19727 v19199 v19727 v21168 v21276 v23613 v34785 v33088 v35266 v330\
    88 v35266 v36149 v36261;v17669 v17853 v19200 v19728 v19201 v19729 v21169 v21277 v23615 v34780 \
    v33091 v35252 v33094 v35259 v36142 v36253"

/-- The serialization and relabeling witnesses for row 054 from column 000. -/
noncomputable def Row054From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17667/m1596 v17851/m1605 v19198/m1608 v\
    19726/m1610 v19198/m1613 v19726/m1618 v21167/m1621 v21275/m1624 v23611/m1625 v34784/m1632 v330\
    85/m1634 v35265/m1635 v33085/m1638 v35265/m1641 v36148/m1644 v36260/m1646;v07423/m1583 v09098/\
    m1587 v10938/m1589 v11207/m1593;v17668/m1596 v17852/m1605 v19199/m1608 v19727/m1610 v19199/m16\
    13 v19727/m1618 v21168/m1621 v21276/m1624 v23613/m1625 v34785/m1632 v33088/m1634 v35266/m1635 \
    v33088/m1638 v35266/m1641 v36149/m1644 v36261/m1646;v17669/m1597 v17853/m1606 v19200/m1608 v19\
    728/m1610 v19201/m1613 v19729/m1618 v21169/m1621 v21277/m1624 v23615/m1626 v34780/m1633 v33091\
    /m1634 v35252/m1635 v33094/m1638 v35259/m1641 v36142/m1644 v36253/m1646"

/-- The block column at an offset from column 000 in row 054. -/
noncomputable def Row054From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 054 from column 000. -/
def Row054From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 54) (Row054From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row054From000Witnesses[j.val]?.getD []) (Row054From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 054 from column 000. -/
abbrev Row054From000Claim (j : Fin 58) : Prop := Row054From000Test j = true

theorem Row054From000Tail : ∀ j : Fin 4, Row054From000Claim (indexAfter (n := 58) 54 j) := by
  exact RowCheck000325.sound (fun j : Fin 4 => Row054From000Test (indexAfter (n := 58) 54 j))
    (by checked_rfl)

theorem Row054From000Check : ∀ j : Fin 58, 54 ≤ j.val + 0 → Row054From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 54) Row054From000Tail j hupper


theorem Row054From000OK (j : Fin 58) (hupper : 54 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 54).val] = some F ∧
      decodeFlag root block.flags[(Row054From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row054From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row054From000Check j hupper)



/-- The pattern keys and flag relabelings for row 055 starting at column 000. -/
noncomputable def Row055From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01700 v03220;v07410 v09093 v10932 v112\
    01;v07435 v09104 v10945 v11214"

/-- The serialization and relabeling witnesses for row 055 from column 000. -/
noncomputable def Row055From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01700/m359 v03220/m400;v07410/m1319 v0\
    9093/m1329 v10932/m1347 v11201/m1364;v07435/m1319 v09104/m1329 v10945/m1343 v11214/m1364"

/-- The block column at an offset from column 000 in row 055. -/
noncomputable def Row055From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 055 from column 000. -/
def Row055From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 55) (Row055From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row055From000Witnesses[j.val]?.getD []) (Row055From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 055 from column 000. -/
abbrev Row055From000Claim (j : Fin 58) : Prop := Row055From000Test j = true

theorem Row055From000Tail : ∀ j : Fin 3, Row055From000Claim (indexAfter (n := 58) 55 j) := by
  exact RowCheck000325.sound (fun j : Fin 3 => Row055From000Test (indexAfter (n := 58) 55 j))
    (by checked_rfl)

theorem Row055From000Check : ∀ j : Fin 58, 55 ≤ j.val + 0 → Row055From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 55) Row055From000Tail j hupper


theorem Row055From000OK (j : Fin 58) (hupper : 55 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 55).val] = some F ∧
      decodeFlag root block.flags[(Row055From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row055From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row055From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block018.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block018.Rows056From000

open EN.Certificate.ReplayGluingRows.Block018



/-- The pattern keys and flag relabelings for row 056 starting at column 000. -/
noncomputable def Row056From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17667 v17851 v19198 v19726 v19198 v19\
    726 v21167 v21275 v23611 v34784 v33085 v35265 v33085 v35265 v36148 v36260;v17669 v17853 v1920\
    0 v19728 v19201 v19729 v21169 v21277 v23615 v34780 v33091 v35252 v33094 v35259 v36142 v36253"

/-- The serialization and relabeling witnesses for row 056 from column 000. -/
noncomputable def Row056From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17667/0213546/0213546 v17851/0431526/\
    0352146 v19198/0431625/0352164 v19726/0431625/0352164 v19198/0432516/0532146 v19726/0432516/05\
    32146 v21167/0432615/0532164 v21275/0432615/0532164 v23611/2105364/2104635 v34784/0651324/0354\
    621 v33085/3105462/2160435 v35265/0651423/0356421 v33085/3106254/2140653 v35265/0652314/053462\
    1 v36148/0652413/0536421 v36260/0652413/0536421;v17669/0213645/0213564 v17853/0431625/0352164 \
    v19200/0431625/0352164 v19728/0431625/0352164 v19201/0432516/0532146 v19729/0432516/0532146 v2\
    1169/0432615/0532164 v21277/0432615/0532164 v23615/2105463/2106435 v34780/0651423/0356421 v330\
    91/3105462/2160435 v35252/0651423/0356421 v33094/3106254/2140653 v35259/0652314/0534621 v36142\
    /0652413/0536421 v36253/0652413/0536421"

/-- The block column at an offset from column 000 in row 056. -/
noncomputable def Row056From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 056 from column 000. -/
def Row056From000Test (j : Fin 58) : Bool :=
    treeProgramGluingCellOK block root (blockIndex 56) (Row056From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row056From000Witnesses[j.val]?.getD []) (Row056From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 056 from column 000. -/
abbrev Row056From000Claim (j : Fin 58) : Prop := Row056From000Test j = true

theorem Row056From000Tail : ∀ j : Fin 2, Row056From000Claim (indexAfter (n := 58) 56 j) := by
  exact RowCheck000325.sound (fun j : Fin 2 => Row056From000Test (indexAfter (n := 58) 56 j))
    (by checked_rfl)

theorem Row056From000Check : ∀ j : Fin 58, 56 ≤ j.val + 0 → Row056From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 56) Row056From000Tail j hupper


theorem Row056From000OK (j : Fin 58) (hupper : 56 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 56).val] = some F ∧
      decodeFlag root block.flags[(Row056From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row056From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row056From000Check j hupper)



/-- The pattern keys and flag relabelings for row 057 starting at column 000. -/
noncomputable def Row057From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17673 v17858 v19208 v19737 v19208 v1\
    9737 v21174 v21283 v23624 v34779 v33112 v35251 v33112 v35251 v36141 v36252"

/-- The serialization and relabeling witnesses for row 057 from column 000. -/
noncomputable def Row057From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17673/0123546/0123546 v17858/0341526\
    /0351246 v19208/0341625/0351264 v19737/0341625/0351264 v19208/0342516/0531246 v19737/0342516/0\
    531246 v21174/0342615/0531264 v21283/0342615/0531264 v23624/2015364/1204635 v34779/0561324/035\
    4612 v33112/3015462/1260435 v35251/0561423/0356412 v33112/3016254/1240653 v35251/0562314/05346\
    12 v36141/0562413/0536412 v36252/0562413/0536412"

/-- The block column at an offset from column 000 in row 057. -/
noncomputable def Row057From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 057 from column 000. -/
def Row057From000Test (j : Fin 58) : Bool :=
    treeProgramGluingCellOK block root (blockIndex 57) (Row057From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row057From000Witnesses[j.val]?.getD []) (Row057From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 057 from column 000. -/
abbrev Row057From000Claim (j : Fin 58) : Prop := Row057From000Test j = true

theorem Row057From000Tail : ∀ j : Fin 1, Row057From000Claim (indexAfter (n := 58) 57 j) := by
  exact RowCheck000325.sound (fun j : Fin 1 => Row057From000Test (indexAfter (n := 58) 57 j))
    (by checked_rfl)

theorem Row057From000Check : ∀ j : Fin 58, 57 ≤ j.val + 0 → Row057From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 57) Row057From000Tail j hupper


theorem Row057From000OK (j : Fin 58) (hupper : 57 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 57).val] = some F ∧
      decodeFlag root block.flags[(Row057From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row057From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row057From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block018.Rows056From000
end
end
end
