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

namespace EN.Certificate.ReplayGluingRows.Block016.Rows024From000

open EN.Certificate.ReplayGluingRows.Block016



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01678 v02404;v02675 v03246;v02586 v03197;v02751 v03246;v02641 v03197;\
    v02979 v03492;v02882 v03443;v02903 v03323;v03076 v03492;v03034 v03443;v00442;v00980 v01651;v03\
    864 v04191 v04191 v04430;v00393;v00936 v01593;v03849 v04168 v04168 v04412;v00980 v01614;v0386\
    4 v04174 v04191 v04418;v00436;v01892 v02690;v00972 v01637;v04776 v05567 v07142 v07665;v00384;v\
    02001 v02745;v00926 v01579;v04809 v05602 v07168 v07691;v00970 v01600;v04828 v05630 v07175 v076\
    96;v01945 v02761;v04840 v05672 v07202 v07700;v02488 v02994;v04880 v05766 v07343 v07968;v02472 \
    v03015;v04874 v05773 v07367 v08001"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01678/m257 v02404/m285;v02675/m261 v03246/m292;v02586/m262 v03197/m29\
    2;v02751/m262 v03246/m294;v02641/m262 v03197/m294;v02979/m265 v03492/m297;v02882/m265 v03443/m\
    297;v02903/m266 v03323/m297;v03076/m265 v03492/m299;v03034/m265 v03443/m299;v00442/m14;v00980/\
    m241 v01651/m269;v03864/m302 v04191/m316 v04191/m326 v04430/m336;v00393/m14;v00936/m241 v01593\
    /m269;v03849/m302 v04168/m316 v04168/m326 v04412/m336;v00980/m243 v01614/m270;v03864/m304 v041\
    74/m317 v04191/m327 v04418/m337;v00436/m14;v01892/m247 v02690/m276;v00972/m241 v01637/m269;v04\
    776/m308 v05567/m320 v07142/m330 v07665/m341;v00384/m14;v02001/m247 v02745/m277;v00926/m243 v0\
    1579/m269;v04809/m308 v05602/m320 v07168/m330 v07691/m341;v00970/m243 v01600/m270;v04828/m308 \
    v05630/m320 v07175/m331 v07696/m342;v01945/m247 v02761/m277;v04840/m308 v05672/m320 v07202/m33\
    0 v07700/m458;v02488/m250 v02994/m279;v04880/m311 v05766/m322 v07343/m333 v07968/m344;v02472/m\
    252 v03015/m280;v04874/m313 v05773/m323 v07367/m333 v08001/m344"

/-- The block column at an offset from column 000 in row 024. -/
noncomputable def Row024From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 024 from column 000. -/
def Row024From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 24) (Row024From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row024From000Witnesses[j.val]?.getD []) (Row024From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 024 from column 000. -/
abbrev Row024From000Claim (j : Fin 58) : Prop := Row024From000Test j = true

theorem Row024From000Tail : ∀ j : Fin 34, Row024From000Claim (indexAfter (n := 58) 24 j) := by
  exact RowCheck000325.sound (fun j : Fin 34 => Row024From000Test (indexAfter (n := 58) 24 j))
    (by checked_rfl)

theorem Row024From000Check : ∀ j : Fin 58, 24 ≤ j.val + 0 → Row024From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 24) Row024From000Tail j hupper


theorem Row024From000OK (j : Fin 58) (hupper : 24 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 24).val] = some F ∧
      decodeFlag root block.flags[(Row024From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row024From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row024From000Check j hupper)



/-- The pattern keys and flag relabelings for row 025 starting at column 000. -/
noncomputable def Row025From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v01694 v03218;v01726 v03234;v01710 v03126;v01738 v03176;v03089 v\
      03603;v03147 v03616;v03197 v03561;v03110 v03561;v03163 v03582;v00477;v01287 v01705;v0406\
      8 v04318 v04318 v04448;v00509;v01304 v01721;v04074 v04324 v04324 v04453;v01324 v01721;v0\
      4079 v04324 v04330 v04453;v00486;v01278 v02623;v01278 v01698;v04990 v06207 v07407 v07822\
      \x3bv00503;v01336 v02699;v01296 v01713;v04994 v06214 v07413 v07828;v01315 v01713;v05001 \
      v06221 v07413 v07828;v01315 v02644;v05001 v06249 v07432 v07835;v02559 v03104;v05490 v066\
      55 v07711 v08067;v02580 v03141;v05497 v06668 v07723 v08078"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v01694/m357 v03218/m398;v01726/m357 v03234/m398;v01710/m358 v03126/m3\
    99;v01738/m358 v03176/m401;v03089/m365 v03603/m404;v03147/m365 v03616/m402;v03197/m365 v03561/\
    m402;v03110/m365 v03561/m404;v03163/m365 v03582/m405;v00477/m19;v01287/m345 v01705/m375;v04068\
    /m412 v04318/m422 v04318/m436 v04448/m448;v00509/m16;v01304/m345 v01721/m375;v04074/m412 v0432\
    4/m422 v04324/m436 v04453/m448;v01324/m345 v01721/m376;v04079/m412 v04324/m423 v04330/m436 v04\
    453/m449;v00486/m19;v01278/m349 v02623/m392;v01278/m345 v01698/m375;v04990/m417 v06207/m432 v0\
    7407/m440 v07822/m459;v00503/m17;v01336/m349 v02699/m392;v01296/m346 v01713/m377;v04994/m416 v\
    06214/m432 v07413/m440 v07828/m459;v01315/m345 v01713/m378;v05001/m416 v06221/m432 v07413/m44\
    1 v07828/m460;v01315/m349 v02644/m392;v05001/m417 v06249/m432 v07432/m440 v07835/m459;v02559/m\
    354 v03104/m395;v05490/m419 v06655/m434 v07711/m446 v08067/m463;v02580/m353 v03141/m395;v05497\
    /m419 v06668/m434 v07723/m446 v08078/m463"

/-- The block column at an offset from column 000 in row 025. -/
noncomputable def Row025From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 025 from column 000. -/
def Row025From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 25) (Row025From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row025From000Witnesses[j.val]?.getD []) (Row025From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 025 from column 000. -/
abbrev Row025From000Claim (j : Fin 58) : Prop := Row025From000Test j = true

theorem Row025From000Tail : ∀ j : Fin 33, Row025From000Claim (indexAfter (n := 58) 25 j) := by
  exact RowCheck000325.sound (fun j : Fin 33 => Row025From000Test (indexAfter (n := 58) 25 j))
    (by checked_rfl)

theorem Row025From000Check : ∀ j : Fin 58, 25 ≤ j.val + 0 → Row025From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 25) Row025From000Tail j hupper


theorem Row025From000OK (j : Fin 58) (hupper : 25 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 25).val] = some F ∧
      decodeFlag root block.flags[(Row025From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row025From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row025From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block016.Rows024From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block016.Rows024From000

open EN.Certificate.ReplayGluingRows.Block016



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01694 v03218;v01738 v03176;v01710 v03126;v03147 v03616;v03089 v0360\
    3;v03197 v03561;v03163 v03582;v03110 v03561;v00509;v01304 v01721;v04074 v04324 v04324 v04453;v\
    00477;v01287 v01705;v04068 v04318 v04318 v04448;v01324 v01721;v04079 v04324 v04330 v04453;v005\
    03;v01336 v02699;v01296 v01713;v04994 v06214 v07413 v07828;v00482;v01415 v02775;v01275 v01695;\
    v05012 v06256 v07438 v07841;v01312 v01711;v05019 v06263 v07445 v07848;v01394 v02754;v05030 v06\
    291 v07462 v07854;v02580 v03141;v05497 v06668 v07723 v08078;v02635 v03229;v05539 v06710 v0778\
    1 v08107"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01694/m359 v03218/m400;v01738/m361 v03176/m399;v01710/m360 v03126/m\
    401;v03147/m365 v03616/m402;v03089/m366 v03603/m405;v03197/m366 v03561/m403;v03163/m367 v03582\
    /m404;v03110/m366 v03561/m405;v00509/m16;v01304/m345 v01721/m375;v04074/m412 v04324/m422 v0432\
    4/m436 v04453/m448;v00477/m20;v01287/m346 v01705/m377;v04068/m413 v04318/m424 v04318/m437 v044\
    48/m450;v01324/m346 v01721/m380;v04079/m413 v04324/m426 v04330/m437 v04453/m452;v00503/m17;v01\
    336/m349 v02699/m392;v01296/m346 v01713/m377;v04994/m416 v06214/m432 v07413/m440 v07828/m459;v\
    00482/m20;v01415/m349 v02775/m392;v01275/m346 v01695/m379;v05012/m416 v06256/m432 v07438/m440 \
    v07841/m459;v01312/m346 v01711/m380;v05019/m416 v06263/m432 v07445/m440 v07848/m459;v01394/m34\
    9 v02754/m392;v05030/m416 v06291/m432 v07462/m440 v07854/m459;v02580/m353 v03141/m395;v05497/m\
    419 v06668/m434 v07723/m446 v08078/m463;v02635/m353 v03229/m395;v05539/m419 v06710/m434 v07781\
    /m446 v08107/m463"

/-- The block column at an offset from column 000 in row 026. -/
noncomputable def Row026From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 026 from column 000. -/
def Row026From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 26) (Row026From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row026From000Witnesses[j.val]?.getD []) (Row026From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 026 from column 000. -/
abbrev Row026From000Claim (j : Fin 58) : Prop := Row026From000Test j = true

theorem Row026From000Tail : ∀ j : Fin 32, Row026From000Claim (indexAfter (n := 58) 26 j) := by
  exact RowCheck000325.sound (fun j : Fin 32 => Row026From000Test (indexAfter (n := 58) 26 j))
    (by checked_rfl)

theorem Row026From000Check : ∀ j : Fin 58, 26 ≤ j.val + 0 → Row026From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 26) Row026From000Tail j hupper


theorem Row026From000OK (j : Fin 58) (hupper : 26 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 26).val] = some F ∧
      decodeFlag root block.flags[(Row026From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row026From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row026From000Check j hupper)



/-- The pattern keys and flag relabelings for row 027 starting at column 000. -/
noncomputable def Row027From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v01710 v03110;v01738 v03163;v03126 v03616;v03176 v03632;v03246 v035\
    82;v03126 v03561;v03176 v03582;v00491;v01345 v01733;v04086 v04336 v04336 v04458;v00515;v01366 \
    v01745;v04092 v04342 v04342 v04462;v01403 v01745;v04109 v04342 v04354 v04462;v00503;v01296 v02\
    568;v01336 v01730;v04994 v06228 v07420 v07730;v00521;v01354 v02610;v01354 v01741;v05026 v0627\
    0 v07425 v07736;v01394 v01741;v05030 v06305 v07425 v07736;v01312 v02589;v05019 v06354 v07432 v\
    07743;v02575 v03157;v05518 v06682 v07730 v08085;v02669 v03186;v05560 v06722 v07794 v08094"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v01710/m363 v03110/m398;v01738/m362 v03163/m398;v03126/m365 v03616/\
    m404;v03176/m366 v03632/m406;v03246/m365 v03582/m402;v03126/m367 v03561/m406;v03176/m368 v0358\
    2/m407;v00491/m21;v01345/m345 v01733/m381;v04086/m412 v04336/m422 v04336/m436 v04458/m448;v005\
    15/m21;v01366/m346 v01745/m381;v04092/m413 v04342/m424 v04342/m437 v04462/m450;v01403/m345 v01\
    745/m382;v04109/m412 v04342/m425 v04354/m436 v04462/m451;v00503/m21;v01296/m350 v02568/m392;v0\
    1336/m345 v01730/m375;v04994/m417 v06228/m432 v07420/m440 v07730/m459;v00521/m20;v01354/m350 v\
    02610/m392;v01354/m346 v01741/m377;v05026/m417 v06270/m432 v07425/m442 v07736/m459;v01394/m34\
    5 v01741/m378;v05030/m417 v06305/m432 v07425/m443 v07736/m460;v01312/m350 v02589/m392;v05019/m\
    417 v06354/m432 v07432/m442 v07743/m459;v02575/m354 v03157/m396;v05518/m419 v06682/m434 v07730\
    /m446 v08085/m463;v02669/m354 v03186/m396;v05560/m419 v06722/m434 v07794/m446 v08094/m464"

/-- The block column at an offset from column 000 in row 027. -/
noncomputable def Row027From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 027 from column 000. -/
def Row027From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 27) (Row027From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row027From000Witnesses[j.val]?.getD []) (Row027From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 027 from column 000. -/
abbrev Row027From000Claim (j : Fin 58) : Prop := Row027From000Test j = true

theorem Row027From000Tail : ∀ j : Fin 31, Row027From000Claim (indexAfter (n := 58) 27 j) := by
  exact RowCheck000325.sound (fun j : Fin 31 => Row027From000Test (indexAfter (n := 58) 27 j))
    (by checked_rfl)

theorem Row027From000Check : ∀ j : Fin 58, 27 ≤ j.val + 0 → Row027From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 27) Row027From000Tail j hupper


theorem Row027From000OK (j : Fin 58) (hupper : 27 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 27).val] = some F ∧
      decodeFlag root block.flags[(Row027From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row027From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row027From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block016.Rows024From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block016.Rows024From000

open EN.Certificate.ReplayGluingRows.Block016



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01710 v03110;v03176 v03632;v03126 v03616;v03246 v03582;v03176 v03\
    582;v03126 v03561;v00515;v01366 v01745;v04092 v04342 v04342 v04462;v00491;v01345 v01733;v0408\
    6 v04336 v04336 v04458;v01403 v01745;v04109 v04342 v04354 v04462;v00519;v01357 v02665;v01357 v\
    01741;v05008 v06242 v07425 v07794;v00496;v01433 v02702;v01333 v01727;v05037 v06284 v07451 v078\
    01;v01391 v01739;v05055 v06319 v07457 v07808;v01391 v02681;v05055 v06389 v07462 v07815;v02614 \
    v03191;v05532 v06696 v07736 v08094;v02711 v03241;v05574 v06729 v07801 v08118"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01710/m364 v03110/m400;v03176/m365 v03632/m404;v03126/m366 v03616\
    /m405;v03246/m366 v03582/m403;v03176/m367 v03582/m406;v03126/m368 v03561/m407;v00515/m22;v0136\
    6/m345 v01745/m383;v04092/m412 v04342/m422 v04342/m436 v04462/m448;v00491/m22;v01345/m346 v017\
    33/m383;v04086/m413 v04336/m424 v04336/m437 v04458/m450;v01403/m346 v01745/m384;v04109/m413 v0\
    4342/m426 v04354/m437 v04462/m452;v00519/m22;v01357/m349 v02665/m392;v01357/m345 v01741/m383;v\
    05008/m417 v06242/m432 v07425/m440 v07794/m459;v00496/m22;v01433/m350 v02702/m391;v01333/m346 \
    v01727/m379;v05037/m416 v06284/m432 v07451/m440 v07801/m459;v01391/m346 v01739/m380;v05055/m41\
    6 v06319/m432 v07457/m441 v07808/m459;v01391/m350 v02681/m391;v05055/m417 v06389/m432 v07462/m\
    442 v07815/m459;v02614/m354 v03191/m395;v05532/m419 v06696/m434 v07736/m446 v08094/m463;v02711\
    /m353 v03241/m396;v05574/m419 v06729/m434 v07801/m446 v08118/m463"

/-- The block column at an offset from column 000 in row 028. -/
noncomputable def Row028From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 028 from column 000. -/
def Row028From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 28) (Row028From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row028From000Witnesses[j.val]?.getD []) (Row028From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 028 from column 000. -/
abbrev Row028From000Claim (j : Fin 58) : Prop := Row028From000Test j = true

theorem Row028From000Tail : ∀ j : Fin 30, Row028From000Claim (indexAfter (n := 58) 28 j) := by
  exact RowCheck000325.sound (fun j : Fin 30 => Row028From000Test (indexAfter (n := 58) 28 j))
    (by checked_rfl)

theorem Row028From000Check : ∀ j : Fin 58, 28 ≤ j.val + 0 → Row028From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 28) Row028From000Tail j hupper


theorem Row028From000OK (j : Fin 58) (hupper : 28 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 28).val] = some F ∧
      decodeFlag root block.flags[(Row028From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row028From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row028From000Check j hupper)



/-- The pattern keys and flag relabelings for row 029 starting at column 000. -/
noncomputable def Row029From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520 v03702;v03536 v03718;v03548 v03665;v03561 v03730;v03582 v0\
    3746;v00605;v01535 v01786;v04150 v04394 v04394 v04474;v00630;v01552 v01802;v04156 v04400 v0440\
    0 v04479;v01572 v01802;v04161 v04400 v04406 v04479;v00598;v02038 v03025;v01526 v01779;v05213 v\
    06459 v07497 v08022;v00624;v02117 v03044;v01544 v01794;v05227 v06466 v07503 v08028;v01563 v017\
    94;v05234 v06473 v07503 v08028;v02075 v03040;v05248 v06501 v07522 v08035;v02800 v03350;v05686 \
    v06855 v07911 v08157;v02834 v03387;v05698 v06868 v07923 v08168"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520/m369 v03702/m408;v03536/m369 v03718/m408;v03548/m370 v0366\
    5/m409;v03561/m370 v03730/m409;v03582/m370 v03746/m409;v00605/m23;v01535/m347 v01786/m385;v041\
    50/m414 v04394/m427 v04394/m438 v04474/m453;v00630/m23;v01552/m347 v01802/m385;v04156/m414 v04\
    400/m427 v04400/m438 v04479/m453;v01572/m347 v01802/m386;v04161/m414 v04400/m428 v04406/m438 v\
    04479/m454;v00598/m23;v02038/m351 v03025/m394;v01526/m347 v01779/m385;v05213/m418 v06459/m433 \
    v07497/m444 v08022/m461;v00624/m24;v02117/m351 v03044/m393;v01544/m348 v01794/m387;v05227/m41\
    8 v06466/m433 v07503/m444 v08028/m461;v01563/m347 v01794/m388;v05234/m418 v06473/m433 v07503/m\
    445 v08028/m462;v02075/m351 v03040/m394;v05248/m418 v06501/m433 v07522/m444 v08035/m461;v02800\
    /m355 v03350/m397;v05686/m420 v06855/m435 v07911/m447 v08157/m465;v02834/m355 v03387/m397;v056\
    98/m420 v06868/m435 v07923/m447 v08168/m465"

/-- The block column at an offset from column 000 in row 029. -/
noncomputable def Row029From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 029 from column 000. -/
def Row029From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 29) (Row029From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row029From000Witnesses[j.val]?.getD []) (Row029From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 029 from column 000. -/
abbrev Row029From000Claim (j : Fin 58) : Prop := Row029From000Test j = true

theorem Row029From000Tail : ∀ j : Fin 29, Row029From000Claim (indexAfter (n := 58) 29 j) := by
  exact RowCheck000325.sound (fun j : Fin 29 => Row029From000Test (indexAfter (n := 58) 29 j))
    (by checked_rfl)

theorem Row029From000Check : ∀ j : Fin 58, 29 ≤ j.val + 0 → Row029From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 29) Row029From000Tail j hupper


theorem Row029From000OK (j : Fin 58) (hupper : 29 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 29).val] = some F ∧
      decodeFlag root block.flags[(Row029From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row029From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row029From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block016.Rows024From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block016.Rows024From000

open EN.Certificate.ReplayGluingRows.Block016



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520 v03702;v03548 v03665;v03582 v03746;v03561 v03730;v00630;v\
    01552 v01802;v04156 v04400 v04400 v04479;v00605;v01535 v01786;v04150 v04394 v04394 v04474;v015\
    72 v01802;v04161 v04400 v04406 v04479;v00624;v02117 v03044;v01544 v01794;v05227 v06466 v07503 \
    v08028;v00596;v02249 v03065;v01523 v01776;v05304 v06508 v07528 v08041;v01560 v01792;v05311 v06\
    515 v07535 v08048;v02191 v03080;v05325 v06543 v07552 v08054;v02834 v03387;v05698 v06868 v0792\
    3 v08168;v02939 v03475;v05740 v06910 v07981 v08197"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520/m371 v03702/m410;v03548/m372 v03665/m411;v03582/m37\
      2 v03746/m411;v03561/m372 v03730/m411;v00630/m23;v01552/m347 v01802/m385;v04156/m414 v04\
      400/m427 v04400/m438 v04479/m453;v00605/m24;v01535/m348 v01786/m387;v04150/m415 v04394/m\
      429 v04394/m439 v04474/m455;v01572/m348 v01802/m390;v04161/m415 v04400/m431 v04406/m439 \
      v04479/m457;v00624/m24;v02117/m351 v03044/m393;v01544/m348 v01794/m387;v05227/m418 v0646\
      6/m433 v07503/m444 v08028/m461;v00596/m24;v02249/m351 v03065/m393;v01523/m348 v01776/m38\
      9;v05304/m418 v06508/m433 v07528/m444 v08041/m461;v01560/m348 v01792/m390;v05311/m418 v0\
      6515/m433 v07535/m444 v08048/m461;v02191/m351 v03080/m394;v05325/m418 v06543/m433 v07552\
      /m444 v08054/m461;v02834/m355 v03387/m397;v05698/m420 v06868/m435 v07923/m447 v08168/m46\
      5;v02939/m355 v03475/m397;v05740/m420 v06910/m435 v07981/m447 v08197/m465"

/-- The block column at an offset from column 000 in row 030. -/
noncomputable def Row030From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 030 from column 000. -/
def Row030From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 30) (Row030From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row030From000Witnesses[j.val]?.getD []) (Row030From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 030 from column 000. -/
abbrev Row030From000Claim (j : Fin 58) : Prop := Row030From000Test j = true

theorem Row030From000Tail : ∀ j : Fin 28, Row030From000Claim (indexAfter (n := 58) 30 j) := by
  exact RowCheck000325.sound (fun j : Fin 28 => Row030From000Test (indexAfter (n := 58) 30 j))
    (by checked_rfl)

theorem Row030From000Check : ∀ j : Fin 58, 30 ≤ j.val + 0 → Row030From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 30) Row030From000Tail j hupper


theorem Row030From000OK (j : Fin 58) (hupper : 30 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 30).val] = some F ∧
      decodeFlag root block.flags[(Row030From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row030From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row030From000Check j hupper)



/-- The pattern keys and flag relabelings for row 031 starting at column 000. -/
noncomputable def Row031From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03536 v03653;v03582 v03686;v03582 v03686;v00570;v01477 v0\
      1770;v04132 v04377 v04377 v04469;v00570;v01477 v01770;v04132 v04377 v04377 v04469;v0149\
      4 v01770;v04138 v04377 v04383 v04469;v00563;v02096 v02871;v01468 v01763;v05220 v06410 v0\
      7479 v07892;v00561;v02228 v02892;v01465 v01760;v05269 v06417 v07485 v07898;v01486 v01760\
      \x3bv05276 v06424 v07485 v07898;v02171 v02913;v05290 v06452 v07492 v07905;v02815 v03301;\
      v05693 v06817 v07873 v08141;v02855 v03318;v05705 v06824 v07885 v08147"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03536/m373 v03653/m408;v03582/m373 v03686/m408;v03582/m374 v03\
    686/m410;v00570/m23;v01477/m347 v01770/m385;v04132/m414 v04377/m427 v04377/m438 v04469/m453;v0\
    0570/m24;v01477/m348 v01770/m387;v04132/m415 v04377/m429 v04377/m439 v04469/m455;v01494/m347 v\
    01770/m388;v04138/m414 v04377/m430 v04383/m438 v04469/m456;v00563/m23;v02096/m351 v02871/m393;\
    v01468/m347 v01763/m385;v05220/m418 v06410/m433 v07479/m444 v07892/m461;v00561/m24;v02228/m35\
    1 v02892/m393;v01465/m348 v01760/m389;v05269/m418 v06417/m433 v07485/m444 v07898/m461;v01486/m\
    348 v01760/m390;v05276/m418 v06424/m433 v07485/m445 v07898/m462;v02171/m352 v02913/m393;v05290\
    /m418 v06452/m433 v07492/m444 v07905/m461;v02815/m356 v03301/m397;v05693/m421 v06817/m435 v078\
    73/m447 v08141/m465;v02855/m356 v03318/m397;v05705/m421 v06824/m435 v07885/m447 v08147/m465"

/-- The block column at an offset from column 000 in row 031. -/
noncomputable def Row031From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 031 from column 000. -/
def Row031From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 31) (Row031From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row031From000Witnesses[j.val]?.getD []) (Row031From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 031 from column 000. -/
abbrev Row031From000Claim (j : Fin 58) : Prop := Row031From000Test j = true

theorem Row031From000Tail : ∀ j : Fin 27, Row031From000Claim (indexAfter (n := 58) 31 j) := by
  exact RowCheck000325.sound (fun j : Fin 27 => Row031From000Test (indexAfter (n := 58) 31 j))
    (by checked_rfl)

theorem Row031From000Check : ∀ j : Fin 58, 31 ≤ j.val + 0 → Row031From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 31) Row031From000Tail j hupper


theorem Row031From000OK (j : Fin 58) (hupper : 31 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 31).val] = some F ∧
      decodeFlag root block.flags[(Row031From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row031From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row031From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block016.Rows024From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block016.Rows032From000

open EN.Certificate.ReplayGluingRows.Block016



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616 v03730;v03632 v03746;v00650;v01593 v01814;v04168 v0441\
    2 v04412 v04484;v00670;v01614 v01826;v04174 v04418 v04418 v04488;v01651 v01826;v04191 v04418 v\
    04430 v04488;v00647;v02055 v02867;v01584 v01811;v05241 v06480 v07510 v07930;v00667;v02134 v029\
    09;v01602 v01822;v05318 v06522 v07515 v07936;v01642 v01822;v05346 v06557 v07515 v07936;v02071 \
    v02888;v05374 v06606 v07522 v07943;v02876 v03403;v05719 v06882 v07930 v08175;v02973 v03432;v05\
    759 v06922 v07994 v08184"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616/m369 v03730/m471;v03632/m369 v03746/m472;v00650/m2\
      5;v01593/m347 v01814/m466;v04168/m414 v04412/m427 v04412/m438 v04484/m453;v00670/m25;v01\
      614/m348 v01826/m466;v04174/m415 v04418/m429 v04418/m439 v04488/m455;v01651/m347 v01826/\
      m467;v04191/m414 v04418/m430 v04430/m438 v04488/m456;v00647/m25;v02055/m352 v02867/m394;\
      v01584/m347 v01811/m385;v05241/m418 v06480/m433 v07510/m444 v07930/m461;v00667/m25;v0213\
      4/m352 v02909/m394;v01602/m348 v01822/m387;v05318/m418 v06522/m433 v07515/m486 v07936/m4\
      61;v01642/m347 v01822/m388;v05346/m418 v06557/m433 v07515/m487 v07936/m462;v02071/m352 v\
      02888/m394;v05374/m418 v06606/m433 v07522/m486 v07943/m461;v02876/m355 v03403/m470;v0571\
      9/m420 v06882/m435 v07930/m447 v08175/m465;v02973/m355 v03432/m470;v05759/m420 v06922/m4\
      35 v07994/m447 v08184/m488"

/-- The block column at an offset from column 000 in row 032. -/
noncomputable def Row032From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 032 from column 000. -/
def Row032From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 32) (Row032From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row032From000Witnesses[j.val]?.getD []) (Row032From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 032 from column 000. -/
abbrev Row032From000Claim (j : Fin 58) : Prop := Row032From000Test j = true

theorem Row032From000Tail : ∀ j : Fin 26, Row032From000Claim (indexAfter (n := 58) 32 j) := by
  exact RowCheck000325.sound (fun j : Fin 26 => Row032From000Test (indexAfter (n := 58) 32 j))
    (by checked_rfl)

theorem Row032From000Check : ∀ j : Fin 58, 32 ≤ j.val + 0 → Row032From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 32) Row032From000Tail j hupper


theorem Row032From000OK (j : Fin 58) (hupper : 32 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 32).val] = some F ∧
      decodeFlag root block.flags[(Row032From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row032From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row032From000Check j hupper)



/-- The pattern keys and flag relabelings for row 033 starting at column 000. -/
noncomputable def Row033From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616 v03730;v00670;v01614 v01826;v04174 v04418 v04418 v0448\
    8;v00650;v01593 v01814;v04168 v04412 v04412 v04484;v01651 v01826;v04191 v04418 v04430 v04488;v\
    00665;v02138 v02964;v01605 v01822;v05255 v06494 v07515 v07994;v00645;v02266 v03006;v01581 v018\
    08;v05332 v06536 v07541 v08001;v01639 v01820;v05360 v06571 v07547 v08008;v02187 v02985;v05395 \
    v06641 v07552 v08015;v02918 v03437;v05733 v06896 v07936 v08184;v03015 v03487;v05773 v06929 v08\
    001 v08208"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616/m371 v03730/m472;v00670/m26;v01614/m347 v01826/m468;v0\
    4174/m414 v04418/m427 v04418/m438 v04488/m453;v00650/m26;v01593/m348 v01814/m468;v04168/m415 v\
    04412/m429 v04412/m439 v04484/m455;v01651/m348 v01826/m469;v04191/m415 v04418/m431 v04430/m43\
    9 v04488/m457;v00665/m26;v02138/m351 v02964/m394;v01605/m347 v01822/m468;v05255/m418 v06494/m4\
    33 v07515/m444 v07994/m461;v00645/m26;v02266/m352 v03006/m394;v01581/m348 v01808/m389;v05332/m\
    418 v06536/m433 v07541/m444 v08001/m461;v01639/m348 v01820/m390;v05360/m418 v06571/m433 v07547\
    /m445 v08008/m461;v02187/m352 v02985/m394;v05395/m418 v06641/m433 v07552/m486 v08015/m461;v029\
    18/m355 v03437/m397;v05733/m420 v06896/m435 v07936/m447 v08184/m465;v03015/m355 v03487/m470;v0\
    5773/m420 v06929/m435 v08001/m447 v08208/m465"

/-- The block column at an offset from column 000 in row 033. -/
noncomputable def Row033From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 033 from column 000. -/
def Row033From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 33) (Row033From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row033From000Witnesses[j.val]?.getD []) (Row033From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 033 from column 000. -/
abbrev Row033From000Claim (j : Fin 58) : Prop := Row033From000Test j = true

theorem Row033From000Tail : ∀ j : Fin 25, Row033From000Claim (indexAfter (n := 58) 33 j) := by
  exact RowCheck000325.sound (fun j : Fin 25 => Row033From000Test (indexAfter (n := 58) 33 j))
    (by checked_rfl)

theorem Row033From000Check : ∀ j : Fin 58, 33 ≤ j.val + 0 → Row033From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 33) Row033From000Tail j hupper


theorem Row033From000OK (j : Fin 58) (hupper : 33 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 33).val] = some F ∧
      decodeFlag root block.flags[(Row033From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row033From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row033From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block016.Rows032From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block016.Rows032From000

open EN.Certificate.ReplayGluingRows.Block016



/-- The pattern keys and flag relabelings for row 034 starting at column 000. -/
noncomputable def Row034From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00046;v00136;v00736;v00068;v00160;v00748;v00160;v00748;v000\
    45;v00176;v00135;v00764;v00067;v00214;v00159;v00785;v00159;v00785;v00199;v00801;v00303;v00891;\
    v00362;v00924"

/-- The serialization and relabeling witnesses for row 034 from column 000. -/
noncomputable def Row034From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00046/m0;v00136/m2;v00736/m27;v00068/m0;v00160/m2;v00748/m2\
    7;v00160/m3;v00748/m28;v00045/m0;v00176/m9;v00135/m2;v00764/m40;v00067/m1;v00214/m8;v00159/m4;\
    v00785/m40;v00159/m5;v00785/m41;v00199/m9;v00801/m40;v00303/m10;v00891/m42;v00362/m10;v00924/m\
    42"

/-- The block column at an offset from column 000 in row 034. -/
noncomputable def Row034From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 034 from column 000. -/
def Row034From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 34) (Row034From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row034From000Witnesses[j.val]?.getD []) (Row034From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 034 from column 000. -/
abbrev Row034From000Claim (j : Fin 58) : Prop := Row034From000Test j = true

theorem Row034From000Tail : ∀ j : Fin 24, Row034From000Claim (indexAfter (n := 58) 34 j) := by
  exact RowCheck000325.sound (fun j : Fin 24 => Row034From000Test (indexAfter (n := 58) 34 j))
    (by checked_rfl)

theorem Row034From000Check : ∀ j : Fin 58, 34 ≤ j.val + 0 → Row034From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 34) Row034From000Tail j hupper


theorem Row034From000OK (j : Fin 58) (hupper : 34 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 34).val] = some F ∧
      decodeFlag root block.flags[(Row034From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row034From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row034From000Check j hupper)



/-- The pattern keys and flag relabelings for row 035 starting at column 000. -/
noncomputable def Row035From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00736 v00956;v03790 v03858 v03858 v04185;v00160;v0074\
      8 v00968;v03794 v03863 v03863 v04190;v00748 v00924;v03794 v03848 v03863 v04167;v00135;v0\
      0764 v01292;v00735 v00954;v03799 v04073 v04756 v05545;v00159;v00785 v01329;v00747 v00966\
      \x3bv03805 v04085 v04769 v05559;v00747 v00921;v03805 v04085 v04763 v05552;v00801 v01350;\
      v03810 v04091 v04775 v05580;v00891 v01540;v03838 v04155 v04857 v05746;v00924 v01577;v038\
      48 v04167 v04873 v05758"

/-- The serialization and relabeling witnesses for row 035 from column 000. -/
noncomputable def Row035From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00736/m27 v00956/m59;v03790/m81 v03858/m95 v03858/m10\
      5 v04185/m114;v00160/m2;v00748/m27 v00968/m59;v03794/m81 v03863/m95 v03863/m105 v04190/m\
      114;v00748/m29 v00924/m60;v03794/m83 v03848/m96 v03863/m106 v04167/m114;v00135/m2;v00764\
      /m43 v01292/m63;v00735/m27 v00954/m59;v03799/m88 v04073/m99 v04756/m110 v05545/m116;v001\
      59/m4;v00785/m43 v01329/m63;v00747/m30 v00966/m61;v03805/m88 v04085/m99 v04769/m110 v055\
      59/m116;v00747/m32 v00921/m60;v03805/m91 v04085/m100 v04763/m111 v05552/m116;v00801/m43 \
      v01350/m63;v03810/m88 v04091/m99 v04775/m110 v05580/m116;v00891/m45 v01540/m65;v03838/m9\
      3 v04155/m103 v04857/m112 v05746/m117;v00924/m45 v01577/m65;v03848/m93 v04167/m103 v0487\
      3/m112 v05758/m117"

/-- The block column at an offset from column 000 in row 035. -/
noncomputable def Row035From000Column (j : Fin 58) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 035 from column 000. -/
def Row035From000Test (j : Fin 58) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 35) (Row035From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row035From000Witnesses[j.val]?.getD []) (Row035From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 035 from column 000. -/
abbrev Row035From000Claim (j : Fin 58) : Prop := Row035From000Test j = true

theorem Row035From000Tail : ∀ j : Fin 23, Row035From000Claim (indexAfter (n := 58) 35 j) := by
  exact RowCheck000325.sound (fun j : Fin 23 => Row035From000Test (indexAfter (n := 58) 35 j))
    (by checked_rfl)

theorem Row035From000Check : ∀ j : Fin 58, 35 ≤ j.val + 0 → Row035From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 35) Row035From000Tail j hupper


theorem Row035From000OK (j : Fin 58) (hupper : 35 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 35).val] = some F ∧
      decodeFlag root block.flags[(Row035From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row035From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row035From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block016.Rows032From000

end
