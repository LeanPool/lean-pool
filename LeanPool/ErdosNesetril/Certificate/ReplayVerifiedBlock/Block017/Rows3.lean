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

namespace EN.Certificate.ReplayGluingRows.Block017.Rows024From000

open EN.Certificate.ReplayGluingRows.Block017



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01678 v02404;v02675 v03246;v02586 v03197;v02751 v03246;v02641 v0\
      3197;v02979 v03492;v02882 v03443;v02903 v03323;v03076 v03492;v03034 v03443;v02488 v02918\
      \x3bv04880 v05733 v07343 v07936;v04890 v05790 v07373 v08008;v02510 v03085;v04900 v05816 \
      v07396 v08054;v00424;v01896 v02678;v04509 v06235 v06235 v07762;v00365;v02006 v02741;v045\
      49 v06375 v06375 v07775;v01949 v02757;v04532 v06277 v06312 v07768;v02484 v02982;v06100 v\
      08705 v09659 v10586;v02464 v03001;v06182 v08880 v09699 v10600;v02478 v02904;v06195 v0885\
      9 v09685 v10593;v02506 v03077;v06131 v08754 v09739 v10607;v06156 v08796 v09725 v10614;v0\
      0438;v01227 v02176"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01678/m257 v02404/m285;v02675/m261 v03246/m292;v02586/m262 v03197/m29\
    2;v02751/m262 v03246/m294;v02641/m262 v03197/m294;v02979/m265 v03492/m297;v02882/m265 v03443/m\
    297;v02903/m266 v03323/m297;v03076/m265 v03492/m299;v03034/m265 v03443/m299;v02488/m818 v02918\
    /m280;v04880/m872 v05733/m323 v07343/m846 v07936/m344;v04890/m313 v05790/m322 v07373/m845 v080\
    08/m855;v02510/m250 v03085/m279;v04900/m311 v05816/m322 v07396/m333 v08054/m344;v00424/m14;v01\
    896/m247 v02678/m276;v04509/m832 v06235/m839 v06235/m849 v07762/m858;v00365/m14;v02006/m247 v0\
    2741/m276;v04549/m832 v06375/m839 v06375/m849 v07775/m858;v01949/m247 v02757/m277;v04532/m832 \
    v06277/m839 v06312/m849 v07768/m858;v02484/m250 v02982/m279;v06100/m835 v08705/m842 v09659/m85\
    2 v10586/m861;v02464/m816 v03001/m280;v06182/m835 v08880/m842 v09699/m852 v10600/m861;v02478/m\
    818 v02904/m280;v06195/m835 v08859/m842 v09685/m853 v10593/m861;v02506/m818 v03077/m280;v06131\
    /m835 v08754/m842 v09739/m852 v10607/m861;v06156/m835 v08796/m842 v09725/m852 v10614/m861;v004\
    38/m15;v01227/m862 v02176/m825"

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
      03603;v03147 v03616;v03197 v03561;v03110 v03561;v03163 v03582;v02601 v03121;v05504 v0666\
      2 v07717 v08073;v05511 v06675 v07723 v08078;v02596 v03212;v05525 v06703 v07743 v08101;v0\
      0477;v01287 v02635;v04068 v05539 v05539 v07648;v00491;v01345 v02711;v04086 v05574 v0557\
      4 v07672;v01324 v02656;v04079 v05546 v05553 v07654;v02559 v03095;v05490 v08337 v09612 v1\
      0621;v02575 v03132;v05518 v08371 v09638 v10649;v02596 v03113;v05525 v08364 v09645 v10642\
      \x3bv02601 v03203;v05504 v08350 v09631 v10628;v05511 v08357 v09624 v10635;v00482;v01415 \
      v02775"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v01694/m357 v03218/m398;v01726/m357 v03234/m398;v01710/m358 v03126/m3\
    99;v01738/m358 v03176/m401;v03089/m365 v03603/m404;v03147/m365 v03616/m402;v03197/m365 v03561/\
    m402;v03110/m365 v03561/m404;v03163/m365 v03582/m405;v02601/m353 v03121/m395;v05504/m419 v0666\
    2/m434 v07717/m446 v08073/m463;v05511/m419 v06675/m434 v07723/m885 v08078/m895;v02596/m354 v03\
    212/m395;v05525/m419 v06703/m434 v07743/m446 v08101/m463;v00477/m16;v01287/m349 v02635/m392;v0\
    4068/m873 v05539/m880 v05539/m887 v07648/m901;v00491/m17;v01345/m349 v02711/m392;v04086/m873 v\
    05574/m880 v05574/m887 v07672/m901;v01324/m349 v02656/m392;v04079/m873 v05546/m880 v05553/m88\
    7 v07654/m901;v02559/m353 v03095/m395;v05490/m876 v08337/m882 v09612/m889 v10621/m903;v02575/m\
    353 v03132/m395;v05518/m876 v08371/m882 v09638/m889 v10649/m903;v02596/m353 v03113/m866;v05525\
    /m876 v08364/m882 v09645/m889 v10642/m903;v02601/m354 v03203/m395;v05504/m876 v08350/m882 v096\
    31/m889 v10628/m903;v05511/m876 v08357/m882 v09624/m889 v10635/m903;v00482/m19;v01415/m863 v02\
    775/m870"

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

end EN.Certificate.ReplayGluingRows.Block017.Rows024From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block017.Rows024From000

open EN.Certificate.ReplayGluingRows.Block017



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01694 v03218;v01738 v03176;v01710 v03126;v03147 v03616;v03089 v0360\
    3;v03197 v03561;v03163 v03582;v03110 v03561;v02656 v03141;v05546 v06668 v07755 v08078;v05553 v\
    06716 v07788 v08113;v02690 v03257;v05567 v06735 v07815 v08127;v00491;v01345 v02711;v04086 v055\
    74 v05574 v07672;v00472;v01424 v02779;v04116 v05679 v05679 v07707;v01403 v02766;v04109 v05609 \
    v05637 v07700;v02575 v03132;v05518 v08371 v09638 v10649;v02630 v03221;v05644 v08465 v09706 v10\
    719;v02651 v03129;v05651 v08445 v09713 v10712;v02685 v03249;v05595 v08411 v09692 v10677;v0562\
    3 v08431 v09678 v10698;v00503;v01336 v02699"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01694/m359 v03218/m400;v01738/m361 v03176/m399;v01710/m360 v03126/m\
    401;v03147/m365 v03616/m402;v03089/m366 v03603/m405;v03197/m366 v03561/m403;v03163/m367 v03582\
    /m404;v03110/m366 v03561/m405;v02656/m353 v03141/m866;v05546/m419 v06668/m878 v07755/m446 v080\
    78/m896;v05553/m419 v06716/m434 v07788/m446 v08113/m463;v02690/m353 v03257/m395;v05567/m419 v0\
    6735/m434 v07815/m446 v08127/m463;v00491/m17;v01345/m349 v02711/m392;v04086/m873 v05574/m880 v\
    05574/m887 v07672/m901;v00472/m17;v01424/m349 v02779/m391;v04116/m873 v05679/m880 v05679/m887 \
    v07707/m901;v01403/m349 v02766/m392;v04109/m873 v05609/m880 v05637/m887 v07700/m901;v02575/m35\
    3 v03132/m395;v05518/m876 v08371/m882 v09638/m889 v10649/m903;v02630/m353 v03221/m866;v05644/m\
    876 v08465/m882 v09706/m889 v10719/m903;v02651/m353 v03129/m866;v05651/m876 v08445/m882 v09713\
    /m889 v10712/m903;v02685/m353 v03249/m866;v05595/m876 v08411/m882 v09692/m890 v10677/m903;v056\
    23/m876 v08431/m882 v09678/m889 v10698/m903;v00503/m16;v01336/m863 v02699/m870"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v01710 v03110;v01738 v03163;v03126 v03616;v03176 v03632;v0324\
      6 v03582;v03126 v03561;v03176 v03582;v02685 v03170;v05595 v06689 v07762 v08090;v05623 v0\
      6747 v07794 v08094;v02651 v03207;v05651 v06786 v07835 v08101;v00509;v01304 v02580;v0407\
      4 v05497 v05497 v07631;v00515;v01366 v02614;v04092 v05532 v05532 v07644;v01324 v02601;v0\
      4079 v05504 v05511 v07637;v02580 v03153;v05497 v08344 v09619 v10439;v02669 v03182;v0556\
      0 v08385 v09652 v10467;v02690 v03166;v05567 v08378 v09659 v10460;v02656 v03203;v05546 v0\
      8350 v09624 v10446;v05553 v08357 v09631 v10453;v00496;v01433 v02702"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v01710/m363 v03110/m398;v01738/m362 v03163/m398;v03126/m365 v03616/\
    m404;v03176/m366 v03632/m406;v03246/m365 v03582/m402;v03126/m367 v03561/m406;v03176/m368 v0358\
    2/m407;v02685/m354 v03170/m396;v05595/m419 v06689/m878 v07762/m446 v08090/m896;v05623/m419 v06\
    747/m434 v07794/m885 v08094/m897;v02651/m354 v03207/m396;v05651/m419 v06786/m434 v07835/m446 v\
    08101/m464;v00509/m19;v01304/m349 v02580/m392;v04074/m873 v05497/m880 v05497/m887 v07631/m901;\
    v00515/m17;v01366/m350 v02614/m391;v04092/m874 v05532/m880 v05532/m887 v07644/m901;v01324/m35\
    0 v02601/m392;v04079/m874 v05504/m880 v05511/m887 v07637/m901;v02580/m354 v03153/m395;v05497/m\
    876 v08344/m882 v09619/m889 v10439/m903;v02669/m353 v03182/m396;v05560/m876 v08385/m883 v09652\
    /m890 v10467/m903;v02690/m354 v03166/m866;v05567/m876 v08378/m883 v09659/m890 v10460/m903;v026\
    56/m354 v03203/m396;v05546/m876 v08350/m883 v09624/m890 v10446/m903;v05553/m876 v08357/m883 v0\
    9631/m890 v10453/m903;v00496/m21;v01433/m864 v02702/m869"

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

end EN.Certificate.ReplayGluingRows.Block017.Rows024From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block017.Rows024From000

open EN.Certificate.ReplayGluingRows.Block017



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01710 v03110;v03176 v03632;v03126 v03616;v03246 v03582;v03176 v03\
    582;v03126 v03561;v02766 v03191;v05609 v06696 v07768 v08094;v05637 v06754 v07808 v08123;v0276\
    1 v03253;v05672 v06799 v07854 v08127;v00515;v01366 v02669;v04092 v05560 v05560 v07661;v00499;v\
    01441 v02706;v04122 v05658 v05658 v07672;v01403 v02685;v04109 v05595 v05623 v07665;v02614 v031\
    82;v05532 v08385 v09652 v10544;v02706 v03237;v05658 v08472 v09720 v10572;v02761 v03179;v05672 \
    v08458 v09725 v10565;v02766 v03249;v05609 v08411 v09678 v10551;v05637 v08431 v09692 v10558;v00\
    521;v01354 v02610"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01710/m364 v03110/m400;v03176/m365 v03632/m404;v03126/m366 v03616\
    /m405;v03246/m366 v03582/m403;v03176/m367 v03582/m406;v03126/m368 v03561/m407;v02766/m353 v031\
    91/m866;v05609/m419 v06696/m878 v07768/m446 v08094/m896;v05637/m419 v06754/m434 v07808/m885 v0\
    8123/m895;v02761/m354 v03253/m396;v05672/m419 v06799/m434 v07854/m446 v08127/m464;v00515/m18;v\
    01366/m349 v02669/m391;v04092/m873 v05560/m880 v05560/m887 v07661/m901;v00499/m20;v01441/m349 \
    v02706/m391;v04122/m873 v05658/m880 v05658/m887 v07672/m900;v01403/m350 v02685/m391;v04109/m87\
    4 v05595/m880 v05623/m887 v07665/m900;v02614/m353 v03182/m395;v05532/m876 v08385/m882 v09652/m\
    889 v10544/m903;v02706/m353 v03237/m866;v05658/m876 v08472/m882 v09720/m889 v10572/m903;v02761\
    /m353 v03179/m866;v05672/m876 v08458/m882 v09725/m890 v10565/m903;v02766/m354 v03249/m867;v056\
    09/m876 v08411/m883 v09678/m890 v10551/m903;v05637/m876 v08431/m883 v09692/m889 v10558/m903;v0\
    0521/m19;v01354/m864 v02610/m870"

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
    3746;v02855 v03367;v05705 v06862 v07917 v08163;v05712 v06875 v07923 v08168;v02897 v03458;v0572\
    6 v06903 v07943 v08191;v00582;v02043 v03025;v04560 v06459 v06459 v08022;v00612;v02122 v03040;v\
    04584 v06501 v06501 v08035;v02080 v03044;v04571 v06466 v06473 v08028;v02795 v03341;v06403 v089\
    08 v10216 v10872;v02829 v03378;v06438 v08949 v10226 v10884;v02850 v03359;v06445 v08942 v10233 \
    v10877;v02892 v03449;v06417 v08921 v10233 v10877;v06424 v08928 v10226 v10884;v00596;v02249 v03\
    065"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520/m369 v03702/m408;v03536/m369 v03718/m408;v03548/m370 v0366\
    5/m409;v03561/m370 v03730/m409;v03582/m370 v03746/m409;v02855/m355 v03367/m397;v05705/m420 v06\
    862/m435 v07917/m447 v08163/m465;v05712/m420 v06875/m435 v07923/m886 v08168/m898;v02897/m355 v\
    03458/m397;v05726/m420 v06903/m435 v07943/m447 v08191/m465;v00582/m23;v02043/m351 v03025/m393;\
    v04560/m875 v06459/m881 v06459/m888 v08022/m902;v00612/m24;v02122/m351 v03040/m393;v04584/m87\
    5 v06501/m881 v06501/m888 v08035/m902;v02080/m351 v03044/m394;v04571/m875 v06466/m881 v06473/m\
    888 v08028/m902;v02795/m355 v03341/m397;v06403/m877 v08908/m884 v10216/m891 v10872/m904;v02829\
    /m355 v03378/m397;v06438/m877 v08949/m884 v10226/m891 v10884/m904;v02850/m355 v03359/m868;v064\
    45/m877 v08942/m884 v10233/m891 v10877/m904;v02892/m355 v03449/m397;v06417/m877 v08921/m884 v1\
    0233/m893 v10877/m905;v06424/m877 v08928/m884 v10226/m893 v10884/m905;v00596/m23;v02249/m865 v\
    03065/m871"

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

end EN.Certificate.ReplayGluingRows.Block017.Rows024From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block017.Rows024From000

open EN.Certificate.ReplayGluingRows.Block017



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520 v03702;v03548 v03665;v03582 v03746;v03561 v03730;v02954 v\
    03387;v05747 v06868 v07955 v08168;v05752 v06916 v07988 v08203;v02994 v03503;v05766 v06935 v080\
    15 v08217;v00612;v02122 v03040;v04584 v06501 v06501 v08035;v00577;v02254 v03061;v04631 v06648 \
    v06648 v08061;v02196 v03080;v04613 v06543 v06578 v08054;v02829 v03378;v06438 v08949 v10226 v10\
    884;v02934 v03467;v06613 v09075 v10247 v10917;v02949 v03375;v06620 v09055 v10254 v10898;v0298\
    9 v03495;v06529 v08995 v10264 v10910;v06564 v09021 v10259 v10924;v00624;v02117 v03044"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03520/m371 v03702/m410;v03548/m372 v03665/m411;v03582/m372 v037\
    46/m411;v03561/m372 v03730/m411;v02954/m356 v03387/m868;v05747/m421 v06868/m879 v07955/m447 v0\
    8168/m899;v05752/m420 v06916/m435 v07988/m447 v08203/m465;v02994/m355 v03503/m397;v05766/m420 \
    v06935/m435 v08015/m447 v08217/m465;v00612/m24;v02122/m351 v03040/m393;v04584/m875 v06501/m88\
    1 v06501/m888 v08035/m902;v00577/m24;v02254/m351 v03061/m393;v04631/m875 v06648/m881 v06648/m8\
    88 v08061/m902;v02196/m351 v03080/m393;v04613/m875 v06543/m881 v06578/m888 v08054/m902;v02829/\
    m355 v03378/m397;v06438/m877 v08949/m884 v10226/m891 v10884/m904;v02934/m355 v03467/m868;v0661\
    3/m877 v09075/m884 v10247/m891 v10917/m904;v02949/m356 v03375/m868;v06620/m877 v09055/m884 v10\
    254/m892 v10898/m904;v02989/m355 v03495/m868;v06529/m877 v08995/m884 v10264/m891 v10910/m905;v\
    06564/m877 v09021/m884 v10259/m891 v10924/m904;v00624/m23;v02117/m865 v03044/m871"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03536 v03653;v03582 v03686;v03582 v03686;v02834 v03301;v0\
      5698 v06817 v07879 v08141;v05712 v06830 v07885 v08147;v02918 v03330;v05733 v06849 v0790\
      5 v08153;v00547;v02101 v02867;v04578 v06480 v06480 v07930;v00542;v02233 v02888;v04625 v0\
      6606 v06606 v07943;v02176 v02909;v04607 v06522 v06557 v07936;v02810 v03292;v06431 v0893\
      5 v10221 v10759;v02846 v03310;v06592 v09041 v10233 v10773;v02825 v03289;v06599 v09034 v1\
      0226 v10766;v02909 v03326;v06522 v08982 v10240 v10780;v06557 v09008 v10240 v10787;v00561\
      \x3bv02228 v02892"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03536/m373 v03653/m408;v03582/m373 v03686/m408;v03582/m374 v03\
    686/m410;v02834/m356 v03301/m868;v05698/m421 v06817/m879 v07879/m447 v08141/m899;v05712/m421 v\
    06830/m435 v07885/m886 v08147/m898;v02918/m356 v03330/m470;v05733/m421 v06849/m435 v07905/m44\
    7 v08153/m465;v00547/m23;v02101/m351 v02867/m393;v04578/m875 v06480/m881 v06480/m888 v07930/m9\
    02;v00542/m24;v02233/m351 v02888/m393;v04625/m875 v06606/m881 v06606/m888 v07943/m902;v02176/m\
    351 v02909/m393;v04607/m875 v06522/m881 v06557/m888 v07936/m902;v02810/m356 v03292/m397;v06431\
    /m877 v08935/m884 v10221/m892 v10759/m904;v02846/m356 v03310/m868;v06592/m877 v09041/m884 v102\
    33/m892 v10773/m904;v02825/m356 v03289/m868;v06599/m877 v09034/m884 v10226/m892 v10766/m904;v0\
    2909/m356 v03326/m868;v06522/m877 v08982/m884 v10240/m894 v10780/m904;v06557/m877 v09008/m884 \
    v10240/m892 v10787/m904;v00561/m23;v02228/m865 v02892/m871"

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

end EN.Certificate.ReplayGluingRows.Block017.Rows024From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block017.Rows032From000

open EN.Certificate.ReplayGluingRows.Block017



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616 v03730;v03632 v03746;v02973 v03416;v05759 v06889 v0796\
    2 v08180;v05785 v06947 v07994 v08184;v03049 v03453;v05802 v06986 v08035 v08191;v00641;v02060 v\
    02871;v04566 v06410 v06410 v07892;v00660;v02143 v02913;v04590 v06452 v06452 v07905;v02080 v028\
    92;v04571 v06417 v06424 v07898;v02871 v03399;v06410 v08915 v10221 v10759;v02968 v03428;v06487 \
    v08963 v10240 v10787;v02964 v03412;v06494 v08956 v10240 v10780;v03044 v03449;v06466 v08921 v10\
    226 v10766;v06473 v08928 v10233 v10773;v00645;v02266 v03006"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616/m369 v03730/m471;v03632/m369 v03746/m472;v02973/m3\
      56 v03416/m470;v05759/m421 v06889/m879 v07962/m447 v08180/m899;v05785/m421 v06947/m435 v\
      07994/m886 v08184/m930;v03049/m355 v03453/m470;v05802/m420 v06986/m435 v08035/m447 v0819\
      1/m488;v00641/m23;v02060/m351 v02871/m394;v04566/m875 v06410/m881 v06410/m888 v07892/m90\
      2;v00660/m24;v02143/m352 v02913/m394;v04590/m914 v06452/m881 v06452/m888 v07905/m902;v02\
      080/m352 v02892/m394;v04571/m914 v06417/m881 v06424/m888 v07898/m902;v02871/m355 v03399/\
      m397;v06410/m877 v08915/m884 v10221/m893 v10759/m905;v02968/m355 v03428/m470;v06487/m87\
      7 v08963/m916 v10240/m927 v10787/m905;v02964/m356 v03412/m868;v06494/m877 v08956/m916 v1\
      0240/m928 v10780/m905;v03044/m355 v03449/m470;v06466/m877 v08921/m916 v10226/m927 v10766\
      /m905;v06473/m877 v08928/m916 v10233/m927 v10773/m905;v00645/m25;v02266/m906 v03006/m908"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616 v03730;v02994 v03437;v05766 v06896 v07968 v08184;v0579\
    0 v06954 v08008 v08213;v03085 v03499;v05816 v06999 v08054 v08217;v00660;v02143 v02968;v04590 v\
    06487 v06487 v07962;v00636;v02271 v03010;v04637 v06627 v06627 v07975;v02196 v02989;v04613 v065\
    29 v06564 v07968;v02913 v03428;v06452 v08963 v10240 v10837;v03010 v03483;v06627 v09082 v10271 \
    v10865;v02985 v03425;v06641 v09068 v10264 v10858;v03080 v03495;v06543 v08995 v10259 v10844;v06\
    578 v09021 v10264 v10851;v00667;v02134 v02909"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03616/m371 v03730/m472;v02994/m356 v03437/m868;v05766/m421 v\
    06896/m879 v07968/m447 v08184/m899;v05790/m421 v06954/m435 v08008/m886 v08213/m898;v03085/m35\
    6 v03499/m470;v05816/m421 v06999/m435 v08054/m447 v08217/m488;v00660/m26;v02143/m351 v02968/m3\
    94;v04590/m875 v06487/m881 v06487/m888 v07962/m902;v00636/m24;v02271/m351 v03010/m394;v04637/m\
    875 v06627/m881 v06627/m888 v07975/m902;v02196/m352 v02989/m394;v04613/m914 v06529/m881 v06564\
    /m888 v07968/m902;v02913/m355 v03428/m397;v06452/m877 v08963/m884 v10240/m893 v10837/m905;v030\
    10/m355 v03483/m868;v06627/m877 v09082/m884 v10271/m891 v10865/m905;v02985/m356 v03425/m868;v0\
    6641/m877 v09068/m884 v10264/m892 v10858/m905;v03080/m356 v03495/m907;v06543/m877 v08995/m916 \
    v10259/m927 v10844/m905;v06578/m877 v09021/m916 v10264/m928 v10851/m905;v00667/m26;v02134/m90\
    6 v02909/m908"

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

end EN.Certificate.ReplayGluingRows.Block017.Rows032From000

end

noncomputable section

namespace EN.Certificate.ReplayGluingRows.Block017.Rows032From000

open EN.Certificate.ReplayGluingRows.Block017



/-- The pattern keys and flag relabelings for row 034 starting at column 000. -/
noncomputable def Row034From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01556 v02307;v04160 v04651 v05704 v06823;v04167 v04657 v057\
    11 v06829;v01619 v02360;v04179 v04668 v05739 v06854;v00322;v01139 v02063;v03990 v05246 v05246 \
    v07513;v00353;v01202 v02083;v04060 v05379 v05379 v07525;v01236 v02146;v04041 v05323 v05351 v07\
    519;v01481 v02306;v04265 v05894 v06416 v08920;v01576 v02321;v04291 v05924 v06479 v08934;v0155\
    5 v02305;v04284 v05917 v06472 v08927;v01618 v02358;v04300 v05933 v06500 v08962;v04307 v05940 v\
    06493 v08969;v00325;v01985 v02606"

/-- The serialization and relabeling witnesses for row 034 from column 000. -/
noncomputable def Row034From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01556/m128 v02307/m165;v04160/m203 v04651/m792 v05704/m227 \
    v06823/m807;v04167/m776 v04657/m791 v05711/m227 v06829/m235;v01619/m128 v02360/m163;v04179/m20\
    3 v04668/m217 v05739/m227 v06854/m235;v00322/m11;v01139/m124 v02063/m158;v03990/m779 v05246/m7\
    95 v05246/m802 v07513/m809;v00353/m11;v01202/m124 v02083/m158;v04060/m779 v05379/m795 v05379/m\
    802 v07525/m810;v01236/m124 v02146/m158;v04041/m779 v05323/m795 v05351/m802 v07519/m810;v01481\
    /m128 v02306/m163;v04265/m782 v05894/m797 v06416/m805 v08920/m812;v01576/m128 v02321/m773;v042\
    91/m782 v05924/m797 v06479/m805 v08934/m813;v01555/m128 v02305/m165;v04284/m782 v05917/m797 v0\
    6472/m805 v08927/m813;v01618/m128 v02358/m773;v04300/m785 v05933/m800 v06500/m805 v08962/m813;\
    v04307/m782 v05940/m797 v06493/m805 v08969/m813;v00325/m10;v01985/m132 v02606/m173"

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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16006 v16167 v16378 v16642 v16378 v16642 v18344 v18792 v16\
    847 v21740 v18354 v22445 v18354 v22445 v25727 v26383;v16007 v16168 v16379 v16643 v16386 v1665\
    1 v18347 v18795 v16842 v21734 v18345 v22436 v18359 v22454 v25728 v26385;v04179 v04668 v05765 v\
    06895;v16009 v16170 v16383 v16647 v16387 v16653 v18351 v18800 v16850 v21744 v18357 v22451 v183\
    63 v22459 v25732 v26392;v00898;v03977 v04569 v05509 v06665;v16023 v16438 v16438 v17752 v16914 \
    v18468 v22227 v22810 v16914 v22227 v18468 v22810 v18988 v26108 v26108 v30632;v00913;v04009 v04\
    575 v05593 v06678;v16026 v16445 v16445 v17753 v16925 v18478 v22237 v22812 v16925 v22237 v1847\
    8 v22812 v19000 v26126 v26126 v30634;v04021 v04593 v05600 v06692;v16028 v16447 v16448 v17756 v\
    16921 v18479 v22238 v22814 v16927 v22241 v18481 v22818 v19001 v26127 v26128 v30636;v04136 v046\
    50 v05710 v06865;v16047 v16486 v16580 v17824 v16972 v18559 v22282 v22852 v17137 v22397 v18737 \
    v23077 v19146 v26219 v26319 v30669;v04166 v04655 v05756 v06878;v16053 v16493 v16589 v17826 v16\
    994 v18578 v22292 v22854 v17150 v22407 v18749 v23080 v19171 v26247 v26347 v30671;v04159 v0464\
    9 v05702 v06820;v16052 v16492 v16588 v17825 v16980 v18568 v22273 v22844 v17149 v22405 v18748 v\
    23078 v19163 v26229 v26338 v30660;v04178 v04666 v05763 v06892;v16055 v16495 v16592 v17830 v169\
    95 v18579 v22293 v22856 v17153 v22411 v18752 v23086 v19172 v26248 v26349 v30673;v16056 v16496 \
    v16591 v17831 v16997 v18581 v22296 v22860 v17151 v22408 v18750 v23082 v19173 v26249 v26348 v30\
    676;v00901;v04794 v05510 v07225 v07722"

/-- The serialization and relabeling witnesses for row 035 from column 000. -/
noncomputable def Row035From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16006/m723 v16167/m954 v16378/m962 v16642/m968 v16378/m97\
    6 v16642/m982 v18344/m738 v18792/m740 v16847/m741 v21740/m1003 v18354/m1007 v22445/m1010 v1835\
    4/m1015 v22445/m1018 v25727/m1022 v26383/m749;v16007/m940 v16168/m953 v16379/m962 v16643/m734 \
    v16386/m977 v16651/m983 v18347/m986 v18795/m989 v16842/m994 v21734/m1002 v18345/m1007 v22436/m\
    744 v18359/m745 v22454/m1018 v25728/m1022 v26385/m1025;v04179/m711 v04668/m922 v05765/m932 v06\
    895/m937;v16009/m723 v16170/m952 v16383/m962 v16647/m734 v16387/m976 v16653/m982 v18351/m986 v\
    18800/m989 v16850/m741 v21744/m1001 v18357/m743 v22451/m744 v18363/m1015 v22459/m1018 v25732/m\
    1022 v26392/m1025;v00898/m120;v03977/m909 v04569/m919 v05509/m931 v06665/m936;v16023/m943 v164\
    38/m955 v16438/m963 v17752/m969 v16914/m978 v18468/m984 v22227/m987 v22810/m990 v16914/m996 v2\
    2227/m1004 v18468/m1008 v22810/m1011 v18988/m1016 v26108/m1019 v26108/m1023 v30632/m1026;v0091\
    3/m120;v04009/m909 v04575/m919 v05593/m931 v06678/m936;v16026/m943 v16445/m955 v16445/m963 v17\
    753/m971 v16925/m978 v18478/m984 v22237/m987 v22812/m991 v16925/m996 v22237/m1004 v18478/m100\
    8 v22812/m1012 v19000/m1016 v26126/m1019 v26126/m1023 v30634/m1027;v04021/m909 v04593/m919 v05\
    600/m931 v06692/m936;v16028/m943 v16447/m955 v16448/m963 v17756/m971 v16921/m979 v18479/m984 v\
    22238/m987 v22814/m991 v16927/m996 v22241/m1004 v18481/m1008 v22818/m1012 v19001/m1016 v26127/\
    m1019 v26128/m1023 v30636/m1027;v04136/m711 v04650/m922 v05710/m717 v06865/m937;v16047/m946 v1\
    6486/m957 v16580/m965 v17824/m972 v16972/m980 v18559/m985 v22282/m988 v22852/m992 v17137/m998 \
    v22397/m1005 v18737/m1009 v23077/m1013 v19146/m1017 v26219/m1020 v26319/m1024 v30669/m1028;v04\
    166/m711 v04655/m924 v05756/m932 v06878/m937;v16053/m946 v16493/m957 v16589/m965 v17826/m974 v\
    16994/m980 v18578/m985 v22292/m988 v22854/m993 v17150/m998 v22407/m1005 v18749/m1009 v23080/m1\
    014 v19171/m1017 v26247/m1020 v26347/m1024 v30671/m1029;v04159/m711 v04649/m925 v05702/m932 v0\
    6820/m937;v16052/m946 v16492/m957 v16588/m965 v17825/m974 v16980/m980 v18568/m985 v22273/m988 \
    v22844/m993 v17149/m998 v22405/m1005 v18748/m1009 v23078/m1014 v19163/m1017 v26229/m1020 v2633\
    8/m1024 v30660/m1029;v04178/m711 v04666/m924 v05763/m932 v06892/m937;v16055/m946 v16495/m957 v\
    16592/m965 v17830/m974 v16995/m980 v18579/m985 v22293/m988 v22856/m993 v17153/m998 v22411/m100\
    5 v18752/m1009 v23086/m1014 v19172/m1017 v26248/m1020 v26349/m1024 v30673/m1029;v16056/m946 v1\
    6496/m957 v16591/m965 v17831/m974 v16997/m980 v18581/m985 v22296/m988 v22860/m993 v17151/m998 \
    v22408/m1005 v18750/m1009 v23082/m1014 v19173/m1017 v26249/m1020 v26348/m1024 v30676/m1029;v00\
    901/m119;v04794/m915 v05510/m929 v07225/m933 v07722/m938"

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

end EN.Certificate.ReplayGluingRows.Block017.Rows032From000

end
