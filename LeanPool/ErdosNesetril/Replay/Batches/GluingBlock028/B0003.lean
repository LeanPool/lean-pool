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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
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
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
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
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P016
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block023.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P008
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock028.B0003 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows032From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 036 starting at column 000. -/
noncomputable def Row036From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01751 v03274;v01759 v03286;v01759 v03286;v03286 v03665;v0\
    3286 v03665;v03323 v03686;v03274 v03641;v03286 v03653;v03286 v03653;v00547;v02101 v03212;v0457\
    8 v06703 v06703 v08101;v00547;v02101 v03212;v04578 v06703 v06703 v08101;v02176 v03257;v04607 v\
    06735 v06760 v08127;v00526;v02213 v03269;v04620 v06805 v06805 v08133;v00563;v01468 v02841;v020\
    96 v03203;v05220 v08684 v08350 v10628;v00553;v01505 v02883;v02092 v03200;v05283 v08733 v08404 \
    v10670;v02171 v03249;v05290 v08775 v08411 v10677;v00531;v01449 v02786;v02208 v03265"

/-- The serialization and relabeling witnesses for row 036 from column 000. -/
noncomputable def Row036From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01751/m6822 v03274/m6855;v01759/m6826 v03286/m6856;v\
      01759/m6827 v03286/m6858;v03286/m6831 v03665/m6859;v03286/m6832 v03665/m6861;v03323/m683\
      1 v03686/m6859;v03274/m6831 v03641/m6859;v03286/m6833 v03653/m6859;v03286/m6834 v03653/m\
      6861;v00547/m6485;v02101/m6812 v03212/m6839;v04578/m6874 v06703/m6880 v06703/m6885 v0810\
      1/m6891;v00547/m6486;v02101/m6813 v03212/m6840;v04578/m6875 v06703/m6881 v06703/m6886 v0\
      8101/m6892;v02176/m6812 v03257/m6839;v04607/m6874 v06735/m6880 v06760/m6885 v08127/m6891\
      \x3bv00526/m6487;v02213/m6812 v03269/m6841;v04620/m6874 v06805/m6880 v06805/m6885 v08133\
      /m6891;v00563/m6485;v01468/m6816 v02841/m6847;v02096/m6812 v03203/m6839;v05220/m6877 v08\
      684/m6883 v08350/m6888 v10628/m6896;v00553/m6486;v01505/m6816 v02883/m6847;v02092/m6813 \
      v03200/m6840;v05283/m6877 v08733/m6883 v08404/m6888 v10670/m6896;v02171/m6813 v03249/m68\
      40;v05290/m6877 v08775/m6883 v08411/m6888 v10677/m6896;v00531/m6488;v01449/m6817 v02786/\
      m6847;v02208/m6813 v03265/m6840"

/-- The block column at an offset from column 000 in row 036. -/
noncomputable def Row036From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 036 from column 000. -/
def Row036From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 36) (Row036From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row036From000Witnesses[j.val]?.getD []) (Row036From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 036 from column 000. -/
abbrev Row036From000Claim (j : Fin 69) : Prop := Row036From000Test j = true

theorem Row036From000Tail : ∀ j : Fin 33, Row036From000Claim (indexAfter (n := 69) 36 j) := by
  exact RowCheck000325.sound (fun j : Fin 33 => Row036From000Test (indexAfter (n := 69) 36 j))
    (by checked_rfl)

theorem Row036From000Check : ∀ j : Fin 69, 36 ≤ j.val + 0 → Row036From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 36) Row036From000Tail j hupper


theorem Row036From000OK (j : Fin 69) (hupper : 36 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 36).val] = some F ∧
      decodeFlag root block.flags[(Row036From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row036From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row036From000Check j hupper)



/-- The pattern keys and flag relabelings for row 037 starting at column 000. -/
noncomputable def Row037From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791 v03356;v01819 v03409;v03372 v03718;v03422 v03746;v\
    03492 v03746;v03307 v03665;v03372 v03665;v03422 v03686;v00612;v02122 v03157;v04584 v06682 v066\
    82 v08085;v00660;v02143 v03170;v04590 v06689 v06689 v08090;v02196 v03186;v04613 v06722 v06747 \
    v08094;v00542;v02233 v03207;v04625 v06786 v06786 v08101;v00624;v01544 v02822;v02117 v03153;v05\
    227 v08677 v08344 v10439;v00667;v01602 v02906;v02134 v03166;v05318 v08726 v08378 v10460;v0219\
    1 v03182;v05325 v08768 v08385 v10467;v00561;v01465 v02807;v02228 v03203"

/-- The serialization and relabeling witnesses for row 037 from column 000. -/
noncomputable def Row037From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791/m6829 v03356/m6855;v01819/m6828 v03409/m6855;v0337\
    2/m6831 v03718/m6859;v03422/m6832 v03746/m6864;v03492/m6831 v03746/m6865;v03307/m6831 v03665/m\
    6864;v03372/m6833 v03665/m6865;v03422/m6834 v03686/m6868;v00612/m6487;v02122/m6812 v03157/m684\
    1;v04584/m6874 v06682/m6880 v06682/m6885 v08085/m6891;v00660/m6487;v02143/m6813 v03170/m6841;v\
    04590/m6875 v06689/m6881 v06689/m6886 v08090/m6892;v02196/m6812 v03186/m6841;v04613/m6874 v067\
    22/m6880 v06747/m6885 v08094/m6893;v00542/m6487;v02233/m6812 v03207/m6841;v04625/m6874 v06786/\
    m6880 v06786/m6885 v08101/m6893;v00624/m6487;v01544/m6817 v02822/m6846;v02117/m6812 v03153/m68\
    39;v05227/m6877 v08677/m6883 v08344/m6888 v10439/m6896;v00667/m6486;v01602/m6817 v02906/m6846;\
    v02134/m6813 v03166/m6840;v05318/m6877 v08726/m6883 v08378/m6889 v10460/m6896;v02191/m6812 v03\
    182/m6841;v05325/m6877 v08768/m6883 v08385/m6889 v10467/m6896;v00561/m6487;v01465/m6817 v02807\
    /m6847;v02228/m6812 v03203/m6841"

/-- The block column at an offset from column 000 in row 037. -/
noncomputable def Row037From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 037 from column 000. -/
def Row037From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 37) (Row037From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row037From000Witnesses[j.val]?.getD []) (Row037From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 037 from column 000. -/
abbrev Row037From000Claim (j : Fin 69) : Prop := Row037From000Test j = true

theorem Row037From000Tail : ∀ j : Fin 32, Row037From000Claim (indexAfter (n := 69) 37 j) := by
  exact RowCheck000325.sound (fun j : Fin 32 => Row037From000Test (indexAfter (n := 69) 37 j))
    (by checked_rfl)

theorem Row037From000Check : ∀ j : Fin 69, 37 ≤ j.val + 0 → Row037From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 37) Row037From000Tail j hupper


theorem Row037From000OK (j : Fin 69) (hupper : 37 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 37).val] = some F ∧
      decodeFlag root block.flags[(Row037From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row037From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row037From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block028.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows032From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 038 starting at column 000. -/
noncomputable def Row038From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791 v03356;v03422 v03746;v03372 v03718;v03492 v0\
      3746;v03307 v03665;v03422 v03686;v03372 v03665;v00660;v02143 v03170;v04590 v06689 v0668\
      9 v08090;v00612;v02122 v03157;v04584 v06682 v06682 v08085;v02196 v03186;v04613 v06722 v0\
      6747 v08094;v00542;v02233 v03207;v04625 v06786 v06786 v08101;v00665;v01605 v02961;v0213\
      8 v03166;v05255 v08698 v08378 v10495;v00617;v01681 v03035;v02113 v03150;v05381 v08747 v0\
      8452 v10516;v02187 v03179;v05395 v08789 v08458 v10523;v00551;v01502 v02862;v02224 v03200"

/-- The serialization and relabeling witnesses for row 038 from column 000. -/
noncomputable def Row038From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01791/m6830 v03356/m6857;v03422/m6831 v03746/m6859\
      \x3bv03372/m6832 v03718/m6861;v03492/m6832 v03746/m6863;v03307/m6832 v03665/m6866;v03422\
      /m6833 v03686/m6865;v03372/m6834 v03665/m6867;v00660/m6488;v02143/m6812 v03170/m6842;v04\
      590/m6874 v06689/m6880 v06689/m6885 v08090/m6891;v00612/m6488;v02122/m6813 v03157/m6842;\
      v04584/m6875 v06682/m6881 v06682/m6886 v08085/m6892;v02196/m6813 v03186/m6842;v04613/m68\
      75 v06722/m6881 v06747/m6886 v08094/m6894;v00542/m6488;v02233/m6813 v03207/m6842;v04625/\
      m6875 v06786/m6881 v06786/m6886 v08101/m6894;v00665/m6488;v01605/m6816 v02961/m6846;v021\
      38/m6812 v03166/m6842;v05255/m6877 v08698/m6883 v08378/m6888 v10495/m6896;v00617/m6488;v\
      01681/m6817 v03035/m6847;v02113/m6813 v03150/m6840;v05381/m6877 v08747/m6883 v08452/m688\
      8 v10516/m6896;v02187/m6813 v03179/m6842;v05395/m6877 v08789/m6883 v08458/m6889 v10523/m\
      6896;v00551/m6488;v01502/m6817 v02862/m6847;v02224/m6813 v03200/m6842"

/-- The block column at an offset from column 000 in row 038. -/
noncomputable def Row038From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 038 from column 000. -/
def Row038From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 38) (Row038From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row038From000Witnesses[j.val]?.getD []) (Row038From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 038 from column 000. -/
abbrev Row038From000Claim (j : Fin 69) : Prop := Row038From000Test j = true

theorem Row038From000Tail : ∀ j : Fin 31, Row038From000Claim (indexAfter (n := 69) 38 j) := by
  exact RowCheck000325.sound (fun j : Fin 31 => Row038From000Test (indexAfter (n := 69) 38 j))
    (by checked_rfl)

theorem Row038From000Check : ∀ j : Fin 69, 38 ≤ j.val + 0 → Row038From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 38) Row038From000Tail j hupper


theorem Row038From000OK (j : Fin 69) (hupper : 38 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 38).val] = some F ∧
      decodeFlag root block.flags[(Row038From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row038From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row038From000Check j hupper)



/-- The pattern keys and flag relabelings for row 039 starting at column 000. -/
noncomputable def Row039From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641 v03759;v03653 v03767;v03665 v03767;v03653 v\
      03767;v03665 v03767;v03686 v03779;v00687;v02287 v03350;v04642 v06855 v06855 v08157;v0071\
      3;v02303 v03367;v04647 v06862 v06862 v08163;v02319 v03387;v04652 v06868 v06875 v08168;v0\
      0700;v02339 v03458;v04658 v06903 v06903 v08191;v00690;v02283 v03341;v02283 v03341;v0588\
      4 v08908 v08908 v10872;v00709;v02334 v03449;v02298 v03359;v05888 v08921 v08942 v10877;v0\
      2315 v03378;v05895 v08928 v08949 v10884;v00709;v02298 v03359;v02334 v03449"

/-- The serialization and relabeling witnesses for row 039 from column 000. -/
noncomputable def Row039From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641/m6835 v03759/m6869;v03653/m6835 v03767/m686\
      9;v03665/m6836 v03767/m6871;v03653/m6837 v03767/m6872;v03665/m6838 v03767/m6873;v03686/m\
      6836 v03779/m6870;v00687/m6494;v02287/m6814 v03350/m6843;v04642/m6876 v06855/m6882 v0685\
      5/m6887 v08157/m6895;v00713/m6489;v02303/m6814 v03367/m6843;v04647/m6876 v06862/m6882 v0\
      6862/m6887 v08163/m6895;v02319/m6814 v03387/m6843;v04652/m6876 v06868/m6882 v06875/m688\
      7 v08168/m6895;v00700/m6498;v02339/m6814 v03458/m6843;v04658/m6876 v06903/m6882 v06903/m\
      6887 v08191/m6895;v00690/m6489;v02283/m6818 v03341/m6848;v02283/m6814 v03341/m6843;v0588\
      4/m6879 v08908/m6884 v08908/m6890 v10872/m6898;v00709/m6491;v02334/m6818 v03449/m6848;v0\
      2298/m6815 v03359/m6844;v05888/m6878 v08921/m6884 v08942/m6890 v10877/m6897;v02315/m681\
      4 v03378/m6843;v05895/m6878 v08928/m6884 v08949/m6890 v10884/m6897;v00709/m6498;v02298/m\
      6819 v03359/m6849;v02334/m6814 v03449/m6843"

/-- The block column at an offset from column 000 in row 039. -/
noncomputable def Row039From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 039 from column 000. -/
def Row039From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 39) (Row039From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row039From000Witnesses[j.val]?.getD []) (Row039From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 039 from column 000. -/
abbrev Row039From000Claim (j : Fin 69) : Prop := Row039From000Test j = true

theorem Row039From000Tail : ∀ j : Fin 30, Row039From000Claim (indexAfter (n := 69) 39 j) := by
  exact RowCheck000325.sound (fun j : Fin 30 => Row039From000Test (indexAfter (n := 69) 39 j))
    (by checked_rfl)

theorem Row039From000Check : ∀ j : Fin 69, 39 ≤ j.val + 0 → Row039From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 39) Row039From000Tail j hupper


theorem Row039From000OK (j : Fin 69) (hupper : 39 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 39).val] = some F ∧
      decodeFlag root block.flags[(Row039From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row039From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row039From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block028.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows040From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 040 starting at column 000. -/
noncomputable def Row040From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641 v03759;v03665 v03767;v03653 v03767;v03686 v0377\
    9;v03665 v03767;v00713;v02303 v03367;v04647 v06862 v06862 v08163;v00687;v02287 v03350;v04642 v\
    06855 v06855 v08157;v02319 v03387;v04652 v06868 v06875 v08168;v00700;v02339 v03458;v04658 v069\
    03 v06903 v08191;v00709;v02334 v03449;v02298 v03359;v05888 v08921 v08942 v10877;v00684;v02394 \
    v03511;v02279 v03338;v05905 v08970 v09048 v10891;v02311 v03375;v05918 v08976 v09055 v10898;v00\
    703;v02330 v03446;v02330 v03446"

/-- The serialization and relabeling witnesses for row 040 from column 000. -/
noncomputable def Row040From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641/m6908 v03759/m6919;v03665/m6909 v03767/m6923;v0\
    3653/m6910 v03767/m6926;v03686/m6909 v03779/m6920;v03665/m6911 v03767/m6927;v00713/m6489;v0230\
    3/m6814 v03367/m6843;v04647/m6876 v06862/m6882 v06862/m6887 v08163/m6895;v00687/m6496;v02287/m\
    6815 v03350/m6844;v04642/m6937 v06855/m6943 v06855/m6948 v08157/m6950;v02319/m6815 v03387/m684\
    4;v04652/m6937 v06868/m6943 v06875/m6948 v08168/m6950;v00700/m6500;v02339/m6815 v03458/m6844;v\
    04658/m6937 v06903/m6943 v06903/m6948 v08191/m6950;v00709/m6491;v02334/m6818 v03449/m6848;v022\
    98/m6815 v03359/m6844;v05888/m6878 v08921/m6884 v08942/m6890 v10877/m6897;v00684/m6497;v02394/\
    m6819 v03511/m6849;v02279/m6902 v03338/m6844;v05905/m6878 v08970/m6884 v09048/m6890 v10891/m68\
    97;v02311/m6902 v03375/m6844;v05918/m6878 v08976/m6884 v09055/m6890 v10898/m6897;v00703/m6496;\
    v02330/m6819 v03446/m6849;v02330/m6815 v03446/m6844"

/-- The block column at an offset from column 000 in row 040. -/
noncomputable def Row040From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 040 from column 000. -/
def Row040From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 40) (Row040From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row040From000Witnesses[j.val]?.getD []) (Row040From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 040 from column 000. -/
abbrev Row040From000Claim (j : Fin 69) : Prop := Row040From000Test j = true

theorem Row040From000Tail : ∀ j : Fin 29, Row040From000Claim (indexAfter (n := 69) 40 j) := by
  exact RowCheck000325.sound (fun j : Fin 29 => Row040From000Test (indexAfter (n := 69) 40 j))
    (by checked_rfl)

theorem Row040From000Check : ∀ j : Fin 69, 40 ≤ j.val + 0 → Row040From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 40) Row040From000Tail j hupper


theorem Row040From000OK (j : Fin 69) (hupper : 40 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 40).val] = some F ∧
      decodeFlag root block.flags[(Row040From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row040From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row040From000Check j hupper)



/-- The pattern keys and flag relabelings for row 041 starting at column 000. -/
noncomputable def Row041From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718 v03767;v03686 v03779;v03746 v03779;v03746 v037\
    79;v00713;v02303 v03301;v04647 v06817 v06817 v08141;v00713;v02303 v03301;v04647 v06817 v06817 \
    v08141;v02319 v03318;v04652 v06824 v06830 v08147;v00719;v02356 v03330;v04664 v06849 v06849 v08\
    153;v00709;v02334 v03399;v02298 v03292;v05888 v08915 v08935 v10759;v00707;v02411 v03449;v0229\
    5 v03289;v05912 v08921 v09034 v10766;v02311 v03310;v05918 v08928 v09041 v10773;v00723;v02348 v\
    03412;v02348 v03326"

/-- The serialization and relabeling witnesses for row 041 from column 000. -/
noncomputable def Row041From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718/m6835 v03767/m6924;v03686/m6913 v03779/m6\
      921;v03746/m6835 v03779/m6922;v03746/m6908 v03779/m6925;v00713/m6490;v02303/m6900 v03301\
      /m6843;v04647/m6936 v06817/m6882 v06817/m6887 v08141/m6895;v00713/m6493;v02303/m6903 v03\
      301/m6844;v04647/m6940 v06817/m6943 v06817/m6948 v08141/m6950;v02319/m6901 v03318/m6843;\
      v04652/m6938 v06824/m6882 v06830/m6887 v08147/m6895;v00719/m6503;v02356/m6901 v03330/m69\
      15;v04664/m6938 v06849/m6882 v06849/m6887 v08153/m6895;v00709/m6492;v02334/m6904 v03399/\
      m6848;v02298/m6901 v03292/m6843;v05888/m6941 v08915/m6884 v08935/m6890 v10759/m6897;v007\
      07/m6493;v02411/m6818 v03449/m6917;v02295/m6903 v03289/m6844;v05912/m6878 v08921/m6944 v\
      09034/m6890 v10766/m6897;v02311/m6903 v03310/m6844;v05918/m6941 v08928/m6944 v09041/m689\
      0 v10773/m6897;v00723/m6899;v02348/m6906 v03412/m6849;v02348/m6903 v03326/m6844"

/-- The block column at an offset from column 000 in row 041. -/
noncomputable def Row041From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 041 from column 000. -/
def Row041From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 41) (Row041From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row041From000Witnesses[j.val]?.getD []) (Row041From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 041 from column 000. -/
abbrev Row041From000Claim (j : Fin 69) : Prop := Row041From000Test j = true

theorem Row041From000Tail : ∀ j : Fin 28, Row041From000Claim (indexAfter (n := 69) 41 j) := by
  exact RowCheck000325.sound (fun j : Fin 28 => Row041From000Test (indexAfter (n := 69) 41 j))
    (by checked_rfl)

theorem Row041From000Check : ∀ j : Fin 69, 41 ≤ j.val + 0 → Row041From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 41) Row041From000Tail j hupper


theorem Row041From000OK (j : Fin 69) (hupper : 41 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 41).val] = some F ∧
      decodeFlag root block.flags[(Row041From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row041From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row041From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block028.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows040From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 042 starting at column 000. -/
noncomputable def Row042From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641 v03759;v03665 v03767;v03665 v03767;v00700;v02\
    339 v03458;v04658 v06903 v06903 v08191;v00700;v02339 v03458;v04658 v06903 v06903 v08191;v0238\
    3 v03503;v04678 v06935 v06960 v08217;v00679;v02399 v03515;v04684 v07005 v07005 v08223;v00709;v\
    02298 v03359;v02334 v03449;v05888 v08942 v08921 v10877;v00703;v02330 v03446;v02330 v03446;v059\
    25 v08988 v08988 v10905;v02378 v03495;v05934 v09014 v08995 v10910;v00684;v02279 v03338;v02394 \
    v03511"

/-- The serialization and relabeling witnesses for row 042 from column 000. -/
noncomputable def Row042From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03641/m6913 v03759/m6928;v03665/m6912 v03767/m\
      6929;v03665/m6914 v03767/m6931;v00700/m6498;v02339/m6814 v03458/m6843;v04658/m6876 v0690\
      3/m6882 v06903/m6887 v08191/m6895;v00700/m6500;v02339/m6815 v03458/m6844;v04658/m6937 v0\
      6903/m6943 v06903/m6948 v08191/m6950;v02383/m6814 v03503/m6843;v04678/m6876 v06935/m688\
      2 v06960/m6887 v08217/m6895;v00679/m6503;v02399/m6814 v03515/m6915;v04684/m6876 v07005/m\
      6882 v07005/m6887 v08223/m6895;v00709/m6498;v02298/m6819 v03359/m6849;v02334/m6814 v0344\
      9/m6843;v05888/m6879 v08942/m6884 v08921/m6890 v10877/m6898;v00703/m6496;v02330/m6819 v0\
      3446/m6849;v02330/m6815 v03446/m6844;v05925/m6879 v08988/m6884 v08988/m6890 v10905/m6898\
      \x3bv02378/m6815 v03495/m6844;v05934/m6879 v09014/m6884 v08995/m6890 v10910/m6898;v00684\
      /m6503;v02279/m6906 v03338/m6849;v02394/m6815 v03511/m6844"

/-- The block column at an offset from column 000 in row 042. -/
noncomputable def Row042From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 042 from column 000. -/
def Row042From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 42) (Row042From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row042From000Witnesses[j.val]?.getD []) (Row042From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 042 from column 000. -/
abbrev Row042From000Claim (j : Fin 69) : Prop := Row042From000Test j = true

theorem Row042From000Tail : ∀ j : Fin 27, Row042From000Claim (indexAfter (n := 69) 42 j) := by
  exact RowCheck000325.sound (fun j : Fin 27 => Row042From000Test (indexAfter (n := 69) 42 j))
    (by checked_rfl)

theorem Row042From000Check : ∀ j : Fin 69, 42 ≤ j.val + 0 → Row042From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 42) Row042From000Tail j hupper


theorem Row042From000OK (j : Fin 69) (hupper : 42 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 42).val] = some F ∧
      decodeFlag root block.flags[(Row042From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row042From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row042From000Check j hupper)



/-- The pattern keys and flag relabelings for row 043 starting at column 000. -/
noncomputable def Row043From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718 v03767;v03746 v03779;v00700;v02339 v03403;v0\
    4658 v06882 v06882 v08175;v00719;v02356 v03416;v04664 v06889 v06889 v08180;v02383 v03432;v0467\
    8 v06922 v06947 v08184;v00695;v02415 v03453;v04689 v06986 v06986 v08191;v00709;v02298 v03292;v\
    02334 v03399;v05888 v08935 v08915 v10759;v00723;v02348 v03326;v02348 v03412;v05930 v08982 v089\
    56 v10780;v02378 v03428;v05934 v09008 v08963 v10787;v00707;v02295 v03289;v02411 v03449"

/-- The serialization and relabeling witnesses for row 043 from column 000. -/
noncomputable def Row043From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718/m6837 v03767/m6930;v03746/m6914 v03779/\
      m6933;v00700/m6499;v02339/m6900 v03403/m6915;v04658/m6936 v06882/m6882 v06882/m6887 v081\
      75/m6895;v00719/m6504;v02356/m6815 v03416/m6915;v04664/m6937 v06889/m6943 v06889/m6948 v\
      08180/m6950;v02383/m6900 v03432/m6915;v04678/m6936 v06922/m6882 v06947/m6887 v08184/m695\
      1;v00695/m6502;v02415/m6814 v03453/m6915;v04689/m6876 v06986/m6882 v06986/m6887 v08191/m\
      6951;v00709/m6499;v02298/m6905 v03292/m6848;v02334/m6900 v03399/m6843;v05888/m6942 v0893\
      5/m6884 v08915/m6890 v10759/m6898;v00723/m6497;v02348/m6907 v03326/m6849;v02348/m6902 v0\
      3412/m6844;v05930/m6942 v08982/m6884 v08956/m6949 v10780/m6898;v02378/m6901 v03428/m6915\
      \x3bv05934/m6942 v09008/m6884 v08963/m6949 v10787/m6898;v00707/m6502;v02295/m6907 v03289\
      /m6849;v02411/m6814 v03449/m6915"

/-- The block column at an offset from column 000 in row 043. -/
noncomputable def Row043From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 043 from column 000. -/
def Row043From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 43) (Row043From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row043From000Witnesses[j.val]?.getD []) (Row043From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 043 from column 000. -/
abbrev Row043From000Claim (j : Fin 69) : Prop := Row043From000Test j = true

theorem Row043From000Tail : ∀ j : Fin 26, Row043From000Claim (indexAfter (n := 69) 43 j) := by
  exact RowCheck000325.sound (fun j : Fin 26 => Row043From000Test (indexAfter (n := 69) 43 j))
    (by checked_rfl)

theorem Row043From000Check : ∀ j : Fin 69, 43 ≤ j.val + 0 → Row043From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 43) Row043From000Tail j hupper


theorem Row043From000OK (j : Fin 69) (hupper : 43 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 43).val] = some F ∧
      decodeFlag root block.flags[(Row043From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row043From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row043From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block028.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows040From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 044 starting at column 000. -/
noncomputable def Row044From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718 v03767;v00719;v02356 v03416;v04664 v06889 v\
    06889 v08180;v00700;v02339 v03403;v04658 v06882 v06882 v08175;v02383 v03432;v04678 v06922 v069\
    47 v08184;v00695;v02415 v03453;v04689 v06986 v06986 v08191;v00721;v02352 v03412;v02352 v03412;\
    v05901 v08956 v08956 v10806;v00698;v02407 v03446;v02327 v03396;v05941 v08988 v09062 v10811;v02\
    375 v03425;v05958 v09014 v09068 v10818;v00698;v02327 v03396;v02407 v03446"

/-- The serialization and relabeling witnesses for row 044 from column 000. -/
noncomputable def Row044From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03718/m6910 v03767/m6932;v00719/m6505;v02356/m681\
    4 v03416/m6916;v04664/m6876 v06889/m6882 v06889/m6887 v08180/m6895;v00700/m6501;v02339/m6902 v\
    03403/m6916;v04658/m6939 v06882/m6943 v06882/m6948 v08175/m6950;v02383/m6903 v03432/m6916;v046\
    78/m6940 v06922/m6943 v06947/m6948 v08184/m6952;v00695/m6503;v02415/m6815 v03453/m6916;v04689/\
    m6937 v06986/m6943 v06986/m6948 v08191/m6952;v00721/m6501;v02352/m6818 v03412/m6918;v02352/m68\
    14 v03412/m6916;v05901/m6879 v08956/m6884 v08956/m6890 v10806/m6898;v00698/m6501;v02407/m6906 \
    v03446/m6918;v02327/m6902 v03396/m6844;v05941/m6878 v08988/m6944 v09062/m6890 v10811/m6897;v02\
    375/m6903 v03425/m6916;v05958/m6878 v09014/m6944 v09068/m6949 v10818/m6897;v00698/m6575;v02327\
    /m6906 v03396/m6849;v02407/m6902 v03446/m6916"

/-- The block column at an offset from column 000 in row 044. -/
noncomputable def Row044From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 044 from column 000. -/
def Row044From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 44) (Row044From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row044From000Witnesses[j.val]?.getD []) (Row044From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 044 from column 000. -/
abbrev Row044From000Claim (j : Fin 69) : Prop := Row044From000Test j = true

theorem Row044From000Tail : ∀ j : Fin 25, Row044From000Claim (indexAfter (n := 69) 44 j) := by
  exact RowCheck000325.sound (fun j : Fin 25 => Row044From000Test (indexAfter (n := 69) 44 j))
    (by checked_rfl)

theorem Row044From000Check : ∀ j : Fin 69, 44 ≤ j.val + 0 → Row044From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 44) Row044From000Tail j hupper


theorem Row044From000OK (j : Fin 69) (hupper : 44 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 44).val] = some F ∧
      decodeFlag root block.flags[(Row044From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row044From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row044From000Check j hupper)



/-- The pattern keys and flag relabelings for row 045 starting at column 000. -/
noncomputable def Row045From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00083;v00303;v00891;v00112;v00327;v00903;v00362;\
    v00924;v00095;v00397;v00940;v00089;v00288;v00302;v01118;v00111;v00382;v00326;v01140;v00361;v01\
    161;v00103;v00313;v00396"

/-- The serialization and relabeling witnesses for row 045 from column 000. -/
noncomputable def Row045From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00083/m6467;v00303/m6471;v00891/m6506;v00112/m64\
    65;v00327/m6471;v00903/m6506;v00362/m6471;v00924/m6506;v00095/m6469;v00397/m6471;v00940/m6506;\
    v00089/m6467;v00288/m6473;v00302/m6471;v01118/m6511;v00111/m6466;v00382/m6473;v00326/m6472;v01\
    140/m6510;v00361/m6471;v01161/m6510;v00103/m6469;v00313/m6474;v00396/m6471"

/-- The block column at an offset from column 000 in row 045. -/
noncomputable def Row045From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 045 from column 000. -/
def Row045From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 45) (Row045From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row045From000Witnesses[j.val]?.getD []) (Row045From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 045 from column 000. -/
abbrev Row045From000Claim (j : Fin 69) : Prop := Row045From000Test j = true

theorem Row045From000Tail : ∀ j : Fin 24, Row045From000Claim (indexAfter (n := 69) 45 j) := by
  exact RowCheck000325.sound (fun j : Fin 24 => Row045From000Test (indexAfter (n := 69) 45 j))
    (by checked_rfl)

theorem Row045From000Check : ∀ j : Fin 69, 45 ≤ j.val + 0 → Row045From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 45) Row045From000Tail j hupper


theorem Row045From000OK (j : Fin 69) (hupper : 45 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 45).val] = some F ∧
      decodeFlag root block.flags[(Row045From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row045From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row045From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block028.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows040From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 046 starting at column 000. -/
noncomputable def Row046From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00891 v02435;v03838 v04857 v04857 v07330;v\
      00327;v00903 v02460;v03842 v04867 v04867 v07335;v00924 v02448;v03848 v04862 v04873 v0734\
      2;v00397;v00940 v02476;v03853 v04879 v04879 v07355;v00302;v01118 v02563;v00890 v02434;v0\
      3972 v05496 v06073 v09618;v00326;v01140 v02606;v00902 v02458;v03978 v05510 v06098 v09637\
      \x3bv00923 v02447;v03985 v05517 v06092 v09630;v00396;v01134 v02600;v00939 v02475"

/-- The serialization and relabeling witnesses for row 046 from column 000. -/
noncomputable def Row046From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00891/m6506 v02435/m6528;v03838/m6551 v04857/m6\
    557 v04857/m6564 v07330/m6570;v00327/m6471;v00903/m6506 v02460/m6528;v03842/m6551 v04867/m655\
    7 v04867/m6564 v07335/m6570;v00924/m6507 v02448/m6529;v03848/m6552 v04862/m6558 v04873/m6564 v\
    07342/m6570;v00397/m6471;v00940/m6506 v02476/m6528;v03853/m6551 v04879/m6557 v04879/m6564 v073\
    55/m6570;v00302/m6471;v01118/m6513 v02563/m6536;v00890/m6506 v02434/m6528;v03972/m6555 v05496/\
    m6563 v06073/m6568 v09618/m6572;v00326/m6472;v01140/m6512 v02606/m6535;v00902/m6508 v02458/m65\
    33;v03978/m6555 v05510/m6563 v06098/m6568 v09637/m6572;v00923/m6507 v02447/m6531;v03985/m6556 \
    v05517/m6563 v06092/m6569 v09630/m6572;v00396/m6471;v01134/m6513 v02600/m6536;v00939/m6506 v02\
    475/m6528"

/-- The block column at an offset from column 000 in row 046. -/
noncomputable def Row046From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 046 from column 000. -/
def Row046From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 46) (Row046From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row046From000Witnesses[j.val]?.getD []) (Row046From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 046 from column 000. -/
abbrev Row046From000Claim (j : Fin 69) : Prop := Row046From000Test j = true

theorem Row046From000Tail : ∀ j : Fin 23, Row046From000Claim (indexAfter (n := 69) 46 j) := by
  exact RowCheck000325.sound (fun j : Fin 23 => Row046From000Test (indexAfter (n := 69) 46 j))
    (by checked_rfl)

theorem Row046From000Check : ∀ j : Fin 69, 46 ≤ j.val + 0 → Row046From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 46) Row046From000Tail j hupper


theorem Row046From000OK (j : Fin 69) (hupper : 46 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 46).val] = some F ∧
      decodeFlag root block.flags[(Row046From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row046From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row046From000Check j hupper)



/-- The pattern keys and flag relabelings for row 047 starting at column 000. -/
noncomputable def Row047From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15948 v16203 v16203 v16840 v16203 v16840 v2445\
    5 v24608 v16203 v24455 v16840 v24608 v16840 v24608 v24608 v34707;v00903;v03842 v04867 v04867 v\
    07335;v15949 v16205 v16205 v16841 v16205 v16841 v24457 v24609 v16205 v24457 v16841 v24609 v168\
    41 v24609 v24609 v34708;v03848 v04862 v04862 v07307;v15950 v16204 v16206 v16842 v16204 v16835 \
    v24456 v24601 v16206 v24456 v16843 v24610 v16842 v24601 v24610 v34702;v00940;v03853 v04879 v04\
    879 v07355;v15951 v16207 v16207 v16845 v16207 v16845 v24458 v24613 v16207 v24458 v16845 v2461\
    3 v16845 v24613 v24613 v34710;v00890;v03972 v05496 v05496 v07716;v03837 v04856 v04856 v07328;v\
    15975 v16347 v16744 v18252 v16347 v17166 v24562 v24986 v16744 v24562 v19404 v27555 v18252 v249\
    86 v27555 v35053;v00902;v03978 v05510 v05510 v07722;v03841 v04865 v04865 v07333;v15976 v16349 \
    v16746 v18255 v16349 v17167 v24565 v24989 v16746 v24565 v19409 v27559 v18255 v24989 v27559 v35\
    054;v03847 v04861 v04861 v07305;v15977 v16350 v16745 v18254 v16350 v17169 v24563 v24988 v1674\
    5 v24563 v19407 v27556 v18254 v24988 v27556 v35046;v00939;v03991 v05531 v05531 v07748;v03852 v\
    04878 v04878 v07353"

/-- The serialization and relabeling witnesses for row 047 from column 000. -/
noncomputable def Row047From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15948/m6961 v16203/m6965 v16203/m6969 v16840/m\
    6973 v16203/m6975 v16840/m6979 v24455/m6981 v24608/m6985 v16203/m6987 v24455/m6991 v16840/m699\
    5 v24608/m6997 v16840/m7000 v24608/m7002 v24608/m7004 v34707/m7007;v00903/m6506;v03842/m6551 v\
    04867/m6564 v04867/m6953 v07335/m6958;v15949/m6961 v16205/m6965 v16205/m6969 v16841/m6973 v162\
    05/m6975 v16841/m6979 v24457/m6981 v24609/m6985 v16205/m6987 v24457/m6991 v16841/m6995 v24609/\
    m6997 v16841/m7000 v24609/m7002 v24609/m7004 v34708/m7007;v03848/m6934 v04862/m6945 v04862/m69\
    54 v07307/m6958;v15950/m6962 v16204/m6966 v16206/m6970 v16842/m6973 v16204/m6976 v16835/m6979 \
    v24456/m6982 v24601/m6985 v16206/m6988 v24456/m6992 v16843/m6995 v24610/m6998 v16842/m7000 v24\
    601/m7002 v24610/m7005 v34702/m7008;v00940/m6506;v03853/m6551 v04879/m6564 v04879/m6953 v07355\
    /m6958;v15951/m6961 v16207/m6965 v16207/m6969 v16845/m6973 v16207/m6975 v16845/m6979 v24458/m6\
    981 v24613/m6985 v16207/m6987 v24458/m6991 v16845/m6995 v24613/m6997 v16845/m7000 v24613/m700\
    2 v24613/m7004 v34710/m7007;v00890/m6506;v03972/m6935 v05496/m6947 v05496/m6957 v07716/m6960;v\
    03837/m6551 v04856/m6564 v04856/m6953 v07328/m6958;v15975/m6963 v16347/m6967 v16744/m6971 v182\
    52/m6974 v16347/m6977 v17166/m6980 v24562/m6983 v24986/m6986 v16744/m6989 v24562/m6993 v19404/\
    m6996 v27555/m6999 v18252/m7001 v24986/m7003 v27555/m7006 v35053/m7009;v00902/m6508;v03978/m69\
    35 v05510/m6947 v05510/m6957 v07722/m6960;v03841/m6553 v04865/m6567 v04865/m6956 v07333/m6959;\
    v15976/m6963 v16349/m6967 v16746/m6971 v18255/m6974 v16349/m6977 v17167/m6980 v24565/m6983 v24\
    989/m6986 v16746/m6989 v24565/m6993 v19409/m6996 v27559/m6999 v18255/m7001 v24989/m7003 v27559\
    /m7006 v35054/m7009;v03847/m6934 v04861/m6946 v04861/m6955 v07305/m6958;v15977/m6964 v16350/m6\
    968 v16745/m6972 v18254/m6974 v16350/m6978 v17169/m6980 v24563/m6984 v24988/m6986 v16745/m699\
    0 v24563/m6994 v19407/m6996 v27556/m6999 v18254/m7001 v24988/m7003 v27556/m7006 v35046/m7009;v\
    00939/m6506;v03991/m6935 v05531/m6947 v05531/m6957 v07748/m6960;v03852/m6551 v04878/m6564 v048\
    78/m6953 v07353/m6958"

/-- The block column at an offset from column 000 in row 047. -/
noncomputable def Row047From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 047 from column 000. -/
def Row047From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 47) (Row047From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row047From000Witnesses[j.val]?.getD []) (Row047From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 047 from column 000. -/
abbrev Row047From000Claim (j : Fin 69) : Prop := Row047From000Test j = true

theorem Row047From000Tail : ∀ j : Fin 22, Row047From000Claim (indexAfter (n := 69) 47 j) := by
  exact RowCheck000325.sound (fun j : Fin 22 => Row047From000Test (indexAfter (n := 69) 47 j))
    (by checked_rfl)

theorem Row047From000Check : ∀ j : Fin 69, 47 ≤ j.val + 0 → Row047From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 47) Row047From000Tail j hupper


theorem Row047From000OK (j : Fin 69) (hupper : 47 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 47).val] = some F ∧
      decodeFlag root block.flags[(Row047From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row047From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row047From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block028.Rows040From000
end
end
end

/- ENReplay.Batches.GluingBlock028.B0004 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows048From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 048 starting at column 000. -/
noncomputable def Row048From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00083;v00303;v00891;v00362;v00924;v00095;v003\
    97;v00940;v00111;v00382;v00326;v01140;v00082;v00455;v00301;v01182;v00360;v01203;v00098;v00372;\
    v00395"

/-- The serialization and relabeling witnesses for row 048 from column 000. -/
noncomputable def Row048From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00083/m6468;v00303/m6472;v00891/m6508;v00362/\
    m6472;v00924/m6508;v00095/m6470;v00397/m6472;v00940/m6508;v00111/m6466;v00382/m6473;v00326/m64\
    72;v01140/m6510;v00082/m6468;v00455/m6474;v00301/m6472;v01182/m6510;v00360/m6472;v01203/m6510;\
    v00098/m6470;v00372/m6474;v00395/m6472"

/-- The block column at an offset from column 000 in row 048. -/
noncomputable def Row048From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 048 from column 000. -/
def Row048From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 48) (Row048From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row048From000Witnesses[j.val]?.getD []) (Row048From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 048 from column 000. -/
abbrev Row048From000Claim (j : Fin 69) : Prop := Row048From000Test j = true

theorem Row048From000Tail : ∀ j : Fin 21, Row048From000Claim (indexAfter (n := 69) 48 j) := by
  exact RowCheck000325.sound (fun j : Fin 21 => Row048From000Test (indexAfter (n := 69) 48 j))
    (by checked_rfl)

theorem Row048From000Check : ∀ j : Fin 69, 48 ≤ j.val + 0 → Row048From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 48) Row048From000Tail j hupper


theorem Row048From000OK (j : Fin 69) (hupper : 48 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 48).val] = some F ∧
      decodeFlag root block.flags[(Row048From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row048From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row048From000Check j hupper)



/-- The pattern keys and flag relabelings for row 049 starting at column 000. -/
noncomputable def Row049From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00891 v02435;v03838 v04857 v04857 v0733\
      0;v00924 v02448;v03848 v04862 v04873 v07342;v00397;v00940 v02476;v03853 v04879 v04879 v0\
      7355;v00326;v01140 v02606;v00902 v02458;v03978 v05510 v06098 v09637;v00301;v01182 v02737\
      \x3bv00889 v02432;v04003 v05587 v06193 v09672;v00922 v02446;v04010 v05594 v06180 v09677;\
      v00395;v01215 v02749;v00938 v02473"

/-- The serialization and relabeling witnesses for row 049 from column 000. -/
noncomputable def Row049From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00891/m6508 v02435/m6533;v03838/m6553 v04857\
    /m6561 v04857/m6567 v07330/m6571;v00924/m6509 v02448/m6534;v03848/m6554 v04862/m6562 v04873/m6\
    567 v07342/m6571;v00397/m6472;v00940/m6508 v02476/m6533;v03853/m6553 v04879/m6561 v04879/m656\
    7 v07355/m6571;v00326/m6472;v01140/m6512 v02606/m6535;v00902/m6508 v02458/m6533;v03978/m6555 v\
    05510/m6563 v06098/m6568 v09637/m6572;v00301/m6472;v01182/m6512 v02737/m6535;v00889/m6508 v024\
    32/m6533;v04003/m6555 v05587/m6563 v06193/m6568 v09672/m6573;v00922/m6509 v02446/m6534;v04010/\
    m6556 v05594/m6563 v06180/m6569 v09677/m6572;v00395/m6472;v01215/m6513 v02749/m6536;v00938/m65\
    08 v02473/m6533"

/-- The block column at an offset from column 000 in row 049. -/
noncomputable def Row049From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 049 from column 000. -/
def Row049From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 49) (Row049From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row049From000Witnesses[j.val]?.getD []) (Row049From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 049 from column 000. -/
abbrev Row049From000Claim (j : Fin 69) : Prop := Row049From000Test j = true

theorem Row049From000Tail : ∀ j : Fin 20, Row049From000Claim (indexAfter (n := 69) 49 j) := by
  exact RowCheck000325.sound (fun j : Fin 20 => Row049From000Test (indexAfter (n := 69) 49 j))
    (by checked_rfl)

theorem Row049From000Check : ∀ j : Fin 69, 49 ≤ j.val + 0 → Row049From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 49) Row049From000Tail j hupper


theorem Row049From000OK (j : Fin 69) (hupper : 49 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 49).val] = some F ∧
      decodeFlag root block.flags[(Row049From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row049From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row049From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block028.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows048From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 050 starting at column 000. -/
noncomputable def Row050From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15948 v16203 v16203 v16840 v16203 v168\
      40 v24455 v24608 v16203 v24455 v16840 v24608 v16840 v24608 v24608 v34707;v03848 v04862 v\
      04862 v07307;v15950 v16204 v16206 v16842 v16204 v16835 v24456 v24601 v16206 v24456 v1684\
      3 v24610 v16842 v24601 v24610 v34702;v00940;v03853 v04879 v04879 v07355;v15951 v16207 v1\
      6207 v16845 v16207 v16845 v24458 v24613 v16207 v24458 v16845 v24613 v16845 v24613 v2461\
      3 v34710;v00902;v03978 v05510 v05510 v07722;v03841 v04865 v04865 v07333;v15976 v16349 v1\
      6746 v18255 v16349 v17167 v24565 v24989 v16746 v24565 v19409 v27559 v18255 v24989 v2755\
      9 v35054;v00889;v04003 v05587 v05587 v07754;v03836 v04854 v04854 v07327;v15980 v16360 v1\
      6758 v18261 v16360 v17173 v24584 v24996 v16758 v24584 v19431 v27589 v18261 v24996 v2758\
      9 v35060;v03846 v04860 v04860 v07304;v15981 v16361 v16753 v18262 v16361 v17175 v24573 v2\
      4997 v16753 v24573 v19424 v27568 v18262 v24997 v27568 v35047;v00938;v04016 v05608 v0560\
      8 v07780;v03851 v04876 v04876 v07352"

/-- The serialization and relabeling witnesses for row 050 from column 000. -/
noncomputable def Row050From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15948/m7017 v16203/m7021 v16203/m7025 \
      v16840/m7027 v16203/m7030 v16840/m7032 v24455/m7035 v24608/m7038 v16203/m7041 v24455/m70\
      45 v16840/m7047 v24608/m7048 v16840/m7050 v24608/m7053 v24608/m7055 v34707/m7057;v03848/\
      m7011 v04862/m7013 v04862/m7015 v07307/m6959;v15950/m7018 v16204/m7022 v16206/m7026 v168\
      42/m7027 v16204/m7031 v16835/m7032 v24456/m7036 v24601/m7038 v16206/m7042 v24456/m7046 v\
      16843/m7047 v24610/m7049 v16842/m7050 v24601/m7053 v24610/m7056 v34702/m7058;v00940/m650\
      8;v03853/m6553 v04879/m6567 v04879/m6956 v07355/m6959;v15951/m7017 v16207/m7021 v16207/m\
      7025 v16845/m7027 v16207/m7030 v16845/m7032 v24458/m7035 v24613/m7038 v16207/m7041 v2445\
      8/m7045 v16845/m7047 v24613/m7048 v16845/m7050 v24613/m7053 v24613/m7055 v34710/m7057;v0\
      0902/m6508;v03978/m6935 v05510/m6947 v05510/m6957 v07722/m6960;v03841/m6553 v04865/m656\
      7 v04865/m6956 v07333/m6959;v15976/m6963 v16349/m6967 v16746/m6971 v18255/m6974 v16349/m\
      6977 v17167/m6980 v24565/m6983 v24989/m6986 v16746/m6989 v24565/m6993 v19409/m6996 v2755\
      9/m6999 v18255/m7001 v24989/m7003 v27559/m7006 v35054/m7009;v00889/m6508;v04003/m6935 v0\
      5587/m6947 v05587/m6957 v07754/m6960;v03836/m6553 v04854/m6567 v04854/m6956 v07327/m6959\
      \x3bv15980/m6963 v16360/m6967 v16758/m6971 v18261/m7028 v16360/m6977 v17173/m6980 v24584\
      /m6983 v24996/m7039 v16758/m6989 v24584/m6993 v19431/m6996 v27589/m6999 v18261/m7051 v24\
      996/m7054 v27589/m7006 v35060/m7009;v03846/m7011 v04860/m7013 v04860/m7015 v07304/m6959;\
      v15981/m6964 v16361/m6968 v16753/m6972 v18262/m6974 v16361/m6978 v17175/m6980 v24573/m69\
      84 v24997/m6986 v16753/m6990 v24573/m6994 v19424/m6996 v27568/m6999 v18262/m7001 v24997/\
      m7003 v27568/m7006 v35047/m7009;v00938/m6508;v04016/m6935 v05608/m6947 v05608/m6957 v077\
      80/m6960;v03851/m6553 v04876/m6567 v04876/m6956 v07352/m6959"

/-- The block column at an offset from column 000 in row 050. -/
noncomputable def Row050From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 050 from column 000. -/
def Row050From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 50) (Row050From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row050From000Witnesses[j.val]?.getD []) (Row050From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 050 from column 000. -/
abbrev Row050From000Claim (j : Fin 69) : Prop := Row050From000Test j = true

theorem Row050From000Tail : ∀ j : Fin 19, Row050From000Claim (indexAfter (n := 69) 50 j) := by
  exact RowCheck000325.sound (fun j : Fin 19 => Row050From000Test (indexAfter (n := 69) 50 j))
    (by checked_rfl)

theorem Row050From000Check : ∀ j : Fin 69, 50 ≤ j.val + 0 → Row050From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 50) Row050From000Tail j hupper


theorem Row050From000OK (j : Fin 69) (hupper : 50 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 50).val] = some F ∧
      decodeFlag root block.flags[(Row050From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row050From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row050From000Check j hupper)



/-- The pattern keys and flag relabelings for row 051 starting at column 000. -/
noncomputable def Row051From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00968 v02460;v03863 v04867 v04873 v07313;v\
    00445;v00984 v02492;v03868 v04885 v04885 v07324;v00361;v01161 v02585;v00923 v02447;v03985 v055\
    03 v06092 v09623;v00360;v01203 v02661;v00922 v02446;v04010 v05552 v06180 v09630;v00967 v02459;\
    v04035 v05559 v06173 v09637;v00444;v01231 v02695;v00983 v02490"

/-- The serialization and relabeling witnesses for row 051 from column 000. -/
noncomputable def Row051From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00968/m6506 v02460/m6530;v03863/m6551 v048\
    67/m6559 v04873/m6565 v07313/m6570;v00445/m6471;v00984/m6506 v02492/m6530;v03868/m6551 v04885/\
    m6559 v04885/m6565 v07324/m6570;v00361/m6471;v01161/m6512 v02585/m6535;v00923/m6506 v02447/m65\
    30;v03985/m6555 v05503/m6563 v06092/m6568 v09623/m6572;v00360/m6472;v01203/m6512 v02661/m6535;\
    v00922/m6508 v02446/m6533;v04010/m6555 v05552/m6563 v06180/m6568 v09630/m6573;v00967/m6508 v02\
    459/m6532;v04035/m6555 v05559/m6563 v06173/m6568 v09637/m6573;v00444/m6472;v01231/m6513 v02695\
    /m6535;v00983/m6508 v02490/m6532"

/-- The block column at an offset from column 000 in row 051. -/
noncomputable def Row051From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 051 from column 000. -/
def Row051From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 51) (Row051From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row051From000Witnesses[j.val]?.getD []) (Row051From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 051 from column 000. -/
abbrev Row051From000Claim (j : Fin 69) : Prop := Row051From000Test j = true

theorem Row051From000Tail : ∀ j : Fin 18, Row051From000Claim (indexAfter (n := 69) 51 j) := by
  exact RowCheck000325.sound (fun j : Fin 18 => Row051From000Test (indexAfter (n := 69) 51 j))
    (by checked_rfl)

theorem Row051From000Check : ∀ j : Fin 69, 51 ≤ j.val + 0 → Row051From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 51) Row051From000Tail j hupper


theorem Row051From000OK (j : Fin 69) (hupper : 51 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 51).val] = some F ∧
      decodeFlag root block.flags[(Row051From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row051From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row051From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block028.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows048From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 052 starting at column 000. -/
noncomputable def Row052From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15953 v16205 v16206 v16836 v16206 v16836 \
    v24456 v24600 v16210 v24457 v16848 v24603 v16848 v24603 v24615 v34703;v00984;v03868 v04885 v04\
    894 v07384;v15954 v16208 v16208 v16839 v16211 v16851 v24459 v24607 v16211 v24459 v16851 v2460\
    7 v16854 v24619 v24619 v34706;v00923;v03985 v05503 v05517 v07729;v03847 v04861 v04872 v07340;v\
    15977 v16348 v16745 v18253 v16350 v17168 v24563 v24987 v16747 v24564 v19408 v27557 v18256 v249\
    90 v27558 v35055;v00922;v04010 v05552 v05594 v07761;v03846 v04860 v04870 v07339;v15981 v16355 \
    v16753 v18254 v16361 v17174 v24573 v24988 v16759 v24579 v19428 v27576 v18263 v24998 v27583 v35\
    061;v03862 v04866 v04871 v07311;v15985 v16356 v16752 v18255 v16366 v17181 v24571 v24989 v1675\
    4 v24572 v19423 v27566 v18263 v24998 v27567 v35048;v00983;v04042 v05573 v05636 v07821;v03867 v\
    04883 v04892 v07382"

/-- The serialization and relabeling witnesses for row 052 from column 000. -/
noncomputable def Row052From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15953/m7016 v16205/m7020 v16206/m7024 v16\
    836/m6973 v16206/m7029 v16836/m6979 v24456/m7034 v24600/m6985 v16210/m7040 v24457/m7044 v16848\
    /m6995 v24603/m6997 v16848/m7000 v24603/m7002 v24615/m7004 v34703/m7007;v00984/m6506;v03868/m6\
    551 v04885/m6565 v04894/m6953 v07384/m6958;v15954/m6961 v16208/m7020 v16208/m7023 v16839/m697\
    3 v16211/m6975 v16851/m6979 v24459/m7033 v24607/m7037 v16211/m6987 v24459/m7043 v16851/m6995 v\
    24607/m6997 v16854/m7000 v24619/m7052 v24619/m7004 v34706/m7007;v00923/m6506;v03985/m6935 v055\
    03/m6947 v05517/m6957 v07729/m6960;v03847/m6551 v04861/m6565 v04872/m6953 v07340/m6958;v15977/\
    m6963 v16348/m6967 v16745/m6971 v18253/m6974 v16350/m6977 v17168/m6980 v24563/m6983 v24987/m69\
    86 v16747/m6989 v24564/m6993 v19408/m6996 v27557/m6999 v18256/m7001 v24990/m7003 v27558/m7006 \
    v35055/m7009;v00922/m6508;v04010/m6935 v05552/m6947 v05594/m6957 v07761/m6960;v03846/m6553 v04\
    860/m6567 v04870/m6956 v07339/m6959;v15981/m6963 v16355/m6967 v16753/m6971 v18254/m7028 v16361\
    /m6977 v17174/m6980 v24573/m6983 v24988/m7039 v16759/m6989 v24579/m6993 v19428/m6996 v27576/m6\
    999 v18263/m7051 v24998/m7054 v27583/m7006 v35061/m7009;v03862/m7010 v04866/m6566 v04871/m701\
    4 v07311/m6959;v15985/m7019 v16356/m6968 v16752/m6971 v18255/m7028 v16366/m6977 v17181/m6980 v\
    24571/m6983 v24989/m7039 v16754/m6990 v24572/m6994 v19423/m6996 v27566/m6999 v18263/m7001 v249\
    98/m7003 v27567/m7006 v35048/m7009;v00983/m6508;v04042/m6935 v05573/m6947 v05636/m6957 v07821/\
    m6960;v03867/m6553 v04883/m6566 v04892/m6956 v07382/m6959"

/-- The block column at an offset from column 000 in row 052. -/
noncomputable def Row052From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 052 from column 000. -/
def Row052From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 52) (Row052From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row052From000Witnesses[j.val]?.getD []) (Row052From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 052 from column 000. -/
abbrev Row052From000Claim (j : Fin 69) : Prop := Row052From000Test j = true

theorem Row052From000Tail : ∀ j : Fin 17, Row052From000Claim (indexAfter (n := 69) 52 j) := by
  exact RowCheck000325.sound (fun j : Fin 17 => Row052From000Test (indexAfter (n := 69) 52 j))
    (by checked_rfl)

theorem Row052From000Check : ∀ j : Fin 69, 52 ≤ j.val + 0 → Row052From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 52) Row052From000Tail j hupper


theorem Row052From000OK (j : Fin 69) (hupper : 52 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 52).val] = some F ∧
      decodeFlag root block.flags[(Row052From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row052From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row052From000Check j hupper)



/-- The pattern keys and flag relabelings for row 053 starting at column 000. -/
noncomputable def Row053From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00073;v00469;v00996;v00103;v00313;v\
      00396;v01134;v00098;v00372;v00395;v01215;v00444;v01231;v00077;v00278;v00468"

/-- The serialization and relabeling witnesses for row 053 from column 000. -/
noncomputable def Row053From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00073/m6470;v00469/m6471;v00996/m6506;v0\
    0103/m6469;v00313/m6474;v00396/m6471;v01134/m6511;v00098/m6470;v00372/m6474;v00395/m6472;v0121\
    5/m6511;v00444/m6472;v01231/m6511;v00077/m6470;v00278/m6474;v00468/m6472"

/-- The block column at an offset from column 000 in row 053. -/
noncomputable def Row053From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 053 from column 000. -/
def Row053From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 53) (Row053From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row053From000Witnesses[j.val]?.getD []) (Row053From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 053 from column 000. -/
abbrev Row053From000Claim (j : Fin 69) : Prop := Row053From000Test j = true

theorem Row053From000Tail : ∀ j : Fin 16, Row053From000Claim (indexAfter (n := 69) 53 j) := by
  exact RowCheck000325.sound (fun j : Fin 16 => Row053From000Test (indexAfter (n := 69) 53 j))
    (by checked_rfl)

theorem Row053From000Check : ∀ j : Fin 69, 53 ≤ j.val + 0 → Row053From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 53) Row053From000Tail j hupper


theorem Row053From000OK (j : Fin 69) (hupper : 53 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 53).val] = some F ∧
      decodeFlag root block.flags[(Row053From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row053From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row053From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block028.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows048From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 054 starting at column 000. -/
noncomputable def Row054From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00996 v02504;v03872 v04899 v04899 v0740\
    6;v00396;v01134 v02600;v00939 v02475;v03991 v05531 v06079 v09651;v00395;v01215 v02749;v00938 v\
    02473;v04016 v05608 v06129 v09705;v00983 v02490;v04042 v05636 v06123 v09691;v00468;v01176 v027\
    31;v00995 v02502"

/-- The serialization and relabeling witnesses for row 054 from column 000. -/
noncomputable def Row054From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00996/m6506 v02504/m6528;v03872/m6551 v\
    04899/m6557 v04899/m6564 v07406/m6570;v00396/m6471;v01134/m6513 v02600/m6536;v00939/m6506 v024\
    75/m6528;v03991/m6555 v05531/m6563 v06079/m6568 v09651/m6572;v00395/m6472;v01215/m6513 v02749/\
    m6536;v00938/m6508 v02473/m6533;v04016/m6555 v05608/m6563 v06129/m6568 v09705/m6573;v00983/m65\
    09 v02490/m6594;v04042/m6556 v05636/m6563 v06123/m6569 v09691/m6572;v00468/m6472;v01176/m6513 \
    v02731/m6536;v00995/m6508 v02502/m6533"

/-- The block column at an offset from column 000 in row 054. -/
noncomputable def Row054From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 054 from column 000. -/
def Row054From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 54) (Row054From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row054From000Witnesses[j.val]?.getD []) (Row054From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 054 from column 000. -/
abbrev Row054From000Claim (j : Fin 69) : Prop := Row054From000Test j = true

theorem Row054From000Tail : ∀ j : Fin 15, Row054From000Claim (indexAfter (n := 69) 54 j) := by
  exact RowCheck000325.sound (fun j : Fin 15 => Row054From000Test (indexAfter (n := 69) 54 j))
    (by checked_rfl)

theorem Row054From000Check : ∀ j : Fin 69, 54 ≤ j.val + 0 → Row054From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 54) Row054From000Tail j hupper


theorem Row054From000OK (j : Fin 69) (hupper : 54 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 54).val] = some F ∧
      decodeFlag root block.flags[(Row054From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row054From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row054From000Check j hupper)



/-- The pattern keys and flag relabelings for row 055 starting at column 000. -/
noncomputable def Row055From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15955 v16212 v16212 v16858 v1621\
      2 v16858 v24460 v24626 v16212 v24460 v16858 v24626 v16858 v24626 v24626 v34715;v00939;v0\
      3991 v05531 v05531 v07748;v03852 v04878 v04878 v07353;v15978 v16352 v16748 v18258 v1635\
      2 v17172 v24567 v24994 v16748 v24567 v19405 v27561 v18258 v24994 v27561 v35059;v00938;v0\
      4016 v05608 v05608 v07780;v03851 v04876 v04876 v07352;v15982 v16363 v16760 v18267 v1636\
      3 v17178 v24586 v25003 v16760 v24586 v19415 v27591 v18267 v25003 v27591 v35065;v03867 v0\
      4883 v04883 v07322;v15986 v16368 v16755 v18265 v16368 v17189 v24575 v25002 v16755 v2457\
      5 v19413 v27570 v18265 v25002 v27570 v35052;v00995;v04055 v05671 v05671 v07866;v03871 v0\
      4897 v04897 v07404"

/-- The serialization and relabeling witnesses for row 055 from column 000. -/
noncomputable def Row055From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v15955/m6961 v16212/m6965 v16212/m6969 \
    v16858/m6973 v16212/m6975 v16858/m6979 v24460/m6981 v24626/m6985 v16212/m6987 v24460/m6991 v16\
    858/m6995 v24626/m6997 v16858/m7000 v24626/m7002 v24626/m7004 v34715/m7007;v00939/m6506;v03991\
    /m6935 v05531/m6947 v05531/m6957 v07748/m6960;v03852/m6551 v04878/m6564 v04878/m6953 v07353/m6\
    958;v15978/m6963 v16352/m6967 v16748/m6971 v18258/m6974 v16352/m6977 v17172/m6980 v24567/m698\
    3 v24994/m6986 v16748/m6989 v24567/m6993 v19405/m6996 v27561/m6999 v18258/m7001 v24994/m7003 v\
    27561/m7006 v35059/m7009;v00938/m6508;v04016/m6935 v05608/m6947 v05608/m6957 v07780/m6960;v038\
    51/m6553 v04876/m6567 v04876/m6956 v07352/m6959;v15982/m6963 v16363/m6967 v16760/m6971 v18267/\
    m7028 v16363/m6977 v17178/m6980 v24586/m6983 v25003/m7039 v16760/m6989 v24586/m6993 v19415/m69\
    96 v27591/m6999 v18267/m7051 v25003/m7054 v27591/m7006 v35065/m7009;v03867/m7011 v04883/m7012 \
    v04883/m7014 v07322/m6959;v15986/m6964 v16368/m6968 v16755/m6972 v18265/m6974 v16368/m6978 v17\
    189/m6980 v24575/m6984 v25002/m6986 v16755/m6990 v24575/m6994 v19413/m6996 v27570/m6999 v18265\
    /m7001 v25002/m7003 v27570/m7006 v35052/m7009;v00995/m6508;v04055/m6935 v05671/m6947 v05671/m6\
    957 v07866/m6960;v03871/m6553 v04897/m6567 v04897/m6956 v07404/m6959"

/-- The block column at an offset from column 000 in row 055. -/
noncomputable def Row055From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 055 from column 000. -/
def Row055From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 55) (Row055From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row055From000Witnesses[j.val]?.getD []) (Row055From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 055 from column 000. -/
abbrev Row055From000Claim (j : Fin 69) : Prop := Row055From000Test j = true

theorem Row055From000Tail : ∀ j : Fin 14, Row055From000Claim (indexAfter (n := 69) 55 j) := by
  exact RowCheck000325.sound (fun j : Fin 14 => Row055From000Test (indexAfter (n := 69) 55 j))
    (by checked_rfl)

theorem Row055From000Check : ∀ j : Fin 69, 55 ≤ j.val + 0 → Row055From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 55) Row055From000Tail j hupper


theorem Row055From000OK (j : Fin 69) (hupper : 55 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 55).val] = some F ∧
      decodeFlag root block.flags[(Row055From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row055From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row055From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block028.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows056From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 056 starting at column 000. -/
noncomputable def Row056From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00090;v00298;v00298;v01119;v00108;v00\
    392;v00322;v01139;v00357;v01160;v00108;v00322;v00392"

/-- The serialization and relabeling witnesses for row 056 from column 000. -/
noncomputable def Row056From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00090/m6465;v00298/m6473;v00298/\
      m6471;v01119/m6511;v00108/m6466;v00392/m6473;v00322/m6472;v01139/m6510;v00357/m6471;v011\
      60/m6510;v00108/m6469;v00322/m6474;v00392/m6471"

/-- The block column at an offset from column 000 in row 056. -/
noncomputable def Row056From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 056 from column 000. -/
def Row056From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 56) (Row056From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row056From000Witnesses[j.val]?.getD []) (Row056From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 056 from column 000. -/
abbrev Row056From000Claim (j : Fin 69) : Prop := Row056From000Test j = true

theorem Row056From000Tail : ∀ j : Fin 13, Row056From000Claim (indexAfter (n := 69) 56 j) := by
  exact RowCheck000325.sound (fun j : Fin 13 => Row056From000Test (indexAfter (n := 69) 56 j))
    (by checked_rfl)

theorem Row056From000Check : ∀ j : Fin 69, 56 ≤ j.val + 0 → Row056From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 56) Row056From000Tail j hupper


theorem Row056From000OK (j : Fin 69) (hupper : 56 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 56).val] = some F ∧
      decodeFlag root block.flags[(Row056From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row056From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row056From000Check j hupper)



/-- The pattern keys and flag relabelings for row 057 starting at column 000. -/
noncomputable def Row057From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00886 v02430;v01119 v02564;v03971 v0\
    6074 v05495 v09617;v00392;v00935 v02471;v01139 v02605;v03990 v06080 v05530 v09650;v01160 v0258\
    4;v03996 v06086 v05523 v09643;v00322;v00898 v02451;v01139 v02605"

/-- The serialization and relabeling witnesses for row 057 from column 000. -/
noncomputable def Row057From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00886/m6576 v02430/m6597;v01119/m651\
    1 v02564/m6596;v03971/m6617 v06074/m6620 v05495/m6622 v09617/m6624;v00392/m6473;v00935/m6576 v\
    02471/m6597;v01139/m6510 v02605/m6595;v03990/m6617 v06080/m6620 v05530/m6622 v09650/m6624;v011\
    60/m6510 v02584/m6595;v03996/m6617 v06086/m6620 v05523/m6622 v09643/m6624;v00322/m6474;v00898/\
    m6578 v02451/m6600;v01139/m6511 v02605/m6596"

/-- The block column at an offset from column 000 in row 057. -/
noncomputable def Row057From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 057 from column 000. -/
def Row057From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 57) (Row057From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row057From000Witnesses[j.val]?.getD []) (Row057From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 057 from column 000. -/
abbrev Row057From000Claim (j : Fin 69) : Prop := Row057From000Test j = true

theorem Row057From000Tail : ∀ j : Fin 12, Row057From000Claim (indexAfter (n := 69) 57 j) := by
  exact RowCheck000325.sound (fun j : Fin 12 => Row057From000Test (indexAfter (n := 69) 57 j))
    (by checked_rfl)

theorem Row057From000Check : ∀ j : Fin 69, 57 ≤ j.val + 0 → Row057From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 57) Row057From000Tail j hupper


theorem Row057From000OK (j : Fin 69) (hupper : 57 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 57).val] = some F ∧
      decodeFlag root block.flags[(Row057From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row057From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row057From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block028.Rows056From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows056From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 058 starting at column 000. -/
noncomputable def Row058From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00886 v02430;v03971 v05495 v06074 v\
    09617;v00322;v01139 v02605;v00898 v02451;v03977 v05509 v06099 v09636;v00918 v02443;v03984 v055\
    16 v06093 v09629;v00392;v01139 v02605;v00935 v02471"

/-- The serialization and relabeling witnesses for row 058 from column 000. -/
noncomputable def Row058From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00886/m6506 v02430/m6528;v03971/m65\
    55 v05495/m6563 v06074/m6568 v09617/m6572;v00322/m6472;v01139/m6512 v02605/m6535;v00898/m6508 \
    v02451/m6533;v03977/m6555 v05509/m6563 v06099/m6568 v09636/m6572;v00918/m6507 v02443/m6531;v03\
    984/m6556 v05516/m6563 v06093/m6569 v09629/m6572;v00392/m6471;v01139/m6513 v02605/m6536;v00935\
    /m6506 v02471/m6528"

/-- The block column at an offset from column 000 in row 058. -/
noncomputable def Row058From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 058 from column 000. -/
def Row058From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 58) (Row058From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row058From000Witnesses[j.val]?.getD []) (Row058From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 058 from column 000. -/
abbrev Row058From000Claim (j : Fin 69) : Prop := Row058From000Test j = true

theorem Row058From000Tail : ∀ j : Fin 11, Row058From000Claim (indexAfter (n := 69) 58 j) := by
  exact RowCheck000325.sound (fun j : Fin 11 => Row058From000Test (indexAfter (n := 69) 58 j))
    (by checked_rfl)

theorem Row058From000Check : ∀ j : Fin 69, 58 ≤ j.val + 0 → Row058From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 58) Row058From000Tail j hupper


theorem Row058From000OK (j : Fin 69) (hupper : 58 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 58).val] = some F ∧
      decodeFlag root block.flags[(Row058From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row058From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row058From000Check j hupper)



/-- The pattern keys and flag relabelings for row 059 starting at column 000. -/
noncomputable def Row059From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16022 v16527 v16912 v18633 v16912 \
    v18633 v24869 v27302 v16527 v25138 v18633 v28281 v18633 v28281 v27302 v37225;v01139;v03990 v06\
    080 v05530 v09650;v03977 v05509 v06099 v09636;v16023 v16528 v16914 v18635 v16914 v18635 v2487\
    1 v27304 v16531 v25140 v18639 v28284 v18639 v28284 v27306 v37227;v03984 v05502 v06093 v09622;v\
    16024 v16529 v16913 v18634 v16915 v18636 v24870 v27303 v16530 v25139 v18637 v28282 v18638 v282\
    83 v27305 v37226;v01139;v03977 v06099 v05509 v09636;v03990 v05530 v06080 v09650"

/-- The serialization and relabeling witnesses for row 059 from column 000. -/
noncomputable def Row059From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16022/m7071 v16527/m7072 v16912/m7\
    075 v18633/m7076 v16912/m7078 v18633/m7079 v24869/m7082 v27302/m7083 v16527/m7084 v25138/m708\
    6 v18633/m7088 v28281/m7089 v18633/m7090 v28281/m7092 v27302/m7093 v37225/m7097;v01139/m6510;v\
    03990/m7060 v06080/m7061 v05530/m7064 v09650/m7067;v03977/m6616 v05509/m6621 v06099/m7062 v096\
    36/m7065;v16023/m7069 v16528/m7072 v16914/m7074 v18635/m7076 v16914/m7077 v18635/m7079 v24871/\
    m7080 v27304/m7083 v16531/m7084 v25140/m7086 v18639/m7088 v28284/m7089 v18639/m7090 v28284/m70\
    91 v27306/m7093 v37227/m7095;v03984/m7059 v05502/m6621 v06093/m7063 v09622/m7066;v16024/m7070 \
    v16529/m7073 v16913/m7074 v18634/m7076 v16915/m7077 v18636/m7079 v24870/m7081 v27303/m7083 v16\
    530/m7085 v25139/m7087 v18637/m7088 v28282/m7089 v18638/m7090 v28283/m7091 v27305/m7094 v37226\
    /m7096;v01139/m6511;v03977/m7060 v06099/m7061 v05509/m7064 v09636/m7067;v03990/m6616 v05530/m6\
    621 v06080/m7062 v09650/m7065"

/-- The block column at an offset from column 000 in row 059. -/
noncomputable def Row059From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 059 from column 000. -/
def Row059From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 59) (Row059From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row059From000Witnesses[j.val]?.getD []) (Row059From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 059 from column 000. -/
abbrev Row059From000Claim (j : Fin 69) : Prop := Row059From000Test j = true

theorem Row059From000Tail : ∀ j : Fin 10, Row059From000Claim (indexAfter (n := 69) 59 j) := by
  exact RowCheck000325.sound (fun j : Fin 10 => Row059From000Test (indexAfter (n := 69) 59 j))
    (by checked_rfl)

theorem Row059From000Check : ∀ j : Fin 69, 59 ≤ j.val + 0 → Row059From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 59) Row059From000Tail j hupper


theorem Row059From000OK (j : Fin 69) (hupper : 59 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 59).val] = some F ∧
      decodeFlag root block.flags[(Row059From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row059From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row059From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block028.Rows056From000
end
end
end

/- ENReplay.Batches.GluingBlock028.B0005 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows056From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 060 starting at column 000. -/
noncomputable def Row060From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00080;v00464;v00294;v01181;v\
      00353;v01202;v00099;v00388;v00388"

/-- The serialization and relabeling witnesses for row 060 from column 000. -/
noncomputable def Row060From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00080/m6468;v00464/m6474;v00294/m\
    6472;v01181/m6510;v00353/m6472;v01202/m6510;v00099/m6468;v00388/m6474;v00388/m6472"

/-- The block column at an offset from column 000 in row 060. -/
noncomputable def Row060From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 060 from column 000. -/
def Row060From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 60) (Row060From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row060From000Witnesses[j.val]?.getD []) (Row060From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 060 from column 000. -/
abbrev Row060From000Claim (j : Fin 69) : Prop := Row060From000Test j = true

theorem Row060From000Tail : ∀ j : Fin 9, Row060From000Claim (indexAfter (n := 69) 60 j) := by
  exact RowCheck000325.sound (fun j : Fin 9 => Row060From000Test (indexAfter (n := 69) 60 j))
    (by checked_rfl)

theorem Row060From000Check : ∀ j : Fin 69, 60 ≤ j.val + 0 → Row060From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 60) Row060From000Tail j hupper


theorem Row060From000OK (j : Fin 69) (hupper : 60 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 60).val] = some F ∧
      decodeFlag root block.flags[(Row060From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row060From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row060From000Check j hupper)



/-- The pattern keys and flag relabelings for row 061 starting at column 000. -/
noncomputable def Row061From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00991 v02495;v01181 v02736;v0405\
    4 v06111 v05670 v09737;v01202 v02660;v04060 v06117 v05656 v09718;v00388;v00931 v02463;v01216 v\
    02750"

/-- The serialization and relabeling witnesses for row 061 from column 000. -/
noncomputable def Row061From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00991/m6578 v02495/m6600;v01181/\
    m6510 v02736/m6595;v04054/m6617 v06111/m6620 v05670/m6622 v09737/m6624;v01202/m6510 v02660/m65\
    95;v04060/m6617 v06117/m6620 v05656/m6622 v09718/m6624;v00388/m6474;v00931/m6578 v02463/m6600;\
    v01216/m6511 v02750/m6596"

/-- The block column at an offset from column 000 in row 061. -/
noncomputable def Row061From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 061 from column 000. -/
def Row061From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 61) (Row061From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row061From000Witnesses[j.val]?.getD []) (Row061From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 061 from column 000. -/
abbrev Row061From000Claim (j : Fin 69) : Prop := Row061From000Test j = true

theorem Row061From000Tail : ∀ j : Fin 8, Row061From000Claim (indexAfter (n := 69) 61 j) := by
  exact RowCheck000325.sound (fun j : Fin 8 => Row061From000Test (indexAfter (n := 69) 61 j))
    (by checked_rfl)

theorem Row061From000Check : ∀ j : Fin 69, 61 ≤ j.val + 0 → Row061From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 61) Row061From000Tail j hupper


theorem Row061From000OK (j : Fin 69) (hupper : 61 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 61).val] = some F ∧
      decodeFlag root block.flags[(Row061From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row061From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row061From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block028.Rows056From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows056From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 062 starting at column 000. -/
noncomputable def Row062From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00882 v02422;v04002 v05586 v061\
    94 v09670;v00913 v02438;v04009 v05593 v06181 v09676;v00388;v01216 v02750;v00931 v02463"

/-- The serialization and relabeling witnesses for row 062 from column 000. -/
noncomputable def Row062From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00882/m6508 v02422/m6533;v04002\
    /m6555 v05586/m6563 v06194/m6568 v09670/m6573;v00913/m6509 v02438/m6534;v04009/m6556 v05593/m6\
    563 v06181/m6569 v09676/m6573;v00388/m6472;v01216/m6512 v02750/m6535;v00931/m6508 v02463/m6533"

/-- The block column at an offset from column 000 in row 062. -/
noncomputable def Row062From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 062 from column 000. -/
def Row062From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 62) (Row062From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row062From000Witnesses[j.val]?.getD []) (Row062From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 062 from column 000. -/
abbrev Row062From000Claim (j : Fin 69) : Prop := Row062From000Test j = true

theorem Row062From000Tail : ∀ j : Fin 7, Row062From000Claim (indexAfter (n := 69) 62 j) := by
  exact RowCheck000325.sound (fun j : Fin 7 => Row062From000Test (indexAfter (n := 69) 62 j))
    (by checked_rfl)

theorem Row062From000Check : ∀ j : Fin 69, 62 ≤ j.val + 0 → Row062From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 62) Row062From000Tail j hupper


theorem Row062From000OK (j : Fin 69) (hupper : 62 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 62).val] = some F ∧
      decodeFlag root block.flags[(Row062From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row062From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row062From000Check j hupper)



/-- The pattern keys and flag relabelings for row 063 starting at column 000. -/
noncomputable def Row063From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16025 v16533 v16924 v18650 v16\
    924 v18650 v24881 v27318 v16547 v25149 v18672 v28303 v18672 v28303 v27329 v37240;v04009 v0555\
    1 v06181 v09628;v16026 v16534 v16918 v18643 v16925 v18651 v24875 v27311 v16545 v25144 v18665 v\
    28289 v18669 v28297 v27325 v37232;v01216;v04015 v06130 v05607 v09703;v04015 v05607 v06130 v097\
    03"

/-- The serialization and relabeling witnesses for row 063 from column 000. -/
noncomputable def Row063From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16025/m7069 v16533/m7072 v1692\
    4/m7074 v18650/m7076 v16924/m7077 v18650/m7079 v24881/m7080 v27318/m7083 v16547/m7084 v25149/m\
    7086 v18672/m7088 v28303/m7089 v18672/m7090 v28303/m7091 v27329/m7093 v37240/m7095;v04009/m705\
    9 v05551/m6621 v06181/m7063 v09628/m7066;v16026/m7070 v16534/m7073 v16918/m7074 v18643/m7076 v\
    16925/m7077 v18651/m7079 v24875/m7081 v27311/m7083 v16545/m7085 v25144/m7087 v18665/m7088 v282\
    89/m7089 v18669/m7090 v28297/m7091 v27325/m7094 v37232/m7096;v01216/m6511;v04015/m7060 v06130/\
    m7061 v05607/m7064 v09703/m7068;v04015/m6616 v05607/m6621 v06130/m7062 v09703/m7066"

/-- The block column at an offset from column 000 in row 063. -/
noncomputable def Row063From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 063 from column 000. -/
def Row063From000Test (j : Fin 69) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 63) (Row063From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row063From000Witnesses[j.val]?.getD []) (Row063From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 063 from column 000. -/
abbrev Row063From000Claim (j : Fin 69) : Prop := Row063From000Test j = true

theorem Row063From000Tail : ∀ j : Fin 6, Row063From000Claim (indexAfter (n := 69) 63 j) := by
  exact RowCheck000325.sound (fun j : Fin 6 => Row063From000Test (indexAfter (n := 69) 63 j))
    (by checked_rfl)

theorem Row063From000Check : ∀ j : Fin 69, 63 ≤ j.val + 0 → Row063From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 63) Row063From000Tail j hupper


theorem Row063From000OK (j : Fin 69) (hupper : 63 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 63).val] = some F ∧
      decodeFlag root block.flags[(Row063From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row063From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row063From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block028.Rows056From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows064From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 064 starting at column 000. -/
noncomputable def Row064From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00963 v02454;v04034 v05558 v0\
    6174 v09635;v00440;v01236 v02694;v00978 v02482"

/-- The serialization and relabeling witnesses for row 064 from column 000. -/
noncomputable def Row064From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00963/02134/02134 v02454/0321\
    4/03214;v04034/012435/012435 v05558/014325/014325 v06174/104253/103524 v09635/024135/031425;v0\
    0440/0213/0213;v01236/10234/10234 v02694/01432/01432;v00978/02134/02134 v02482/03214/03214"

/-- The block column at an offset from column 000 in row 064. -/
noncomputable def Row064From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 064 from column 000. -/
def Row064From000Test (j : Fin 69) : Bool :=
    treeProgramGluingCellOK block root (blockIndex 64) (Row064From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row064From000Witnesses[j.val]?.getD []) (Row064From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 064 from column 000. -/
abbrev Row064From000Claim (j : Fin 69) : Prop := Row064From000Test j = true

theorem Row064From000Tail : ∀ j : Fin 5, Row064From000Claim (indexAfter (n := 69) 64 j) := by
  exact RowCheck000325.sound (fun j : Fin 5 => Row064From000Test (indexAfter (n := 69) 64 j))
    (by checked_rfl)

theorem Row064From000Check : ∀ j : Fin 69, 64 ≤ j.val + 0 → Row064From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 64) Row064From000Tail j hupper


theorem Row064From000OK (j : Fin 69) (hupper : 64 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 64).val] = some F ∧
      decodeFlag root block.flags[(Row064From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row064From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row064From000Check j hupper)



/-- The pattern keys and flag relabelings for row 065 starting at column 000. -/
noncomputable def Row065From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16030 v16539 v16919 v18644 v\
    16919 v18644 v24874 v27310 v16544 v25143 v18664 v28288 v18664 v28288 v27324 v37231;v01236;v040\
    21 v06155 v05600 v09696;v04041 v05635 v06124 v09690"

/-- The serialization and relabeling witnesses for row 065 from column 000. -/
noncomputable def Row065From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v16030/0123546/0123546 v16539\
    /0142536/0135246 v16919/0142653/0136254 v18644/0152634/0135624 v16919/0145326/0154236 v18644/0\
    153426/0153426 v24874/0162435/0135462 v27310/0163524/0153642 v16544/1045263/1046235 v25143/016\
    3245/0143562 v18664/1054362/1064325 v28288/0163542/0163542 v18664/1056243/1046523 v28288/01642\
    35/0145362 v27324/1064253/1046352 v37231/0162345/0134562;v01236/10243/10243;v04021/102435/1024\
    35 v06155/014253/013524 v05600/104523/104523 v09696/204531/150423;v04041/012345/012345 v05635/\
    014253/013524 v06124/104523/104523 v09690/015342/015342"

/-- The block column at an offset from column 000 in row 065. -/
noncomputable def Row065From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 065 from column 000. -/
def Row065From000Test (j : Fin 69) : Bool :=
    treeProgramGluingCellOK block root (blockIndex 65) (Row065From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row065From000Witnesses[j.val]?.getD []) (Row065From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 065 from column 000. -/
abbrev Row065From000Claim (j : Fin 69) : Prop := Row065From000Test j = true

theorem Row065From000Tail : ∀ j : Fin 4, Row065From000Claim (indexAfter (n := 69) 65 j) := by
  exact RowCheck000325.sound (fun j : Fin 4 => Row065From000Test (indexAfter (n := 69) 65 j))
    (by checked_rfl)

theorem Row065From000Check : ∀ j : Fin 69, 65 ≤ j.val + 0 → Row065From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 65) Row065From000Tail j hupper


theorem Row065From000OK (j : Fin 69) (hupper : 65 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 65).val] = some F ∧
      decodeFlag root block.flags[(Row065From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row065From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row065From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block028.Rows064From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows064From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 066 starting at column 000. -/
noncomputable def Row066From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00080;v00294;v00464"

/-- The serialization and relabeling witnesses for row 066 from column 000. -/
noncomputable def Row066From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00080/210/210;v00294/2013/1\
    203;v00464/0213/0213"

/-- The block column at an offset from column 000 in row 066. -/
noncomputable def Row066From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 066 from column 000. -/
def Row066From000Test (j : Fin 69) : Bool :=
    treeProgramGluingCellOK block root (blockIndex 66) (Row066From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row066From000Witnesses[j.val]?.getD []) (Row066From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 066 from column 000. -/
abbrev Row066From000Claim (j : Fin 69) : Prop := Row066From000Test j = true

theorem Row066From000Tail : ∀ j : Fin 3, Row066From000Claim (indexAfter (n := 69) 66 j) := by
  exact RowCheck000325.sound (fun j : Fin 3 => Row066From000Test (indexAfter (n := 69) 66 j))
    (by checked_rfl)

theorem Row066From000Check : ∀ j : Fin 69, 66 ≤ j.val + 0 → Row066From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 66) Row066From000Tail j hupper


theorem Row066From000OK (j : Fin 69) (hupper : 66 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 66).val] = some F ∧
      decodeFlag root block.flags[(Row066From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row066From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row066From000Check j hupper)



/-- The pattern keys and flag relabelings for row 067 starting at column 000. -/
noncomputable def Row067From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00882 v02422;v01181 v02736"

/-- The serialization and relabeling witnesses for row 067 from column 000. -/
noncomputable def Row067From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00882/20134/12034 v02422/4\
    0123/12340;v01181/10243/10243 v02736/10432/10432"

/-- The block column at an offset from column 000 in row 067. -/
noncomputable def Row067From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 067 from column 000. -/
def Row067From000Test (j : Fin 69) : Bool :=
    treeProgramGluingCellOK block root (blockIndex 67) (Row067From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row067From000Witnesses[j.val]?.getD []) (Row067From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 067 from column 000. -/
abbrev Row067From000Claim (j : Fin 69) : Prop := Row067From000Test j = true

theorem Row067From000Tail : ∀ j : Fin 2, Row067From000Claim (indexAfter (n := 69) 67 j) := by
  exact RowCheck000325.sound (fun j : Fin 2 => Row067From000Test (indexAfter (n := 69) 67 j))
    (by checked_rfl)

theorem Row067From000Check : ∀ j : Fin 69, 67 ≤ j.val + 0 → Row067From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 67) Row067From000Tail j hupper


theorem Row067From000OK (j : Fin 69) (hupper : 67 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 67).val] = some F ∧
      decodeFlag root block.flags[(Row067From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row067From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row067From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block028.Rows064From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block028.Rows064From000

open EN.Certificate.ReplayGluingRows.Block028



/-- The pattern keys and flag relabelings for row 068 starting at column 000. -/
noncomputable def Row068From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00991 v02495"

/-- The serialization and relabeling witnesses for row 068 from column 000. -/
noncomputable def Row068From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00991/02134/02134 v02495/\
    04123/02341"

/-- The block column at an offset from column 000 in row 068. -/
noncomputable def Row068From000Column (j : Fin 69) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 068 from column 000. -/
def Row068From000Test (j : Fin 69) : Bool :=
    treeProgramGluingCellOK block root (blockIndex 68) (Row068From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row068From000Witnesses[j.val]?.getD []) (Row068From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 068 from column 000. -/
abbrev Row068From000Claim (j : Fin 69) : Prop := Row068From000Test j = true

theorem Row068From000Tail : ∀ j : Fin 1, Row068From000Claim (indexAfter (n := 69) 68 j) := by
  exact RowCheck000325.sound (fun j : Fin 1 => Row068From000Test (indexAfter (n := 69) 68 j))
    (by checked_rfl)

theorem Row068From000Check : ∀ j : Fin 69, 68 ≤ j.val + 0 → Row068From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 68) Row068From000Tail j hupper


theorem Row068From000OK (j : Fin 69) (hupper : 68 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 68).val] = some F ∧
      decodeFlag root block.flags[(Row068From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row068From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row068From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block028.Rows064From000
end
end
end
