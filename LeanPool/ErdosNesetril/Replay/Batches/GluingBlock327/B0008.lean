/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.RowMoves326337.P000
public import LeanPool.ErdosNesetril.Replay.RowCheck326337
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block326.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Replay.Keys.P002

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock327.B0008 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows096From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 096 starting at column 000. -/
noncomputable def Row096From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;v11831 v15493;v14838 v15216;v14807 v15227;v14710 v15163;v14760 v15210;v14806 v\
      15171;v14839 v15220;v14864 v15234;v15484 v15666;v15450 v15690;v15484 v15599;v15483 v1566\
      5;v15502 v15685;v15448 v15555;v15483 v15598;v15502 v15623;v03182;v03249;v03179;v03237"

/-- The serialization and relabeling witnesses for row 096 from column 000. -/
noncomputable def Row096From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;v11831/EN.Certificate.RowMoves326337.m707 v15493/EN.Certificate.RowMoves326337\
      .m725;v14838/EN.Certificate.RowMoves326337.m709 v15216/EN.Certificate.RowMoves326337.m72\
      9;v14807/EN.Certificate.RowMoves326337.m708 v15227/EN.Certificate.RowMoves326337.m729;v1\
      4710/EN.Certificate.RowMoves326337.m709 v15163/EN.Certificate.RowMoves326337.m728;v14760\
      /EN.Certificate.RowMoves326337.m709 v15210/EN.Certificate.RowMoves326337.m728;v14806/EN.\
      Certificate.RowMoves326337.m709 v15171/EN.Certificate.RowMoves326337.m726;v14839/EN.Cert\
      ificate.RowMoves326337.m708 v15220/EN.Certificate.RowMoves326337.m729;v14864/EN.Certific\
      ate.RowMoves326337.m708 v15234/EN.Certificate.RowMoves326337.m729;v15484/EN.Certificate.\
      RowMoves326337.m714 v15666/EN.Certificate.RowMoves326337.m730;v15450/EN.Certificate.RowM\
      oves326337.m712 v15690/EN.Certificate.RowMoves326337.m733;v15484/EN.Certificate.RowMoves\
      326337.m715 v15599/EN.Certificate.RowMoves326337.m731;v15483/EN.Certificate.RowMoves3263\
      37.m716 v15665/EN.Certificate.RowMoves326337.m732;v15502/EN.Certificate.RowMoves326337.m\
      716 v15685/EN.Certificate.RowMoves326337.m732;v15448/EN.Certificate.RowMoves326337.m717 \
      v15555/EN.Certificate.RowMoves326337.m732;v15483/EN.Certificate.RowMoves326337.m717 v155\
      98/EN.Certificate.RowMoves326337.m733;v15502/EN.Certificate.RowMoves326337.m717 v15623/E\
      N.Certificate.RowMoves326337.m733;v03182/EN.Certificate.RowMoves326337.m37;v03249/EN.Cer\
      tificate.RowMoves326337.m40;v03179/EN.Certificate.RowMoves326337.m39;v03237/EN.Certifica\
      te.RowMoves326337.m39"

/-- The block column at an offset from column 000 in row 096. -/
noncomputable def Row096From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 096 from column 000. -/
def Row096From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 96) (Row096From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row096From000Witnesses[j.val]?.getD []) (Row096From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 096 from column 000. -/
abbrev Row096From000Claim (j : Fin 116) : Prop := Row096From000Test j = true

theorem Row096From000Tail : ∀ j : Fin 20, Row096From000Claim (indexAfter (n := 116) 96 j) := by
  exact RowCheck326337.sound (fun j : Fin 20 => Row096From000Test (indexAfter (n := 116) 96 j))
    (by checked_rfl)

theorem Row096From000Check : ∀ j : Fin 116, 96 ≤ j.val + 0 → Row096From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 96) Row096From000Tail j hupper


theorem Row096From000OK (j : Fin 116) (hupper : 96 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 96).val] = some F ∧
      decodeFlag root block.flags[(Row096From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row096From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row096From000Check j hupper)



/-- The pattern keys and flag relabelings for row 097 starting at column 000. -/
noncomputable def Row097From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;v11396 v14210;v11409 v14223;v11276 v14071;v11315 v14178;v11354 v14123;v11402 \
      v14216;v11415 v14235;v15017 v15361;v15034 v15397;v15034 v15373;v14907 v15308;v14968 v153\
      67;v14907 v15273;v15022 v15332;v15027 v15378;v02927;v03003;v02841;v02946"

/-- The serialization and relabeling witnesses for row 097 from column 000. -/
noncomputable def Row097From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;v11396/EN.Certificate.RowMoves326337.m734 v14210/EN.Certificate.RowMoves32633\
      7.m738;v11409/EN.Certificate.RowMoves326337.m734 v14223/EN.Certificate.RowMoves326337.m7\
      38;v11276/EN.Certificate.RowMoves326337.m734 v14071/EN.Certificate.RowMoves326337.m738;v\
      11315/EN.Certificate.RowMoves326337.m734 v14178/EN.Certificate.RowMoves326337.m738;v1135\
      4/EN.Certificate.RowMoves326337.m735 v14123/EN.Certificate.RowMoves326337.m739;v11402/EN\
      .Certificate.RowMoves326337.m735 v14216/EN.Certificate.RowMoves326337.m739;v11415/EN.Cer\
      tificate.RowMoves326337.m735 v14235/EN.Certificate.RowMoves326337.m739;v15017/EN.Certifi\
      cate.RowMoves326337.m736 v15361/EN.Certificate.RowMoves326337.m740;v15034/EN.Certificate\
      .RowMoves326337.m736 v15397/EN.Certificate.RowMoves326337.m740;v15034/EN.Certificate.Row\
      Moves326337.m737 v15373/EN.Certificate.RowMoves326337.m740;v14907/EN.Certificate.RowMove\
      s326337.m736 v15308/EN.Certificate.RowMoves326337.m742;v14968/EN.Certificate.RowMoves326\
      337.m736 v15367/EN.Certificate.RowMoves326337.m742;v14907/EN.Certificate.RowMoves326337.\
      m737 v15273/EN.Certificate.RowMoves326337.m740;v15022/EN.Certificate.RowMoves326337.m73\
      6 v15332/EN.Certificate.RowMoves326337.m743;v15027/EN.Certificate.RowMoves326337.m737 v1\
      5378/EN.Certificate.RowMoves326337.m743;v02927/EN.Certificate.RowMoves326337.m41;v03003/\
      EN.Certificate.RowMoves326337.m41;v02841/EN.Certificate.RowMoves326337.m42;v02946/EN.Cer\
      tificate.RowMoves326337.m42"

/-- The block column at an offset from column 000 in row 097. -/
noncomputable def Row097From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 097 from column 000. -/
def Row097From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 97) (Row097From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row097From000Witnesses[j.val]?.getD []) (Row097From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 097 from column 000. -/
abbrev Row097From000Claim (j : Fin 116) : Prop := Row097From000Test j = true

theorem Row097From000Tail : ∀ j : Fin 19, Row097From000Claim (indexAfter (n := 116) 97 j) := by
  exact RowCheck326337.sound (fun j : Fin 19 => Row097From000Test (indexAfter (n := 116) 97 j))
    (by checked_rfl)

theorem Row097From000Check : ∀ j : Fin 116, 97 ≤ j.val + 0 → Row097From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 97) Row097From000Tail j hupper


theorem Row097From000OK (j : Fin 116) (hupper : 97 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 97).val] = some F ∧
      decodeFlag root block.flags[(Row097From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row097From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row097From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows096From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows096From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 098 starting at column 000. -/
noncomputable def Row098From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;v11456 v14283;v11289 v14084;v11328 v14191;v11375 v14144;v11435 v14255;v1146\
      2 v14295;v15034 v15397;v15103 v15413;v15110 v15397;v14928 v15346;v14989 v15389;v14942 v1\
      5283;v15058 v15346;v15089 v15389;v03003;v03056;v02883;v02980"

/-- The serialization and relabeling witnesses for row 098 from column 000. -/
noncomputable def Row098From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;v11456/EN.Certificate.RowMoves326337.m734 v14283/EN.Certificate.RowMoves3263\
      37.m738;v11289/EN.Certificate.RowMoves326337.m734 v14084/EN.Certificate.RowMoves326337.m\
      738;v11328/EN.Certificate.RowMoves326337.m734 v14191/EN.Certificate.RowMoves326337.m738;\
      v11375/EN.Certificate.RowMoves326337.m735 v14144/EN.Certificate.RowMoves326337.m739;v114\
      35/EN.Certificate.RowMoves326337.m735 v14255/EN.Certificate.RowMoves326337.m739;v11462/E\
      N.Certificate.RowMoves326337.m735 v14295/EN.Certificate.RowMoves326337.m739;v15034/EN.Ce\
      rtificate.RowMoves326337.m736 v15397/EN.Certificate.RowMoves326337.m740;v15103/EN.Certif\
      icate.RowMoves326337.m736 v15413/EN.Certificate.RowMoves326337.m742;v15110/EN.Certificat\
      e.RowMoves326337.m736 v15397/EN.Certificate.RowMoves326337.m741;v14928/EN.Certificate.Ro\
      wMoves326337.m736 v15346/EN.Certificate.RowMoves326337.m742;v14989/EN.Certificate.RowMov\
      es326337.m736 v15389/EN.Certificate.RowMoves326337.m742;v14942/EN.Certificate.RowMoves32\
      6337.m737 v15283/EN.Certificate.RowMoves326337.m742;v15058/EN.Certificate.RowMoves326337\
      .m736 v15346/EN.Certificate.RowMoves326337.m743;v15089/EN.Certificate.RowMoves326337.m73\
      7 v15389/EN.Certificate.RowMoves326337.m743;v03003/EN.Certificate.RowMoves326337.m41;v03\
      056/EN.Certificate.RowMoves326337.m42;v02883/EN.Certificate.RowMoves326337.m42;v02980/EN\
      .Certificate.RowMoves326337.m42"

/-- The block column at an offset from column 000 in row 098. -/
noncomputable def Row098From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 098 from column 000. -/
def Row098From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 98) (Row098From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row098From000Witnesses[j.val]?.getD []) (Row098From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 098 from column 000. -/
abbrev Row098From000Claim (j : Fin 116) : Prop := Row098From000Test j = true

theorem Row098From000Tail : ∀ j : Fin 18, Row098From000Claim (indexAfter (n := 116) 98 j) := by
  exact RowCheck326337.sound (fun j : Fin 18 => Row098From000Test (indexAfter (n := 116) 98 j))
    (by checked_rfl)

theorem Row098From000Check : ∀ j : Fin 116, 98 ≤ j.val + 0 → Row098From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 98) Row098From000Tail j hupper


theorem Row098From000OK (j : Fin 116) (hupper : 98 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 98).val] = some F ∧
      decodeFlag root block.flags[(Row098From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row098From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row098From000Check j hupper)



/-- The pattern keys and flag relabelings for row 099 starting at column 000. -/
noncomputable def Row099From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;v11257 v14052;v11263 v14065;v11269 v14058;v11282 v14077;v11295 v14096;v1490\
      7 v15308;v14928 v15346;v14942 v15332;v14881 v15289;v14893 v15301;v14888 v15265;v14914 v1\
      5315;v14935 v15325;v02841;v02883;v02786;v02820"

/-- The serialization and relabeling witnesses for row 099 from column 000. -/
noncomputable def Row099From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;v11257/EN.Certificate.RowMoves326337.m734 v14052/EN.Certificate.RowMoves326\
      337.m738;v11263/EN.Certificate.RowMoves326337.m734 v14065/EN.Certificate.RowMoves326337.\
      m738;v11269/EN.Certificate.RowMoves326337.m735 v14058/EN.Certificate.RowMoves326337.m739\
      \x3bv11282/EN.Certificate.RowMoves326337.m735 v14077/EN.Certificate.RowMoves326337.m739;\
      v11295/EN.Certificate.RowMoves326337.m735 v14096/EN.Certificate.RowMoves326337.m739;v149\
      07/EN.Certificate.RowMoves326337.m736 v15308/EN.Certificate.RowMoves326337.m742;v14928/E\
      N.Certificate.RowMoves326337.m736 v15346/EN.Certificate.RowMoves326337.m742;v14942/EN.Ce\
      rtificate.RowMoves326337.m736 v15332/EN.Certificate.RowMoves326337.m742;v14881/EN.Certif\
      icate.RowMoves326337.m736 v15289/EN.Certificate.RowMoves326337.m742;v14893/EN.Certificat\
      e.RowMoves326337.m736 v15301/EN.Certificate.RowMoves326337.m742;v14888/EN.Certificate.Ro\
      wMoves326337.m736 v15265/EN.Certificate.RowMoves326337.m742;v14914/EN.Certificate.RowMov\
      es326337.m736 v15315/EN.Certificate.RowMoves326337.m742;v14935/EN.Certificate.RowMoves32\
      6337.m736 v15325/EN.Certificate.RowMoves326337.m742;v02841/EN.Certificate.RowMoves326337\
      .m42;v02883/EN.Certificate.RowMoves326337.m42;v02786/EN.Certificate.RowMoves326337.m42;v\
      02820/EN.Certificate.RowMoves326337.m42"

/-- The block column at an offset from column 000 in row 099. -/
noncomputable def Row099From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 099 from column 000. -/
def Row099From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 99) (Row099From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row099From000Witnesses[j.val]?.getD []) (Row099From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 099 from column 000. -/
abbrev Row099From000Claim (j : Fin 116) : Prop := Row099From000Test j = true

theorem Row099From000Tail : ∀ j : Fin 17, Row099From000Claim (indexAfter (n := 116) 99 j) := by
  exact RowCheck326337.sound (fun j : Fin 17 => Row099From000Test (indexAfter (n := 116) 99 j))
    (by checked_rfl)

theorem Row099From000Check : ∀ j : Fin 116, 99 ≤ j.val + 0 → Row099From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 99) Row099From000Tail j hupper


theorem Row099From000OK (j : Fin 116) (hupper : 99 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 99).val] = some F ∧
      decodeFlag root block.flags[(Row099From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row099From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row099From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows096From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows096From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 100 starting at column 000. -/
noncomputable def Row100From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;v11302 v14172;v11308 v14116;v11321 v14184;v11334 v14203;v14968 v15367;v149\
      89 v15389;v15003 v15378;v14893 v15301;v14956 v15360;v14900 v15272;v14975 v15325;v14996 v\
      15372;v02946;v02980;v02820;v02925"

/-- The serialization and relabeling witnesses for row 100 from column 000. -/
noncomputable def Row100From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;v11302/EN.Certificate.RowMoves326337.m734 v14172/EN.Certificate.RowMoves32\
      6337.m738;v11308/EN.Certificate.RowMoves326337.m735 v14116/EN.Certificate.RowMoves326337\
      .m739;v11321/EN.Certificate.RowMoves326337.m735 v14184/EN.Certificate.RowMoves326337.m73\
      9;v11334/EN.Certificate.RowMoves326337.m735 v14203/EN.Certificate.RowMoves326337.m739;v1\
      4968/EN.Certificate.RowMoves326337.m736 v15367/EN.Certificate.RowMoves326337.m742;v14989\
      /EN.Certificate.RowMoves326337.m736 v15389/EN.Certificate.RowMoves326337.m742;v15003/EN.\
      Certificate.RowMoves326337.m736 v15378/EN.Certificate.RowMoves326337.m742;v14893/EN.Cert\
      ificate.RowMoves326337.m736 v15301/EN.Certificate.RowMoves326337.m742;v14956/EN.Certific\
      ate.RowMoves326337.m736 v15360/EN.Certificate.RowMoves326337.m742;v14900/EN.Certificate.\
      RowMoves326337.m737 v15272/EN.Certificate.RowMoves326337.m742;v14975/EN.Certificate.RowM\
      oves326337.m736 v15325/EN.Certificate.RowMoves326337.m743;v14996/EN.Certificate.RowMoves\
      326337.m736 v15372/EN.Certificate.RowMoves326337.m742;v02946/EN.Certificate.RowMoves3263\
      37.m42;v02980/EN.Certificate.RowMoves326337.m42;v02820/EN.Certificate.RowMoves326337.m42\
      \x3bv02925/EN.Certificate.RowMoves326337.m42"

/-- The block column at an offset from column 000 in row 100. -/
noncomputable def Row100From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 100 from column 000. -/
def Row100From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 100) (Row100From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row100From000Witnesses[j.val]?.getD []) (Row100From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 100 from column 000. -/
abbrev Row100From000Claim (j : Fin 116) : Prop := Row100From000Test j = true

theorem Row100From000Tail : ∀ j : Fin 16, Row100From000Claim (indexAfter (n := 116) 100 j) := by
  exact RowCheck326337.sound (fun j : Fin 16 => Row100From000Test (indexAfter (n := 116) 100 j))
    (by checked_rfl)

theorem Row100From000Check : ∀ j : Fin 116, 100 ≤ j.val + 0 → Row100From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 100) Row100From000Tail j hupper


theorem Row100From000OK (j : Fin 116) (hupper : 100 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 100).val] = some F ∧
      decodeFlag root block.flags[(Row100From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row100From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row100From000Check j hupper)



/-- The pattern keys and flag relabelings for row 101 starting at column 000. -/
noncomputable def Row101From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;v11348 v14110;v11368 v14137;v11389 v14165;v14968 v15302;v15003 v15354;v14\
      989 v15326;v14900 v15296;v14963 v15309;v14893 v15266;v14975 v15321;v14982 v15333;v02822;\
      v02906;v02807;v02843"

/-- The serialization and relabeling witnesses for row 101 from column 000. -/
noncomputable def Row101From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;v11348/EN.Certificate.RowMoves326337.m734 v14110/EN.Certificate.RowMoves3\
      26337.m738;v11368/EN.Certificate.RowMoves326337.m734 v14137/EN.Certificate.RowMoves32633\
      7.m738;v11389/EN.Certificate.RowMoves326337.m734 v14165/EN.Certificate.RowMoves326337.m7\
      38;v14968/EN.Certificate.RowMoves326337.m737 v15302/EN.Certificate.RowMoves326337.m740;v\
      15003/EN.Certificate.RowMoves326337.m737 v15354/EN.Certificate.RowMoves326337.m740;v1498\
      9/EN.Certificate.RowMoves326337.m737 v15326/EN.Certificate.RowMoves326337.m740;v14900/EN\
      .Certificate.RowMoves326337.m736 v15296/EN.Certificate.RowMoves326337.m742;v14963/EN.Cer\
      tificate.RowMoves326337.m736 v15309/EN.Certificate.RowMoves326337.m740;v14893/EN.Certifi\
      cate.RowMoves326337.m737 v15266/EN.Certificate.RowMoves326337.m740;v14975/EN.Certificate\
      .RowMoves326337.m737 v15321/EN.Certificate.RowMoves326337.m743;v14982/EN.Certificate.Row\
      Moves326337.m737 v15333/EN.Certificate.RowMoves326337.m740;v02822/EN.Certificate.RowMove\
      s326337.m41;v02906/EN.Certificate.RowMoves326337.m41;v02807/EN.Certificate.RowMoves32633\
      7.m42;v02843/EN.Certificate.RowMoves326337.m41"

/-- The block column at an offset from column 000 in row 101. -/
noncomputable def Row101From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 101 from column 000. -/
def Row101From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 101) (Row101From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row101From000Witnesses[j.val]?.getD []) (Row101From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 101 from column 000. -/
abbrev Row101From000Claim (j : Fin 116) : Prop := Row101From000Test j = true

theorem Row101From000Tail : ∀ j : Fin 15, Row101From000Claim (indexAfter (n := 116) 101 j) := by
  exact RowCheck326337.sound (fun j : Fin 15 => Row101From000Test (indexAfter (n := 116) 101 j))
    (by checked_rfl)

theorem Row101From000Check : ∀ j : Fin 116, 101 ≤ j.val + 0 → Row101From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 101) Row101From000Tail j hupper


theorem Row101From000OK (j : Fin 116) (hupper : 101 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 101).val] = some F ∧
      decodeFlag root block.flags[(Row101From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row101From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row101From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows096From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows096From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 102 starting at column 000. -/
noncomputable def Row102From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;v11429 v14249;v11449 v14276;v15027 v15383;v15077 v15407;v15089 v15383;v1\
      4921 v15339;v14982 v15382;v14935 v15279;v15051 v15339;v15084 v15382;v02961;v03035;v02862\
      \x3bv02959"

/-- The serialization and relabeling witnesses for row 102 from column 000. -/
noncomputable def Row102From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;v11429/EN.Certificate.RowMoves326337.m734 v14249/EN.Certificate.RowMoves\
      326337.m738;v11449/EN.Certificate.RowMoves326337.m734 v14276/EN.Certificate.RowMoves3263\
      37.m738;v15027/EN.Certificate.RowMoves326337.m736 v15383/EN.Certificate.RowMoves326337.m\
      740;v15077/EN.Certificate.RowMoves326337.m736 v15407/EN.Certificate.RowMoves326337.m742;\
      v15089/EN.Certificate.RowMoves326337.m736 v15383/EN.Certificate.RowMoves326337.m741;v149\
      21/EN.Certificate.RowMoves326337.m736 v15339/EN.Certificate.RowMoves326337.m742;v14982/E\
      N.Certificate.RowMoves326337.m736 v15382/EN.Certificate.RowMoves326337.m742;v14935/EN.Ce\
      rtificate.RowMoves326337.m737 v15279/EN.Certificate.RowMoves326337.m742;v15051/EN.Certif\
      icate.RowMoves326337.m736 v15339/EN.Certificate.RowMoves326337.m743;v15084/EN.Certificat\
      e.RowMoves326337.m736 v15382/EN.Certificate.RowMoves326337.m743;v02961/EN.Certificate.Ro\
      wMoves326337.m41;v03035/EN.Certificate.RowMoves326337.m42;v02862/EN.Certificate.RowMoves\
      326337.m42;v02959/EN.Certificate.RowMoves326337.m42"

/-- The block column at an offset from column 000 in row 102. -/
noncomputable def Row102From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 102 from column 000. -/
def Row102From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 102) (Row102From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row102From000Witnesses[j.val]?.getD []) (Row102From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 102 from column 000. -/
abbrev Row102From000Claim (j : Fin 116) : Prop := Row102From000Test j = true

theorem Row102From000Tail : ∀ j : Fin 14, Row102From000Claim (indexAfter (n := 116) 102 j) := by
  exact RowCheck326337.sound (fun j : Fin 14 => Row102From000Test (indexAfter (n := 116) 102 j))
    (by checked_rfl)

theorem Row102From000Check : ∀ j : Fin 116, 102 ≤ j.val + 0 → Row102From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 102) Row102From000Tail j hupper


theorem Row102From000OK (j : Fin 116) (hupper : 102 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 102).val] = some F ∧
      decodeFlag root block.flags[(Row102From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row102From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row102From000Check j hupper)



/-- The pattern keys and flag relabelings for row 103 starting at column 000. -/
noncomputable def Row103From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;v11476 v14322;v15041 v15390;v15115 v15419;v15115 v15390;v14949 v15353;v\
      15010 v15396;v14949 v15284;v15065 v15353;v15096 v15396;v02982;v03077;v02904;v03001"

/-- The serialization and relabeling witnesses for row 103 from column 000. -/
noncomputable def Row103From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;v11476/EN.Certificate.RowMoves326337.m734 v14322/EN.Certificate.RowMove\
      s326337.m738;v15041/EN.Certificate.RowMoves326337.m736 v15390/EN.Certificate.RowMoves326\
      337.m740;v15115/EN.Certificate.RowMoves326337.m736 v15419/EN.Certificate.RowMoves326337.\
      m742;v15115/EN.Certificate.RowMoves326337.m737 v15390/EN.Certificate.RowMoves326337.m741\
      \x3bv14949/EN.Certificate.RowMoves326337.m736 v15353/EN.Certificate.RowMoves326337.m742;\
      v15010/EN.Certificate.RowMoves326337.m736 v15396/EN.Certificate.RowMoves326337.m742;v149\
      49/EN.Certificate.RowMoves326337.m737 v15284/EN.Certificate.RowMoves326337.m740;v15065/E\
      N.Certificate.RowMoves326337.m736 v15353/EN.Certificate.RowMoves326337.m743;v15096/EN.Ce\
      rtificate.RowMoves326337.m737 v15396/EN.Certificate.RowMoves326337.m743;v02982/EN.Certif\
      icate.RowMoves326337.m41;v03077/EN.Certificate.RowMoves326337.m42;v02904/EN.Certificate.\
      RowMoves326337.m42;v03001/EN.Certificate.RowMoves326337.m42"

/-- The block column at an offset from column 000 in row 103. -/
noncomputable def Row103From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 103 from column 000. -/
def Row103From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 103) (Row103From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row103From000Witnesses[j.val]?.getD []) (Row103From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 103 from column 000. -/
abbrev Row103From000Claim (j : Fin 116) : Prop := Row103From000Test j = true

theorem Row103From000Tail : ∀ j : Fin 13, Row103From000Claim (indexAfter (n := 116) 103 j) := by
  exact RowCheck326337.sound (fun j : Fin 13 => Row103From000Test (indexAfter (n := 116) 103 j))
    (by checked_rfl)

theorem Row103From000Check : ∀ j : Fin 116, 103 ≤ j.val + 0 → Row103From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 103) Row103From000Tail j hupper


theorem Row103From000OK (j : Fin 116) (hupper : 103 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 103).val] = some F ∧
      decodeFlag root block.flags[(Row103From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row103From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row103From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows096From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows104From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 104 starting at column 000. -/
noncomputable def Row104From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;;v15568 v15741;v15606 v15776;v15585 v15758;v15573 v15746;v15579 v15752;\
      v15523 v15712;v15592 v15763;v15599 v15769;v03341;v03449;v03359;v03378"

/-- The serialization and relabeling witnesses for row 104 from column 000. -/
noncomputable def Row104From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;;v15568/EN.Certificate.RowMoves326337.m744 v15741/EN.Certificate.RowMov\
      es326337.m748;v15606/EN.Certificate.RowMoves326337.m744 v15776/EN.Certificate.RowMoves32\
      6337.m748;v15585/EN.Certificate.RowMoves326337.m745 v15758/EN.Certificate.RowMoves326337\
      .m749;v15573/EN.Certificate.RowMoves326337.m746 v15746/EN.Certificate.RowMoves326337.m75\
      4;v15579/EN.Certificate.RowMoves326337.m744 v15752/EN.Certificate.RowMoves326337.m748;v1\
      5523/EN.Certificate.RowMoves326337.m745 v15712/EN.Certificate.RowMoves326337.m749;v15592\
      /EN.Certificate.RowMoves326337.m745 v15763/EN.Certificate.RowMoves326337.m756;v15599/EN.\
      Certificate.RowMoves326337.m745 v15769/EN.Certificate.RowMoves326337.m749;v03341/EN.Cert\
      ificate.RowMoves326337.m43;v03449/EN.Certificate.RowMoves326337.m43;v03359/EN.Certificat\
      e.RowMoves326337.m45;v03378/EN.Certificate.RowMoves326337.m43"

/-- The block column at an offset from column 000 in row 104. -/
noncomputable def Row104From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 104 from column 000. -/
def Row104From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 104) (Row104From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row104From000Witnesses[j.val]?.getD []) (Row104From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 104 from column 000. -/
abbrev Row104From000Claim (j : Fin 116) : Prop := Row104From000Test j = true

theorem Row104From000Tail : ∀ j : Fin 12, Row104From000Claim (indexAfter (n := 116) 104 j) := by
  exact RowCheck326337.sound (fun j : Fin 12 => Row104From000Test (indexAfter (n := 116) 104 j))
    (by checked_rfl)

theorem Row104From000Check : ∀ j : Fin 116, 104 ≤ j.val + 0 → Row104From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 104) Row104From000Tail j hupper


theorem Row104From000OK (j : Fin 116) (hupper : 104 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 104).val] = some F ∧
      decodeFlag root block.flags[(Row104From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row104From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row104From000Check j hupper)



/-- The pattern keys and flag relabelings for row 105 starting at column 000. -/
noncomputable def Row105From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;;;v15696 v15796;v15673 v15776;v15605 v15775;v15629 v15791;v15561 v15735\
      \x3bv15672 v15775;v15690 v15791;v03449;v03511;v03446;v03495"

/-- The serialization and relabeling witnesses for row 105 from column 000. -/
noncomputable def Row105From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;;;v15696/EN.Certificate.RowMoves326337.m746 v15796/EN.Certificate.RowMo\
      ves326337.m754;v15673/EN.Certificate.RowMoves326337.m745 v15776/EN.Certificate.RowMoves3\
      26337.m751;v15605/EN.Certificate.RowMoves326337.m746 v15775/EN.Certificate.RowMoves32633\
      7.m754;v15629/EN.Certificate.RowMoves326337.m746 v15791/EN.Certificate.RowMoves326337.m7\
      54;v15561/EN.Certificate.RowMoves326337.m747 v15735/EN.Certificate.RowMoves326337.m755;v\
      15672/EN.Certificate.RowMoves326337.m747 v15775/EN.Certificate.RowMoves326337.m756;v1569\
      0/EN.Certificate.RowMoves326337.m747 v15791/EN.Certificate.RowMoves326337.m756;v03449/EN\
      .Certificate.RowMoves326337.m43;v03511/EN.Certificate.RowMoves326337.m45;v03446/EN.Certi\
      ficate.RowMoves326337.m45;v03495/EN.Certificate.RowMoves326337.m45"

/-- The block column at an offset from column 000 in row 105. -/
noncomputable def Row105From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 105 from column 000. -/
def Row105From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 105) (Row105From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row105From000Witnesses[j.val]?.getD []) (Row105From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 105 from column 000. -/
abbrev Row105From000Claim (j : Fin 116) : Prop := Row105From000Test j = true

theorem Row105From000Tail : ∀ j : Fin 11, Row105From000Claim (indexAfter (n := 116) 105 j) := by
  exact RowCheck326337.sound (fun j : Fin 11 => Row105From000Test (indexAfter (n := 116) 105 j))
    (by checked_rfl)

theorem Row105From000Check : ∀ j : Fin 116, 105 ≤ j.val + 0 → Row105From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 105) Row105From000Tail j hupper


theorem Row105From000OK (j : Fin 116) (hupper : 105 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 105).val] = some F ∧
      decodeFlag root block.flags[(Row105From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row105From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row105From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows104From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows104From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 106 starting at column 000. -/
noncomputable def Row106From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;;;;v15655 v15758;v15591 v15763;v15617 v15769;v15549 v15725;v15660 v1576\
      3;v15666 v15769;v03399;v03449;v03412;v03428"

/-- The serialization and relabeling witnesses for row 106 from column 000. -/
noncomputable def Row106From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;;;;v15655/EN.Certificate.RowMoves326337.m744 v15758/EN.Certificate.RowM\
      oves326337.m753;v15591/EN.Certificate.RowMoves326337.m746 v15763/EN.Certificate.RowMoves\
      326337.m754;v15617/EN.Certificate.RowMoves326337.m744 v15769/EN.Certificate.RowMoves3263\
      37.m750;v15549/EN.Certificate.RowMoves326337.m745 v15725/EN.Certificate.RowMoves326337.m\
      749;v15660/EN.Certificate.RowMoves326337.m747 v15763/EN.Certificate.RowMoves326337.m758;\
      v15666/EN.Certificate.RowMoves326337.m744 v15769/EN.Certificate.RowMoves326337.m752;v033\
      99/EN.Certificate.RowMoves326337.m43;v03449/EN.Certificate.RowMoves326337.m44;v03412/EN.\
      Certificate.RowMoves326337.m45;v03428/EN.Certificate.RowMoves326337.m44"

/-- The block column at an offset from column 000 in row 106. -/
noncomputable def Row106From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 106 from column 000. -/
def Row106From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 106) (Row106From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row106From000Witnesses[j.val]?.getD []) (Row106From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 106 from column 000. -/
abbrev Row106From000Claim (j : Fin 116) : Prop := Row106From000Test j = true

theorem Row106From000Tail : ∀ j : Fin 10, Row106From000Claim (indexAfter (n := 116) 106 j) := by
  exact RowCheck326337.sound (fun j : Fin 10 => Row106From000Test (indexAfter (n := 116) 106 j))
    (by checked_rfl)

theorem Row106From000Check : ∀ j : Fin 116, 106 ≤ j.val + 0 → Row106From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 106) Row106From000Tail j hupper


theorem Row106From000OK (j : Fin 116) (hupper : 106 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 106).val] = some F ∧
      decodeFlag root block.flags[(Row106From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row106From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row106From000Check j hupper)



/-- The pattern keys and flag relabelings for row 107 starting at column 000. -/
noncomputable def Row107From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;;;;;v15567 v15740;v15578 v15751;v15522 v15711;v15584 v15757;v15598 v157\
      68;v03359;v03446;v03338;v03375"

/-- The serialization and relabeling witnesses for row 107 from column 000. -/
noncomputable def Row107From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;;;;;v15567/EN.Certificate.RowMoves326337.m746 v15740/EN.Certificate.Row\
      Moves326337.m754;v15578/EN.Certificate.RowMoves326337.m746 v15751/EN.Certificate.RowMove\
      s326337.m754;v15522/EN.Certificate.RowMoves326337.m747 v15711/EN.Certificate.RowMoves326\
      337.m755;v15584/EN.Certificate.RowMoves326337.m747 v15757/EN.Certificate.RowMoves326337.\
      m755;v15598/EN.Certificate.RowMoves326337.m747 v15768/EN.Certificate.RowMoves326337.m755\
      \x3bv03359/EN.Certificate.RowMoves326337.m45;v03446/EN.Certificate.RowMoves326337.m45;v0\
      3338/EN.Certificate.RowMoves326337.m45;v03375/EN.Certificate.RowMoves326337.m45"

/-- The block column at an offset from column 000 in row 107. -/
noncomputable def Row107From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 107 from column 000. -/
def Row107From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 107) (Row107From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row107From000Witnesses[j.val]?.getD []) (Row107From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 107 from column 000. -/
abbrev Row107From000Claim (j : Fin 116) : Prop := Row107From000Test j = true

theorem Row107From000Tail : ∀ j : Fin 9, Row107From000Claim (indexAfter (n := 116) 107 j) := by
  exact RowCheck326337.sound (fun j : Fin 9 => Row107From000Test (indexAfter (n := 116) 107 j))
    (by checked_rfl)

theorem Row107From000Check : ∀ j : Fin 116, 107 ≤ j.val + 0 → Row107From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 107) Row107From000Tail j hupper


theorem Row107From000OK (j : Fin 116) (hupper : 107 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 107).val] = some F ∧
      decodeFlag root block.flags[(Row107From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row107From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row107From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows104From000
end
end
end

/- ENReplay.Batches.GluingBlock327.B0009 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows104From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 108 starting at column 000. -/
noncomputable def Row108From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;;;;;;v15611 v15781;v15529 v15718;v15616 v15768;v15623 v15786;v03378;v03\
      495;v03375;v03467"

/-- The serialization and relabeling witnesses for row 108 from column 000. -/
noncomputable def Row108From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;;;;;;v15611/EN.Certificate.RowMoves326337.m746 v15781/EN.Certificate.Ro\
      wMoves326337.m754;v15529/EN.Certificate.RowMoves326337.m747 v15718/EN.Certificate.RowMov\
      es326337.m755;v15616/EN.Certificate.RowMoves326337.m747 v15768/EN.Certificate.RowMoves32\
      6337.m756;v15623/EN.Certificate.RowMoves326337.m747 v15786/EN.Certificate.RowMoves326337\
      .m755;v03378/EN.Certificate.RowMoves326337.m43;v03495/EN.Certificate.RowMoves326337.m45;\
      v03375/EN.Certificate.RowMoves326337.m45;v03467/EN.Certificate.RowMoves326337.m45"

/-- The block column at an offset from column 000 in row 108. -/
noncomputable def Row108From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 108 from column 000. -/
def Row108From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 108) (Row108From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row108From000Witnesses[j.val]?.getD []) (Row108From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 108 from column 000. -/
abbrev Row108From000Claim (j : Fin 116) : Prop := Row108From000Test j = true

theorem Row108From000Tail : ∀ j : Fin 8, Row108From000Claim (indexAfter (n := 116) 108 j) := by
  exact RowCheck326337.sound (fun j : Fin 8 => Row108From000Test (indexAfter (n := 116) 108 j))
    (by checked_rfl)

theorem Row108From000Check : ∀ j : Fin 116, 108 ≤ j.val + 0 → Row108From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 108) Row108From000Tail j hupper


theorem Row108From000OK (j : Fin 116) (hupper : 108 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 108).val] = some F ∧
      decodeFlag root block.flags[(Row108From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row108From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row108From000Check j hupper)



/-- The pattern keys and flag relabelings for row 109 starting at column 000. -/
noncomputable def Row109From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;;;;;;;v15517 v15706;v15548 v15724;v15555 v15730;v03292;v03326;v03289;v0\
      3310"

/-- The serialization and relabeling witnesses for row 109 from column 000. -/
noncomputable def Row109From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;;;;;;;v15517/EN.Certificate.RowMoves326337.m746 v15706/EN.Certificate.R\
      owMoves326337.m754;v15548/EN.Certificate.RowMoves326337.m746 v15724/EN.Certificate.RowMo\
      ves326337.m754;v15555/EN.Certificate.RowMoves326337.m746 v15730/EN.Certificate.RowMoves3\
      26337.m754;v03292/EN.Certificate.RowMoves326337.m43;v03326/EN.Certificate.RowMoves326337\
      .m45;v03289/EN.Certificate.RowMoves326337.m45;v03310/EN.Certificate.RowMoves326337.m45"

/-- The block column at an offset from column 000 in row 109. -/
noncomputable def Row109From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 109 from column 000. -/
def Row109From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 109) (Row109From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row109From000Witnesses[j.val]?.getD []) (Row109From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 109 from column 000. -/
abbrev Row109From000Claim (j : Fin 116) : Prop := Row109From000Test j = true

theorem Row109From000Tail : ∀ j : Fin 7, Row109From000Claim (indexAfter (n := 116) 109 j) := by
  exact RowCheck326337.sound (fun j : Fin 7 => Row109From000Test (indexAfter (n := 116) 109 j))
    (by checked_rfl)

theorem Row109From000Check : ∀ j : Fin 116, 109 ≤ j.val + 0 → Row109From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 109) Row109From000Tail j hupper


theorem Row109From000OK (j : Fin 116) (hupper : 109 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 109).val] = some F ∧
      decodeFlag root block.flags[(Row109From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row109From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row109From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows104From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows104From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 110 starting at column 000. -/
noncomputable def Row110From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;;;;;;;;v15654 v15757;v15665 v15768;v03412;v03446;v03396;v03425"

/-- The serialization and relabeling witnesses for row 110 from column 000. -/
noncomputable def Row110From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;;;;;;;;v15654/EN.Certificate.RowMoves326337.m746 v15757/EN.Certificate.\
      RowMoves326337.m758;v15665/EN.Certificate.RowMoves326337.m746 v15768/EN.Certificate.RowM\
      oves326337.m757;v03412/EN.Certificate.RowMoves326337.m46;v03446/EN.Certificate.RowMoves3\
      26337.m46;v03396/EN.Certificate.RowMoves326337.m45;v03425/EN.Certificate.RowMoves326337.\
      m46"

/-- The block column at an offset from column 000 in row 110. -/
noncomputable def Row110From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 110 from column 000. -/
def Row110From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 110) (Row110From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row110From000Witnesses[j.val]?.getD []) (Row110From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 110 from column 000. -/
abbrev Row110From000Claim (j : Fin 116) : Prop := Row110From000Test j = true

theorem Row110From000Tail : ∀ j : Fin 6, Row110From000Claim (indexAfter (n := 116) 110 j) := by
  exact RowCheck326337.sound (fun j : Fin 6 => Row110From000Test (indexAfter (n := 116) 110 j))
    (by checked_rfl)

theorem Row110From000Check : ∀ j : Fin 116, 110 ≤ j.val + 0 → Row110From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 110) Row110From000Tail j hupper


theorem Row110From000OK (j : Fin 116) (hupper : 110 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 110).val] = some F ∧
      decodeFlag root block.flags[(Row110From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row110From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row110From000Check j hupper)



/-- The pattern keys and flag relabelings for row 111 starting at column 000. -/
noncomputable def Row111From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;;;;;;;;;v15685 v15786;v03428;v03495;v03425;v03483"

/-- The serialization and relabeling witnesses for row 111 from column 000. -/
noncomputable def Row111From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;;;;;;;;;v15685/EN.Certificate.RowMoves326337.m746 v15786/EN.Certificate\
      .RowMoves326337.m758;v03428/EN.Certificate.RowMoves326337.m43;v03495/EN.Certificate.RowM\
      oves326337.m46;v03425/EN.Certificate.RowMoves326337.m45;v03483/EN.Certificate.RowMoves32\
      6337.m45"

/-- The block column at an offset from column 000 in row 111. -/
noncomputable def Row111From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 111 from column 000. -/
def Row111From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 111) (Row111From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row111From000Witnesses[j.val]?.getD []) (Row111From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 111 from column 000. -/
abbrev Row111From000Claim (j : Fin 116) : Prop := Row111From000Test j = true

theorem Row111From000Tail : ∀ j : Fin 5, Row111From000Claim (indexAfter (n := 116) 111 j) := by
  exact RowCheck326337.sound (fun j : Fin 5 => Row111From000Test (indexAfter (n := 116) 111 j))
    (by checked_rfl)

theorem Row111From000Check : ∀ j : Fin 116, 111 ≤ j.val + 0 → Row111From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 111) Row111From000Tail j hupper


theorem Row111From000OK (j : Fin 116) (hupper : 111 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 111).val] = some F ∧
      decodeFlag root block.flags[(Row111From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row111From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row111From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows104From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows112From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 112 starting at column 000. -/
noncomputable def Row112From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;;;;;;;;;;v00279;v00373;v00308;v00338"

/-- The serialization and relabeling witnesses for row 112 from column 000. -/
noncomputable def Row112From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;;;;;;;;;;v00279/EN.Certificate.RowMoves326337.m0;v00373/EN.Certificate.\
      RowMoves326337.m0;v00308/EN.Certificate.RowMoves326337.m1;v00338/EN.Certificate.RowMoves\
      326337.m0"

/-- The block column at an offset from column 000 in row 112. -/
noncomputable def Row112From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 112 from column 000. -/
def Row112From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 112) (Row112From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row112From000Witnesses[j.val]?.getD []) (Row112From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 112 from column 000. -/
abbrev Row112From000Claim (j : Fin 116) : Prop := Row112From000Test j = true

theorem Row112From000Tail : ∀ j : Fin 4, Row112From000Claim (indexAfter (n := 116) 112 j) := by
  exact RowCheck326337.sound (fun j : Fin 4 => Row112From000Test (indexAfter (n := 116) 112 j))
    (by checked_rfl)

theorem Row112From000Check : ∀ j : Fin 116, 112 ≤ j.val + 0 → Row112From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 112) Row112From000Tail j hupper


theorem Row112From000OK (j : Fin 116) (hupper : 112 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 112).val] = some F ∧
      decodeFlag root block.flags[(Row112From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row112From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row112From000Check j hupper)



/-- The pattern keys and flag relabelings for row 113 starting at column 000. -/
noncomputable def Row113From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;;;;;;;;;;;v00450;v00367;v00426"

/-- The serialization and relabeling witnesses for row 113 from column 000. -/
noncomputable def Row113From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;;;;;;;;;;;v00450/EN.Certificate.RowMoves326337.m1;v00367/EN.Certificate\
      .RowMoves326337.m1;v00426/EN.Certificate.RowMoves326337.m1"

/-- The block column at an offset from column 000 in row 113. -/
noncomputable def Row113From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 113 from column 000. -/
def Row113From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 113) (Row113From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row113From000Witnesses[j.val]?.getD []) (Row113From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 113 from column 000. -/
abbrev Row113From000Claim (j : Fin 116) : Prop := Row113From000Test j = true

theorem Row113From000Tail : ∀ j : Fin 3, Row113From000Claim (indexAfter (n := 116) 113 j) := by
  exact RowCheck326337.sound (fun j : Fin 3 => Row113From000Test (indexAfter (n := 116) 113 j))
    (by checked_rfl)

theorem Row113From000Check : ∀ j : Fin 116, 113 ≤ j.val + 0 → Row113From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 113) Row113From000Tail j hupper


theorem Row113From000OK (j : Fin 116) (hupper : 113 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 113).val] = some F ∧
      decodeFlag root block.flags[(Row113From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row113From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row113From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows112From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block327.Rows112From000

open EN.Certificate.ReplayGluingRows.Block327



/-- The pattern keys and flag relabelings for row 114 starting at column 000. -/
noncomputable def Row114From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;;;;;;;;;;;;v00273;v00332"

/-- The serialization and relabeling witnesses for row 114 from column 000. -/
noncomputable def Row114From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;;;;;;;;;;;;v00273/EN.Certificate.RowMoves326337.m1;v00332/EN.Certificat\
      e.RowMoves326337.m1"

/-- The block column at an offset from column 000 in row 114. -/
noncomputable def Row114From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 114 from column 000. -/
def Row114From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 114) (Row114From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row114From000Witnesses[j.val]?.getD []) (Row114From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 114 from column 000. -/
abbrev Row114From000Claim (j : Fin 116) : Prop := Row114From000Test j = true

theorem Row114From000Tail : ∀ j : Fin 2, Row114From000Claim (indexAfter (n := 116) 114 j) := by
  exact RowCheck326337.sound (fun j : Fin 2 => Row114From000Test (indexAfter (n := 116) 114 j))
    (by checked_rfl)

theorem Row114From000Check : ∀ j : Fin 116, 114 ≤ j.val + 0 → Row114From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 114) Row114From000Tail j hupper


theorem Row114From000OK (j : Fin 116) (hupper : 114 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 114).val] = some F ∧
      decodeFlag root block.flags[(Row114From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row114From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row114From000Check j hupper)



/-- The pattern keys and flag relabelings for row 115 starting at column 000. -/
noncomputable def Row115From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;;;;;;;;;;;;;v00402"

/-- The serialization and relabeling witnesses for row 115 from column 000. -/
noncomputable def Row115From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;\
      \x3b;;;;;;;;;;;;;;;;;;;;;;;;;v00402/EN.Certificate.RowMoves326337.m1"

/-- The block column at an offset from column 000 in row 115. -/
noncomputable def Row115From000Column (j : Fin 116) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 115 from column 000. -/
def Row115From000Test (j : Fin 116) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 115) (Row115From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row115From000Witnesses[j.val]?.getD []) (Row115From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 115 from column 000. -/
abbrev Row115From000Claim (j : Fin 116) : Prop := Row115From000Test j = true

theorem Row115From000Tail : ∀ j : Fin 1, Row115From000Claim (indexAfter (n := 116) 115 j) := by
  exact RowCheck326337.sound (fun j : Fin 1 => Row115From000Test (indexAfter (n := 116) 115 j))
    (by checked_rfl)

theorem Row115From000Check : ∀ j : Fin 116, 115 ≤ j.val + 0 → Row115From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 115) Row115From000Tail j hupper


theorem Row115From000OK (j : Fin 116) (hupper : 115 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 115).val] = some F ∧
      decodeFlag root block.flags[(Row115From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row115From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row115From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block327.Rows112From000
end
end
end
