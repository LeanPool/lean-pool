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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P024
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P026
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block309.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock310.B0004 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block310.Rows048From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 048 starting at column 000. -/
noncomputable def Row048From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03900 v06053;v01070;v03919 v06014;v0390\
      7 v06039;v05091 v08559;v05070 v08619;v05105 v08633;v05098 v08585;v05077 v08605;v04232 v0\
      6286;v04213 v06384;v04242 v06321;v04236 v06244;v04219 v06349;v05844 v08750;v05825 v08890\
      \x3bv05861 v08855;v05854 v08792;v05848 v08701;v05831 v08827;v05445 v09569;v05412 v09536;\
      v05431 v09562;v05438 v09550;v05418 v09515;v08258 v09998;v08232 v09984;v08251 v09879;v082\
      72 v10005;v08265 v09921;v08237 v09830;v06286 v09722;v06258 v09709;v06279 v09728;v06272 v\
      09655;v06293 v09681;v06216 v09641;v08750 v10194;v08715 v10181;v08736 v10127;v08757 v1020\
      0;v08729 v10101;v08743 v10153;v08666 v10087;v01043;v01003;v01058"

/-- The serialization and relabeling witnesses for row 048 from column 000. -/
noncomputable def Row048From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03900/m10682 v06053/m10711;v01070/m10288;v039\
    19/m10682 v06014/m10711;v03907/m10683 v06039/m10712;v05091/m10684 v08559/m10713;v05070/m10684 \
    v08619/m10713;v05105/m10684 v08633/m10713;v05098/m10684 v08585/m10713;v05077/m10684 v08605/m10\
    713;v04232/m10685 v06286/m10715;v04213/m10726 v06384/m10715;v04242/m10726 v06321/m10715;v04236\
    /m10686 v06244/m10715;v04219/m10687 v06349/m10715;v05844/m10688 v08750/m10716;v05825/m10728 v0\
    8890/m10716;v05861/m10728 v08855/m10716;v05854/m10728 v08792/m10716;v05848/m10689 v08701/m1071\
    6;v05831/m10690 v08827/m10716;v05445/m10691 v09569/m10718;v05412/m10691 v09536/m10718;v05431/m\
    10691 v09562/m10718;v05438/m10691 v09550/m10718;v05418/m10692 v09515/m10718;v08258/m10693 v099\
    98/m10719;v08232/m10693 v09984/m10719;v08251/m10693 v09879/m10719;v08272/m10693 v10005/m10719;\
    v08265/m10693 v09921/m10719;v08237/m10694 v09830/m10719;v06286/m10695 v09722/m10720;v06258/m10\
    695 v09709/m10721;v06279/m10695 v09728/m10721;v06272/m10695 v09655/m10720;v06293/m10695 v09681\
    /m10721;v06216/m10695 v09641/m10721;v08750/m10696 v10194/m10722;v08715/m10696 v10181/m10723;v0\
    8736/m10696 v10127/m10723;v08757/m10696 v10200/m10723;v08729/m10696 v10101/m10722;v08743/m1069\
    6 v10153/m10723;v08666/m10696 v10087/m10723;v01043/m10287;v01003/m10288;v01058/m10288"

/-- The block column at an offset from column 000 in row 048. -/
noncomputable def Row048From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 048 from column 000. -/
def Row048From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 48) (Row048From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row048From000Witnesses[j.val]?.getD []) (Row048From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 048 from column 000. -/
abbrev Row048From000Claim (j : Fin 95) : Prop := Row048From000Test j = true

theorem Row048From000Tail : ∀ j : Fin 47, Row048From000Claim (indexAfter (n := 95) 48 j) := by
  exact RowCheck000325.sound (fun j : Fin 47 => Row048From000Test (indexAfter (n := 95) 48 j))
    (by checked_rfl)

theorem Row048From000Check : ∀ j : Fin 95, 48 ≤ j.val + 0 → Row048From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 48) Row048From000Tail j hupper


theorem Row048From000OK (j : Fin 95) (hupper : 48 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 48).val] = some F ∧
      decodeFlag root block.flags[(Row048From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row048From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row048From000Check j hupper)



/-- The pattern keys and flag relabelings for row 049 starting at column 000. -/
noncomputable def Row049From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00230;v01086;v01104;v01857;v01930;v0192\
      9;v01910;v01947;v01322;v01401;v01381;v01321;v01400;v02077;v02193;v02173;v02157;v02073;v0\
      2189;v02532;v02549;v02522;v02534;v02547;v02712;v02767;v02615;v02780;v02707;v02762;v02649\
      \x3bv02759;v02725;v02594;v02744;v02683;v03042;v03082;v02914;v03063;v02890;v03011;v02987;\
      v00193;v00259;v00228"

/-- The serialization and relabeling witnesses for row 049 from column 000. -/
noncomputable def Row049From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00230/m10074;v01086/m10287;v01104/m1028\
      7;v01857/m10112;v01930/m10111;v01929/m10112;v01910/m10112;v01947/m10112;v01322/m10113;v0\
      1401/m10113;v01381/m10114;v01321/m10114;v01400/m10114;v02077/m10115;v02193/m10115;v02173\
      /m10116;v02157/m10116;v02073/m10116;v02189/m10116;v02532/m10121;v02549/m10120;v02522/m10\
      123;v02534/m10120;v02547/m10123;v02712/m10124;v02767/m10124;v02615/m10125;v02780/m10125;\
      v02707/m10125;v02762/m10125;v02649/m10127;v02759/m10127;v02725/m10127;v02594/m10127;v027\
      44/m10127;v02683/m10126;v03042/m10129;v03082/m10129;v02914/m10128;v03063/m10129;v02890/m\
      10129;v03011/m10128;v02987/m10129;v00193/m10074;v00259/m10074;v00228/m10074"

/-- The block column at an offset from column 000 in row 049. -/
noncomputable def Row049From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 049 from column 000. -/
def Row049From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 49) (Row049From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row049From000Witnesses[j.val]?.getD []) (Row049From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 049 from column 000. -/
abbrev Row049From000Claim (j : Fin 95) : Prop := Row049From000Test j = true

theorem Row049From000Tail : ∀ j : Fin 46, Row049From000Claim (indexAfter (n := 95) 49 j) := by
  exact RowCheck000325.sound (fun j : Fin 46 => Row049From000Test (indexAfter (n := 95) 49 j))
    (by checked_rfl)

theorem Row049From000Check : ∀ j : Fin 95, 49 ≤ j.val + 0 → Row049From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 49) Row049From000Tail j hupper


theorem Row049From000OK (j : Fin 95) (hupper : 49 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 49).val] = some F ∧
      decodeFlag root block.flags[(Row049From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row049From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row049From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block310.Rows048From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 050 starting at column 000. -/
noncomputable def Row050From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03964 v06001;v03946 v06007;v05182 v08547;v0\
    5098 v08585;v05203 v08585;v05196 v08573;v05133 v08579;v04226 v06265;v04242 v06321;v04248 v0630\
    0;v04225 v06223;v04241 v06307;v05838 v08722;v05854 v08792;v05877 v08778;v05867 v08764;v05837 v\
    08673;v05853 v08771;v05473 v09609;v05431 v09562;v05468 v09602;v05474 v09570;v05430 v09529;v083\
    30 v10040;v08272 v10005;v08311 v09900;v08335 v10047;v08328 v09942;v08270 v09851;v06370 v09716;\
    v06279 v09728;v06363 v09735;v06342 v09648;v06377 v09702;v06237 v09662;v08897 v10188;v08757 v10\
    200;v08862 v10134;v08904 v10207;v08834 v10094;v08883 v10174;v08708 v10108;v01024;v01058;v01079"

/-- The serialization and relabeling witnesses for row 050 from column 000. -/
noncomputable def Row050From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03964/m10682 v06001/m10711;v03946/m10683 v0\
    6007/m10712;v05182/m10684 v08547/m10713;v05098/m10684 v08585/m10713;v05203/m10684 v08585/m1071\
    4;v05196/m10684 v08573/m10713;v05133/m10684 v08579/m10713;v04226/m10685 v06265/m10715;v04242/m\
    10726 v06321/m10715;v04248/m10686 v06300/m10715;v04225/m10686 v06223/m10715;v04241/m10687 v063\
    07/m10715;v05838/m10688 v08722/m10716;v05854/m10728 v08792/m10716;v05877/m10689 v08778/m10716;\
    v05867/m10689 v08764/m10716;v05837/m10689 v08673/m10716;v05853/m10690 v08771/m10716;v05473/m10\
    692 v09609/m10718;v05431/m10691 v09562/m10718;v05468/m10692 v09602/m10718;v05474/m10691 v09570\
    /m10717;v05430/m10692 v09529/m10718;v08330/m10693 v10040/m10719;v08272/m10693 v10005/m10719;v0\
    8311/m10694 v09900/m10719;v08335/m10694 v10047/m10719;v08328/m10694 v09942/m10719;v08270/m1069\
    4 v09851/m10719;v06370/m10695 v09716/m10720;v06279/m10695 v09728/m10721;v06363/m10695 v09735/m\
    10720;v06342/m10695 v09648/m10720;v06377/m10695 v09702/m10721;v06237/m10695 v09662/m10721;v088\
    97/m10696 v10188/m10722;v08757/m10696 v10200/m10723;v08862/m10696 v10134/m10722;v08904/m10696 \
    v10207/m10722;v08834/m10696 v10094/m10722;v08883/m10696 v10174/m10723;v08708/m10696 v10108/m10\
    723;v01024/m10287;v01058/m10288;v01079/m10287"

/-- The block column at an offset from column 000 in row 050. -/
noncomputable def Row050From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 050 from column 000. -/
def Row050From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 50) (Row050From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row050From000Witnesses[j.val]?.getD []) (Row050From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 050 from column 000. -/
abbrev Row050From000Claim (j : Fin 95) : Prop := Row050From000Test j = true

theorem Row050From000Tail : ∀ j : Fin 45, Row050From000Claim (indexAfter (n := 95) 50 j) := by
  exact RowCheck000325.sound (fun j : Fin 45 => Row050From000Test (indexAfter (n := 95) 50 j))
    (by checked_rfl)

theorem Row050From000Check : ∀ j : Fin 95, 50 ≤ j.val + 0 → Row050From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 50) Row050From000Tail j hupper


theorem Row050From000OK (j : Fin 95) (hupper : 50 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 50).val] = some F ∧
      decodeFlag root block.flags[(Row050From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row050From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row050From000Check j hupper)



/-- The pattern keys and flag relabelings for row 051 starting at column 000. -/
noncomputable def Row051From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03932 v06033;v05154 v08566;v05084 v08\
      626;v05168 v08639;v05161 v08592;v05119 v08612;v04242 v06279;v04226 v06370;v04253 v06314;\
      v04241 v06237;v04225 v06342;v05854 v08757;v05838 v08897;v05877 v08862;v05872 v08799;v058\
      53 v08708;v05837 v08834;v05461 v09595;v05424 v09543;v05456 v09588;v05462 v09556;v05423 v\
      09522;v08289 v10019;v08244 v09991;v08282 v09886;v08294 v10026;v08287 v09928;v08242 v0983\
      7;v06321 v09728;v06265 v09716;v06314 v09741;v06307 v09662;v06328 v09688;v06223 v09648;v0\
      8792 v10200;v08722 v10188;v08778 v10134;v08799 v10213;v08771 v10108;v08785 v10160;v0867\
      3 v10094;v01058;v01024;v01098"

/-- The serialization and relabeling witnesses for row 051 from column 000. -/
noncomputable def Row051From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03932/m10682 v06033/m10711;v05154/m10\
      684 v08566/m10713;v05084/m10684 v08626/m10713;v05168/m10684 v08639/m10714;v05161/m10684 \
      v08592/m10713;v05119/m10684 v08612/m10713;v04242/m10685 v06279/m10715;v04226/m10726 v063\
      70/m10715;v04253/m10686 v06314/m10715;v04241/m10686 v06237/m10715;v04225/m10687 v06342/m\
      10715;v05854/m10688 v08757/m10716;v05838/m10728 v08897/m10716;v05877/m10690 v08862/m1071\
      6;v05872/m10689 v08799/m10716;v05853/m10689 v08708/m10716;v05837/m10690 v08834/m10716;v0\
      5461/m10692 v09595/m10718;v05424/m10691 v09543/m10718;v05456/m10692 v09588/m10718;v05462\
      /m10691 v09556/m10717;v05423/m10692 v09522/m10718;v08289/m10693 v10019/m10719;v08244/m10\
      693 v09991/m10719;v08282/m10694 v09886/m10719;v08294/m10694 v10026/m10719;v08287/m10694 \
      v09928/m10719;v08242/m10694 v09837/m10719;v06321/m10695 v09728/m10720;v06265/m10695 v097\
      16/m10721;v06314/m10695 v09741/m10720;v06307/m10695 v09662/m10720;v06328/m10695 v09688/m\
      10721;v06223/m10695 v09648/m10721;v08792/m10696 v10200/m10722;v08722/m10696 v10188/m1072\
      3;v08778/m10696 v10134/m10723;v08799/m10696 v10213/m10722;v08771/m10696 v10108/m10722;v0\
      8785/m10696 v10160/m10723;v08673/m10696 v10094/m10723;v01058/m10287;v01024/m10288;v01098\
      /m10287"

/-- The block column at an offset from column 000 in row 051. -/
noncomputable def Row051From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 051 from column 000. -/
def Row051From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 51) (Row051From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row051From000Witnesses[j.val]?.getD []) (Row051From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 051 from column 000. -/
abbrev Row051From000Claim (j : Fin 95) : Prop := Row051From000Test j = true

theorem Row051From000Tail : ∀ j : Fin 44, Row051From000Claim (indexAfter (n := 95) 51 j) := by
  exact RowCheck000325.sound (fun j : Fin 44 => Row051From000Test (indexAfter (n := 95) 51 j))
    (by checked_rfl)

theorem Row051From000Check : ∀ j : Fin 95, 51 ≤ j.val + 0 → Row051From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 51) Row051From000Tail j hupper


theorem Row051From000OK (j : Fin 95) (hupper : 51 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 51).val] = some F ∧
      decodeFlag root block.flags[(Row051From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row051From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row051From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block310.Rows048From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 052 starting at column 000. -/
noncomputable def Row052From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07134 v11946;v07108 v11957;v07141 v11957;\
    v07154 v11951;v07148 v11963;v06211 v09091;v06232 v09114;v06225 v09102;v06218 v09096;v06246 v09\
    121;v08661 v12023;v08682 v12047;v08689 v12040;v08675 v12034;v08668 v12028;v08703 v12054;v0954\
    0 v12801;v09519 v12765;v09573 v12811;v09566 v12805;v09552 v12770;v09910 v13110;v09819 v13074;v\
    09868 v13046;v09945 v13120;v09938 v13114;v09924 v13079;v12547 v12963;v12527 v12976;v12552 v129\
    69;v12524 v12852;v12562 v12938;v12558 v12898;v12677 v13322;v12606 v13335;v12656 v13211;v12709 \
    v13328;v12618 v13167;v12702 v13297;v12688 v13257;v01839;v01874;v01855"

/-- The serialization and relabeling witnesses for row 052 from column 000. -/
noncomputable def Row052From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07134/m10724 v11946/m10739;v07108/m10724 \
    v11957/m10739;v07141/m10725 v11957/m10742;v07154/m10724 v11951/m10739;v07148/m10725 v11963/m10\
    740;v06211/m10727 v09091/m10744;v06232/m10727 v09114/m10744;v06225/m10727 v09102/m10744;v06218\
    /m10727 v09096/m10746;v06246/m10727 v09121/m10744;v08661/m10729 v12023/m10748;v08682/m10729 v1\
    2047/m10748;v08689/m10729 v12040/m10748;v08675/m10729 v12034/m10748;v08668/m10729 v12028/m1075\
    0;v08703/m10729 v12054/m10748;v09540/m10730 v12801/m10752;v09519/m10730 v12765/m10752;v09573/m\
    10730 v12811/m10752;v09566/m10730 v12805/m10754;v09552/m10731 v12770/m10754;v09910/m10732 v131\
    10/m10755;v09819/m10732 v13074/m10755;v09868/m10732 v13046/m10755;v09945/m10732 v13120/m10755;\
    v09938/m10732 v13114/m10757;v09924/m10732 v13079/m10757;v12547/m10736 v12963/m10758;v12527/m10\
    733 v12976/m10758;v12552/m10736 v12969/m10758;v12524/m10736 v12852/m10758;v12562/m10736 v12938\
    /m10758;v12558/m10736 v12898/m10758;v12677/m10737 v13322/m10760;v12606/m10737 v13335/m10760;v1\
    2656/m10737 v13211/m10760;v12709/m10737 v13328/m10760;v12618/m10738 v13167/m10760;v12702/m1073\
    7 v13297/m10760;v12688/m10738 v13257/m10760;v01839/m10111;v01874/m10111;v01855/m10111"

/-- The block column at an offset from column 000 in row 052. -/
noncomputable def Row052From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 052 from column 000. -/
def Row052From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 52) (Row052From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row052From000Witnesses[j.val]?.getD []) (Row052From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 052 from column 000. -/
abbrev Row052From000Claim (j : Fin 95) : Prop := Row052From000Test j = true

theorem Row052From000Tail : ∀ j : Fin 43, Row052From000Claim (indexAfter (n := 95) 52 j) := by
  exact RowCheck000325.sound (fun j : Fin 43 => Row052From000Test (indexAfter (n := 95) 52 j))
    (by checked_rfl)

theorem Row052From000Check : ∀ j : Fin 95, 52 ≤ j.val + 0 → Row052From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 52) Row052From000Tail j hupper


theorem Row052From000OK (j : Fin 95) (hupper : 52 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 52).val] = some F ∧
      decodeFlag root block.flags[(Row052From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row052From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row052From000Check j hupper)



/-- The pattern keys and flag relabelings for row 053 starting at column 000. -/
noncomputable def Row053From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07102 v11986;v07115 v11992;v07128 v\
      11974;v07122 v11999;v06232 v09114;v06337 v09157;v06309 v09138;v06274 v09120;v06351 v0916\
      3;v08682 v12047;v08808 v12106;v08815 v12094;v08773 v12077;v08731 v12053;v08829 v12118;v0\
      9519 v12765;v09512 v12752;v09532 v12779;v09533 v12772;v09518 v12784;v09819 v13074;v0980\
      5 v13061;v09812 v13040;v09854 v13088;v09847 v13081;v09833 v13093;v12527 v12976;v12520 v1\
      3008;v12543 v12995;v12537 v12865;v12544 v12951;v12526 v12912;v12606 v13335;v12592 v13367\
      \x3bv12599 v13224;v12645 v13354;v12631 v13180;v12638 v13310;v12620 v13271;v01874;v01964;\
      v01927"

/-- The serialization and relabeling witnesses for row 053 from column 000. -/
noncomputable def Row053From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07102/m10724 v11986/m10739;v07115/m1072\
    5 v11992/m10740;v07128/m10724 v11974/m10739;v07122/m10725 v11999/m10740;v06232/m10727 v09114/m\
    10744;v06337/m10727 v09157/m10744;v06309/m10727 v09138/m10744;v06274/m10727 v09120/m10746;v063\
    51/m10727 v09163/m10746;v08682/m10729 v12047/m10748;v08808/m10729 v12106/m10748;v08815/m10729 \
    v12094/m10748;v08773/m10729 v12077/m10748;v08731/m10729 v12053/m10750;v08829/m10729 v12118/m10\
    750;v09519/m10730 v12765/m10752;v09512/m10731 v12752/m10752;v09532/m10731 v12779/m10752;v09533\
    /m10730 v12772/m10752;v09518/m10731 v12784/m10754;v09819/m10732 v13074/m10755;v09805/m10732 v1\
    3061/m10755;v09812/m10732 v13040/m10755;v09854/m10732 v13088/m10755;v09847/m10732 v13081/m1075\
    5;v09833/m10732 v13093/m10757;v12527/m10733 v12976/m10758;v12520/m10734 v13008/m10758;v12543/m\
    10734 v12995/m10758;v12537/m10736 v12865/m10758;v12544/m10733 v12951/m10758;v12526/m10734 v129\
    12/m10758;v12606/m10737 v13335/m10760;v12592/m10737 v13367/m10760;v12599/m10737 v13224/m10760;\
    v12645/m10737 v13354/m10760;v12631/m10738 v13180/m10760;v12638/m10737 v13310/m10760;v12620/m10\
    737 v13271/m10760;v01874/m10111;v01964/m10111;v01927/m10111"

/-- The block column at an offset from column 000 in row 053. -/
noncomputable def Row053From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 053 from column 000. -/
def Row053From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 53) (Row053From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row053From000Witnesses[j.val]?.getD []) (Row053From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 053 from column 000. -/
abbrev Row053From000Claim (j : Fin 95) : Prop := Row053From000Test j = true

theorem Row053From000Tail : ∀ j : Fin 42, Row053From000Claim (indexAfter (n := 95) 53 j) := by
  exact RowCheck000325.sound (fun j : Fin 42 => Row053From000Test (indexAfter (n := 95) 53 j))
    (by checked_rfl)

theorem Row053From000Check : ∀ j : Fin 95, 53 ≤ j.val + 0 → Row053From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 53) Row053From000Tail j hupper


theorem Row053From000OK (j : Fin 95) (hupper : 53 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 53).val] = some F ∧
      decodeFlag root block.flags[(Row053From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row053From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row053From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block310.Rows048From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 054 starting at column 000. -/
noncomputable def Row054From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07167 v11992;v07188 v11974;v07181 v1200\
    5;v06253 v09114;v06358 v09170;v06330 v09138;v06295 v09120;v06393 v09175;v08696 v12047;v08822 v\
    12112;v08850 v12094;v08787 v12077;v08745 v12053;v08878 v12123;v09547 v12765;v09526 v12758;v095\
    99 v12779;v09592 v12772;v09558 v12788;v09917 v13074;v09826 v13067;v09875 v13040;v09980 v13088;\
    v09973 v13081;v09959 v13097;v12555 v12976;v12534 v13014;v12584 v12995;v12542 v12865;v12581 v12\
    951;v12564 v12919;v12684 v13335;v12613 v13373;v12663 v13224;v12734 v13354;v12636 v13180;v1272\
    7 v13310;v12700 v13278;v01874;v01982;v01927"

/-- The serialization and relabeling witnesses for row 054 from column 000. -/
noncomputable def Row054From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07167/m10724 v11992/m10743;v07188/m1072\
    4 v11974/m10741;v07181/m10724 v12005/m10741;v06253/m10727 v09114/m10745;v06358/m10727 v09170/m\
    10744;v06330/m10727 v09138/m10745;v06295/m10727 v09120/m10747;v06393/m10727 v09175/m10746;v086\
    96/m10729 v12047/m10749;v08822/m10729 v12112/m10748;v08850/m10729 v12094/m10749;v08787/m10729 \
    v12077/m10749;v08745/m10729 v12053/m10751;v08878/m10729 v12123/m10750;v09547/m10730 v12765/m10\
    753;v09526/m10730 v12758/m10752;v09599/m10730 v12779/m10753;v09592/m10730 v12772/m10753;v09558\
    /m10731 v12788/m10754;v09917/m10732 v13074/m10756;v09826/m10732 v13067/m10755;v09875/m10732 v1\
    3040/m10756;v09980/m10732 v13088/m10756;v09973/m10732 v13081/m10756;v09959/m10732 v13097/m1075\
    7;v12555/m10733 v12976/m10759;v12534/m10733 v13014/m10758;v12584/m10736 v12995/m10759;v12542/m\
    10735 v12865/m10759;v12581/m10735 v12951/m10759;v12564/m10734 v12919/m10758;v12684/m10737 v133\
    35/m10761;v12613/m10737 v13373/m10760;v12663/m10737 v13224/m10761;v12734/m10737 v13354/m10761;\
    v12636/m10738 v13180/m10761;v12727/m10738 v13310/m10761;v12700/m10738 v13278/m10760;v01874/m10\
    112;v01982/m10111;v01927/m10112"

/-- The block column at an offset from column 000 in row 054. -/
noncomputable def Row054From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 054 from column 000. -/
def Row054From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 54) (Row054From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row054From000Witnesses[j.val]?.getD []) (Row054From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 054 from column 000. -/
abbrev Row054From000Claim (j : Fin 95) : Prop := Row054From000Test j = true

theorem Row054From000Tail : ∀ j : Fin 41, Row054From000Claim (indexAfter (n := 95) 54 j) := by
  exact RowCheck000325.sound (fun j : Fin 41 => Row054From000Test (indexAfter (n := 95) 54 j))
    (by checked_rfl)

theorem Row054From000Check : ∀ j : Fin 95, 54 ≤ j.val + 0 → Row054From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 54) Row054From000Tail j hupper


theorem Row054From000OK (j : Fin 95) (hupper : 54 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 54).val] = some F ∧
      decodeFlag root block.flags[(Row054From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row054From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row054From000Check j hupper)



/-- The pattern keys and flag relabelings for row 055 starting at column 000. -/
noncomputable def Row055From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07214 v11968;v07208 v11980;v0622\
      5 v09102;v06309 v09138;v06302 v09127;v06267 v09101;v06323 v09137;v08675 v12034;v08773 v1\
      2077;v08780 v12070;v08766 v12065;v08724 v12033;v08794 v12076;v09573 v12811;v09532 v12779\
      \x3bv09605 v12821;v09611 v12809;v09565 v12777;v09945 v13120;v09854 v13088;v09903 v13050;\
      v10050 v13130;v10043 v13118;v10008 v13086;v12552 v12969;v12543 v12995;v12569 v12988;v125\
      31 v12858;v12576 v12944;v12563 v12905;v12709 v13328;v12645 v13354;v12668 v13217;v12739 v\
      13347;v12625 v13173;v12721 v13303;v12693 v13264;v01855;v01927;v01908"

/-- The serialization and relabeling witnesses for row 055 from column 000. -/
noncomputable def Row055From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07214/m10724 v11968/m10739;v07208/m107\
    25 v11980/m10740;v06225/m10727 v09102/m10744;v06309/m10727 v09138/m10744;v06302/m10727 v09127/\
    m10746;v06267/m10727 v09101/m10746;v06323/m10727 v09137/m10746;v08675/m10729 v12034/m10748;v08\
    773/m10729 v12077/m10748;v08780/m10729 v12070/m10750;v08766/m10729 v12065/m10750;v08724/m1072\
    9 v12033/m10750;v08794/m10729 v12076/m10750;v09573/m10730 v12811/m10752;v09532/m10731 v12779/m\
    10752;v09605/m10731 v12821/m10754;v09611/m10731 v12809/m10754;v09565/m10731 v12777/m10754;v099\
    45/m10732 v13120/m10755;v09854/m10732 v13088/m10755;v09903/m10732 v13050/m10757;v10050/m10732 \
    v13130/m10757;v10043/m10732 v13118/m10757;v10008/m10732 v13086/m10757;v12552/m10736 v12969/m10\
    758;v12543/m10734 v12995/m10758;v12569/m10736 v12988/m10758;v12531/m10736 v12858/m10758;v12576\
    /m10736 v12944/m10758;v12563/m10735 v12905/m10758;v12709/m10737 v13328/m10760;v12645/m10737 v1\
    3354/m10760;v12668/m10738 v13217/m10760;v12739/m10738 v13347/m10760;v12625/m10738 v13173/m1076\
    0;v12721/m10738 v13303/m10760;v12693/m10738 v13264/m10760;v01855/m10111;v01927/m10111;v01908/m\
    10111"

/-- The block column at an offset from column 000 in row 055. -/
noncomputable def Row055From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 055 from column 000. -/
def Row055From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 55) (Row055From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row055From000Witnesses[j.val]?.getD []) (Row055From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 055 from column 000. -/
abbrev Row055From000Claim (j : Fin 95) : Prop := Row055From000Test j = true

theorem Row055From000Tail : ∀ j : Fin 40, Row055From000Claim (indexAfter (n := 95) 55 j) := by
  exact RowCheck000325.sound (fun j : Fin 40 => Row055From000Test (indexAfter (n := 95) 55 j))
    (by checked_rfl)

theorem Row055From000Check : ∀ j : Fin 95, 55 ≤ j.val + 0 → Row055From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 55) Row055From000Tail j hupper


theorem Row055From000OK (j : Fin 95) (hupper : 55 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 55).val] = some F ∧
      decodeFlag root block.flags[(Row055From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row055From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row055From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block310.Rows056From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 056 starting at column 000. -/
noncomputable def Row056From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07201 v12017;v06239 v09108;v06344 v09\
    150;v06316 v09132;v06281 v09107;v06372 v09149;v08710 v12060;v08836 v12130;v08864 v12099;v0880\
    1 v12082;v08759 v12059;v08899 v12129;v09559 v12817;v09525 v12795;v09591 v12825;v09598 v12815;v\
    09546 v12793;v09931 v13126;v09840 v13104;v09889 v13054;v10029 v13134;v10022 v13124;v09994 v131\
    02;v12565 v12982;v12533 v13021;v12580 v13001;v12541 v12871;v12585 v12957;v12554 v12926;v12695 \
    v13341;v12627 v13380;v12670 v13230;v12745 v13360;v12643 v13186;v12732 v13316;v12707 v13285;v01\
    892;v02001;v01945"

/-- The serialization and relabeling witnesses for row 056 from column 000. -/
noncomputable def Row056From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07201/m10724 v12017/m10739;v06239/m10\
    727 v09108/m10744;v06344/m10727 v09150/m10744;v06316/m10727 v09132/m10746;v06281/m10727 v09107\
    /m10746;v06372/m10727 v09149/m10746;v08710/m10729 v12060/m10748;v08836/m10729 v12130/m10748;v0\
    8864/m10729 v12099/m10750;v08801/m10729 v12082/m10750;v08759/m10729 v12059/m10750;v08899/m1072\
    9 v12129/m10750;v09559/m10730 v12817/m10752;v09525/m10731 v12795/m10752;v09591/m10731 v12825/m\
    10754;v09598/m10731 v12815/m10754;v09546/m10731 v12793/m10754;v09931/m10732 v13126/m10755;v098\
    40/m10732 v13104/m10755;v09889/m10732 v13054/m10757;v10029/m10732 v13134/m10757;v10022/m10732 \
    v13124/m10757;v09994/m10732 v13102/m10757;v12565/m10733 v12982/m10758;v12533/m10734 v13021/m10\
    758;v12580/m10736 v13001/m10758;v12541/m10736 v12871/m10758;v12585/m10735 v12957/m10758;v12554\
    /m10734 v12926/m10758;v12695/m10737 v13341/m10760;v12627/m10737 v13380/m10760;v12670/m10737 v1\
    3230/m10760;v12745/m10738 v13360/m10760;v12643/m10738 v13186/m10760;v12732/m10738 v13316/m1076\
    0;v12707/m10738 v13285/m10760;v01892/m10111;v02001/m10111;v01945/m10111"

/-- The block column at an offset from column 000 in row 056. -/
noncomputable def Row056From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 056 from column 000. -/
def Row056From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 56) (Row056From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row056From000Witnesses[j.val]?.getD []) (Row056From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 056 from column 000. -/
abbrev Row056From000Claim (j : Fin 95) : Prop := Row056From000Test j = true

theorem Row056From000Tail : ∀ j : Fin 39, Row056From000Claim (indexAfter (n := 95) 56 j) := by
  exact RowCheck000325.sound (fun j : Fin 39 => Row056From000Test (indexAfter (n := 95) 56 j))
    (by checked_rfl)

theorem Row056From000Check : ∀ j : Fin 95, 56 ≤ j.val + 0 → Row056From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 56) Row056From000Tail j hupper


theorem Row056From000OK (j : Fin 95) (hupper : 56 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 56).val] = some F ∧
      decodeFlag root block.flags[(Row056From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row056From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row056From000Check j hupper)



/-- The pattern keys and flag relabelings for row 057 starting at column 000. -/
noncomputable def Row057From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04321 v06712;v04339 v06731;v04333 v0\
    6718;v04327 v06670;v04346 v06724;v06659 v09220;v06686 v09261;v06707 v09247;v06679 v09233;v0666\
    5 v09187;v06693 v09240;v07596 v10309;v07609 v10349;v07572 v10315;v07618 v10335;v07583 v10321;v\
    10278 v11199;v10296 v11219;v10296 v11138;v10284 v11212;v10303 v11179;v10290 v11098;v07783 v105\
    32;v07803 v10574;v07757 v10539;v07725 v10427;v07817 v10560;v07796 v10546;v10477 v11424;v10519 \
    v11444;v10505 v11363;v10491 v11437;v10421 v11284;v10512 v11404;v10498 v11323;v01278;v01336;v01\
    315"

/-- The serialization and relabeling witnesses for row 057 from column 000. -/
noncomputable def Row057From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04321/m10762 v06712/m10787;v04339/m1\
    0762 v06731/m10787;v04333/m10762 v06718/m10787;v04327/m10764 v06670/m10788;v04346/m10763 v0672\
    4/m10788;v06659/m10767 v09220/m10789;v06686/m10767 v09261/m10789;v06707/m10767 v09247/m10789;v\
    06679/m10767 v09233/m10789;v06665/m10768 v09187/m10789;v06693/m10767 v09240/m10789;v07596/m107\
    71 v10309/m10794;v07609/m10771 v10349/m10794;v07572/m10771 v10315/m10795;v07618/m10771 v10335/\
    m10794;v07583/m10772 v10321/m10794;v10278/m10777 v11199/m10798;v10296/m10777 v11219/m10798;v10\
    296/m10778 v11138/m10798;v10284/m10777 v11212/m10798;v10303/m10778 v11179/m10798;v10290/m1077\
    7 v11098/m10798;v07783/m10781 v10532/m10801;v07803/m10781 v10574/m10801;v07757/m10781 v10539/m\
    10801;v07725/m10781 v10427/m10801;v07817/m10781 v10560/m10801;v07796/m10781 v10546/m10801;v104\
    77/m10784 v11424/m10804;v10519/m10784 v11444/m10804;v10505/m10784 v11363/m10804;v10491/m10784 \
    v11437/m10804;v10421/m10784 v11284/m10804;v10512/m10784 v11404/m10804;v10498/m10784 v11323/m10\
    804;v01278/m10113;v01336/m10113;v01315/m10113"

/-- The block column at an offset from column 000 in row 057. -/
noncomputable def Row057From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 057 from column 000. -/
def Row057From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 57) (Row057From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row057From000Witnesses[j.val]?.getD []) (Row057From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 057 from column 000. -/
abbrev Row057From000Claim (j : Fin 95) : Prop := Row057From000Test j = true

theorem Row057From000Tail : ∀ j : Fin 38, Row057From000Claim (indexAfter (n := 95) 57 j) := by
  exact RowCheck000325.sound (fun j : Fin 38 => Row057From000Test (indexAfter (n := 95) 57 j))
    (by checked_rfl)

theorem Row057From000Check : ∀ j : Fin 95, 57 ≤ j.val + 0 → Row057From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 57) Row057From000Tail j hupper


theorem Row057From000OK (j : Fin 95) (hupper : 57 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 57).val] = some F ∧
      decodeFlag root block.flags[(Row057From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row057From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row057From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows056From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block310.Rows056From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 058 starting at column 000. -/
noncomputable def Row058From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04363 v06795;v04357 v06756;v04345 v\
    06698;v04369 v06781;v06686 v09261;v06770 v09348;v06790 v09334;v06751 v09294;v06692 v09213;v067\
    76 v09314;v07609 v10349;v07596 v10400;v07583 v10334;v07618 v10407;v07572 v10367;v10296 v11219;\
    v10376 v11246;v10389 v11159;v10329 v11239;v10395 v11192;v10362 v11111;v07803 v10574;v07843 v10\
    721;v07770 v10616;v07738 v10469;v07856 v10700;v07830 v10651;v10519 v11444;v10708 v11471;v1067\
    3 v11384;v10610 v11464;v10463 v11297;v10694 v11417;v10645 v11336;v01336;v01415;v01394"

/-- The serialization and relabeling witnesses for row 058 from column 000. -/
noncomputable def Row058From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04363/m10762 v06795/m10787;v04357/m\
    10762 v06756/m10787;v04345/m10764 v06698/m10788;v04369/m10764 v06781/m10788;v06686/m10767 v092\
    61/m10789;v06770/m10767 v09348/m10789;v06790/m10767 v09334/m10789;v06751/m10767 v09294/m10789;\
    v06692/m10768 v09213/m10789;v06776/m10768 v09314/m10789;v07609/m10771 v10349/m10794;v07596/m10\
    772 v10400/m10795;v07583/m10771 v10334/m10795;v07618/m10772 v10407/m10795;v07572/m10772 v10367\
    /m10795;v10296/m10777 v11219/m10798;v10376/m10777 v11246/m10798;v10389/m10777 v11159/m10798;v1\
    0329/m10777 v11239/m10798;v10395/m10777 v11192/m10798;v10362/m10777 v11111/m10798;v07803/m1078\
    1 v10574/m10801;v07843/m10781 v10721/m10801;v07770/m10781 v10616/m10801;v07738/m10781 v10469/m\
    10801;v07856/m10781 v10700/m10801;v07830/m10781 v10651/m10801;v10519/m10784 v11444/m10804;v107\
    08/m10784 v11471/m10804;v10673/m10784 v11384/m10804;v10610/m10784 v11464/m10804;v10463/m10784 \
    v11297/m10804;v10694/m10784 v11417/m10804;v10645/m10784 v11336/m10804;v01336/m10113;v01415/m10\
    113;v01394/m10113"

/-- The block column at an offset from column 000 in row 058. -/
noncomputable def Row058From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 058 from column 000. -/
def Row058From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 58) (Row058From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row058From000Witnesses[j.val]?.getD []) (Row058From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 058 from column 000. -/
abbrev Row058From000Claim (j : Fin 95) : Prop := Row058From000Test j = true

theorem Row058From000Tail : ∀ j : Fin 37, Row058From000Claim (indexAfter (n := 95) 58 j) := by
  exact RowCheck000325.sound (fun j : Fin 37 => Row058From000Test (indexAfter (n := 95) 58 j))
    (by checked_rfl)

theorem Row058From000Check : ∀ j : Fin 95, 58 ≤ j.val + 0 → Row058From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 58) Row058From000Tail j hupper


theorem Row058From000OK (j : Fin 95) (hupper : 58 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 58).val] = some F ∧
      decodeFlag root block.flags[(Row058From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row058From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row058From000Check j hupper)



/-- The pattern keys and flag relabelings for row 059 starting at column 000. -/
noncomputable def Row059From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04351 v06743;v04332 v06677;v0\
      4356 v06749;v06679 v09233;v06751 v09294;v06763 v09287;v06744 v09274;v06678 v09193;v0675\
      0 v09280;v07572 v10315;v07583 v10334;v07565 v10308;v07589 v10348;v07578 v10320;v10284 v1\
      1212;v10329 v11239;v10343 v11152;v10310 v11232;v10350 v11185;v10322 v11104;v07757 v10539\
      \x3bv07770 v10616;v07750 v10581;v07718 v10434;v07776 v10602;v07763 v10588;v10491 v11437;\
      v10610 v11464;v10596 v11377;v10582 v11457;v10435 v11290;v10603 v11410;v10589 v11329;v013\
      15;v01394;v01375"

/-- The serialization and relabeling witnesses for row 059 from column 000. -/
noncomputable def Row059From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04351/m10766 v06743/m10787;v0\
      4332/m10766 v06677/m10788;v04356/m10766 v06749/m10788;v06679/m10767 v09233/m10789;v06751\
      /m10767 v09294/m10789;v06763/m10768 v09287/m10789;v06744/m10768 v09274/m10790;v06678/m10\
      768 v09193/m10790;v06750/m10768 v09280/m10790;v07572/m10771 v10315/m10795;v07583/m10771 \
      v10334/m10795;v07565/m10773 v10308/m10795;v07589/m10773 v10348/m10795;v07578/m10773 v103\
      20/m10795;v10284/m10777 v11212/m10798;v10329/m10777 v11239/m10798;v10343/m10777 v11152/m\
      10798;v10310/m10777 v11232/m10799;v10350/m10777 v11185/m10799;v10322/m10777 v11104/m1079\
      9;v07757/m10781 v10539/m10801;v07770/m10781 v10616/m10801;v07750/m10782 v10581/m10801;v0\
      7718/m10782 v10434/m10801;v07776/m10782 v10602/m10801;v07763/m10782 v10588/m10801;v10491\
      /m10784 v11437/m10804;v10610/m10784 v11464/m10804;v10596/m10784 v11377/m10804;v10582/m10\
      784 v11457/m10805;v10435/m10784 v11290/m10805;v10603/m10784 v11410/m10805;v10589/m10784 \
      v11329/m10805;v01315/m10113;v01394/m10113;v01375/m10114"

/-- The block column at an offset from column 000 in row 059. -/
noncomputable def Row059From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 059 from column 000. -/
def Row059From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 59) (Row059From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row059From000Witnesses[j.val]?.getD []) (Row059From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 059 from column 000. -/
abbrev Row059From000Claim (j : Fin 95) : Prop := Row059From000Test j = true

theorem Row059From000Tail : ∀ j : Fin 36, Row059From000Claim (indexAfter (n := 95) 59 j) := by
  exact RowCheck000325.sound (fun j : Fin 36 => Row059From000Test (indexAfter (n := 95) 59 j))
    (by checked_rfl)

theorem Row059From000Check : ∀ j : Fin 95, 59 ≤ j.val + 0 → Row059From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 59) Row059From000Tail j hupper


theorem Row059From000OK (j : Fin 95) (hupper : 59 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 59).val] = some F ∧
      decodeFlag root block.flags[(Row059From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row059From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row059From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows056From000
end
end
end

/- ENReplay.Batches.GluingBlock310.B0005 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block310.Rows056From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 060 starting at column 000. -/
noncomputable def Row060From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04326 v06664;v04344 v06691;v0667\
    2 v09226;v06726 v09267;v06738 v09253;v06719 v09232;v06671 v09186;v06725 v09239;v07602 v10283;v\
    07613 v10301;v07571 v10282;v07617 v10302;v07582 v10289;v10284 v11205;v10343 v11225;v10329 v111\
    45;v10316 v11211;v10336 v11178;v10322 v11097;v07789 v10483;v07809 v10525;v07756 v10490;v07724 \
    v10420;v07816 v10511;v07795 v10497;v10484 v11430;v10568 v11450;v10554 v11370;v10540 v11436;v10\
    428 v11283;v10561 v11403;v10547 v11322;v01296;v01354;v01312"

/-- The serialization and relabeling witnesses for row 060 from column 000. -/
noncomputable def Row060From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04326/m10766 v06664/m10787;v04344\
    /m10765 v06691/m10787;v06672/m10767 v09226/m10790;v06726/m10767 v09267/m10790;v06738/m10768 v0\
    9253/m10790;v06719/m10768 v09232/m10790;v06671/m10768 v09186/m10790;v06725/m10768 v09239/m1079\
    0;v07602/m10773 v10283/m10794;v07613/m10773 v10301/m10795;v07571/m10773 v10282/m10795;v07617/m\
    10773 v10302/m10794;v07582/m10774 v10289/m10795;v10284/m10778 v11205/m10799;v10343/m10778 v112\
    25/m10799;v10329/m10778 v11145/m10798;v10316/m10777 v11211/m10799;v10336/m10778 v11178/m10799;\
    v10322/m10778 v11097/m10799;v07789/m10782 v10483/m10801;v07809/m10782 v10525/m10801;v07756/m10\
    782 v10490/m10801;v07724/m10782 v10420/m10801;v07816/m10782 v10511/m10801;v07795/m10782 v10497\
    /m10801;v10484/m10784 v11430/m10805;v10568/m10784 v11450/m10805;v10554/m10784 v11370/m10804;v1\
    0540/m10784 v11436/m10805;v10428/m10784 v11283/m10805;v10561/m10784 v11403/m10805;v10547/m1078\
    4 v11322/m10805;v01296/m10114;v01354/m10114;v01312/m10114"

/-- The block column at an offset from column 000 in row 060. -/
noncomputable def Row060From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 060 from column 000. -/
def Row060From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 60) (Row060From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row060From000Witnesses[j.val]?.getD []) (Row060From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 060 from column 000. -/
abbrev Row060From000Claim (j : Fin 95) : Prop := Row060From000Test j = true

theorem Row060From000Tail : ∀ j : Fin 35, Row060From000Claim (indexAfter (n := 95) 60 j) := by
  exact RowCheck000325.sound (fun j : Fin 35 => Row060From000Test (indexAfter (n := 95) 60 j))
    (by checked_rfl)

theorem Row060From000Check : ∀ j : Fin 95, 60 ≤ j.val + 0 → Row060From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 60) Row060From000Tail j hupper


theorem Row060From000OK (j : Fin 95) (hupper : 60 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 60).val] = some F ∧
      decodeFlag root block.flags[(Row060From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row060From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row060From000Check j hupper)



/-- The pattern keys and flag relabelings for row 061 starting at column 000. -/
noncomputable def Row061From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04368 v06775;v06700 v09268;v0678\
    3 v09354;v06802 v09341;v06757 v09293;v06699 v09212;v06782 v09313;v07613 v10342;v07602 v10381;v\
    07582 v10327;v07617 v10393;v07571 v10360;v10303 v11226;v10383 v11252;v10395 v11166;v10336 v112\
    38;v10408 v11191;v10369 v11110;v07810 v10567;v07849 v10714;v07769 v10609;v07737 v10462;v07855 \
    v10693;v07829 v10644;v10526 v11451;v10715 v11477;v10680 v11391;v10617 v11463;v10470 v11296;v10\
    701 v11416;v10652 v11335;v01357;v01433;v01391"

/-- The serialization and relabeling witnesses for row 061 from column 000. -/
noncomputable def Row061From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04368/m10766 v06775/m10787;\
      v06700/m10767 v09268/m10789;v06783/m10767 v09354/m10790;v06802/m10768 v09341/m10789;v067\
      57/m10768 v09293/m10790;v06699/m10768 v09212/m10790;v06782/m10768 v09313/m10790;v07613/m\
      10774 v10342/m10794;v07602/m10774 v10381/m10795;v07582/m10773 v10327/m10795;v07617/m1077\
      4 v10393/m10795;v07571/m10774 v10360/m10795;v10303/m10777 v11226/m10798;v10383/m10777 v1\
      1252/m10799;v10395/m10778 v11166/m10798;v10336/m10777 v11238/m10799;v10408/m10777 v11191\
      /m10799;v10369/m10777 v11110/m10799;v07810/m10781 v10567/m10801;v07849/m10782 v10714/m10\
      801;v07769/m10782 v10609/m10801;v07737/m10782 v10462/m10801;v07855/m10782 v10693/m10801;\
      v07829/m10782 v10644/m10801;v10526/m10784 v11451/m10804;v10715/m10784 v11477/m10805;v106\
      80/m10784 v11391/m10804;v10617/m10784 v11463/m10805;v10470/m10784 v11296/m10805;v10701/m\
      10784 v11416/m10805;v10652/m10784 v11335/m10805;v01357/m10113;v01433/m10114;v01391/m1011\
      4"

/-- The block column at an offset from column 000 in row 061. -/
noncomputable def Row061From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 061 from column 000. -/
def Row061From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 61) (Row061From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row061From000Witnesses[j.val]?.getD []) (Row061From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 061 from column 000. -/
abbrev Row061From000Claim (j : Fin 95) : Prop := Row061From000Test j = true

theorem Row061From000Tail : ∀ j : Fin 34, Row061From000Claim (indexAfter (n := 95) 61 j) := by
  exact RowCheck000325.sound (fun j : Fin 34 => Row061From000Test (indexAfter (n := 95) 61 j))
    (by checked_rfl)

theorem Row061From000Check : ∀ j : Fin 95, 61 ≤ j.val + 0 → Row061From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 61) Row061From000Tail j hupper


theorem Row061From000OK (j : Fin 95) (hupper : 61 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 61).val] = some F ∧
      decodeFlag root block.flags[(Row061From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row061From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row061From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows056From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block310.Rows056From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 062 starting at column 000. -/
noncomputable def Row062From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09182 v12141;v09201 v12166;v092\
    08 v12160;v09195 v12153;v09189 v12147;v09215 v12179;v12749 v13521;v12783 v13561;v12762 v13528;\
    v12776 v13540;v12769 v13535;v13462 v13969;v13502 v13996;v13482 v13857;v13476 v13982;v13495 v13\
    943;v13488 v13911;v12877 v13724;v12911 v13764;v12890 v13731;v12839 v13637;v12904 v13743;v1289\
    7 v13738;v13665 v14245;v13705 v14272;v13685 v14133;v13679 v14258;v13632 v14080;v13698 v14219;v\
    13691 v14187;v02038;v02117;v02075"

/-- The serialization and relabeling witnesses for row 062 from column 000. -/
noncomputable def Row062From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09182/m10769 v12141/m10791;v092\
    01/m10769 v12166/m10791;v09208/m10770 v12160/m10792;v09195/m10769 v12153/m10791;v09189/m10770 \
    v12147/m10793;v09215/m10770 v12179/m10792;v12749/m10775 v13521/m10797;v12783/m10776 v13561/m10\
    797;v12762/m10775 v13528/m10797;v12776/m10775 v13540/m10797;v12769/m10775 v13535/m10797;v13462\
    /m10779 v13969/m10800;v13502/m10779 v13996/m10800;v13482/m10779 v13857/m10800;v13476/m10779 v1\
    3982/m10800;v13495/m10779 v13943/m10800;v13488/m10779 v13911/m10800;v12877/m10783 v13724/m1080\
    3;v12911/m10783 v13764/m10803;v12890/m10783 v13731/m10803;v12839/m10783 v13637/m10803;v12904/m\
    10783 v13743/m10803;v12897/m10783 v13738/m10803;v13665/m10785 v14245/m10806;v13705/m10785 v142\
    72/m10806;v13685/m10785 v14133/m10806;v13679/m10785 v14258/m10806;v13632/m10785 v14080/m10806;\
    v13698/m10785 v14219/m10806;v13691/m10785 v14187/m10806;v02038/m10115;v02117/m10115;v02075/m10\
    115"

/-- The block column at an offset from column 000 in row 062. -/
noncomputable def Row062From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 062 from column 000. -/
def Row062From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 62) (Row062From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row062From000Witnesses[j.val]?.getD []) (Row062From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 062 from column 000. -/
abbrev Row062From000Claim (j : Fin 95) : Prop := Row062From000Test j = true

theorem Row062From000Tail : ∀ j : Fin 33, Row062From000Claim (indexAfter (n := 95) 62 j) := by
  exact RowCheck000325.sound (fun j : Fin 33 => Row062From000Test (indexAfter (n := 95) 62 j))
    (by checked_rfl)

theorem Row062From000Check : ∀ j : Fin 95, 62 ≤ j.val + 0 → Row062From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 62) Row062From000Tail j hupper


theorem Row062From000OK (j : Fin 95) (hupper : 62 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 62).val] = some F ∧
      decodeFlag root block.flags[(Row062From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row062From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row062From000Check j hupper)



/-- The pattern keys and flag relabelings for row 063 starting at column 000. -/
noncomputable def Row063From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09302 v12227;v09309 v1221\
      5;v09282 v12196;v09242 v12178;v09316 v12233;v12783 v13561;v12749 v13620;v12769 v13594;v1\
      2776 v13595;v12762 v13562;v13502 v13996;v13603 v14042;v13509 v13885;v13582 v14022;v1358\
      9 v13962;v13556 v13930;v12911 v13764;v13007 v13823;v12950 v13797;v12864 v13658;v12994 v1\
      3798;v12975 v13765;v13705 v14272;v13806 v14318;v13712 v14161;v13785 v14298;v13653 v14099\
      \x3bv13792 v14238;v13759 v14206;v02117;v02249;v02191"

/-- The serialization and relabeling witnesses for row 063 from column 000. -/
noncomputable def Row063From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09302/m10769 v12227/m10791;v09\
    309/m10770 v12215/m10792;v09282/m10769 v12196/m10791;v09242/m10770 v12178/m10793;v09316/m1077\
    0 v12233/m10793;v12783/m10776 v13561/m10797;v12749/m10776 v13620/m10797;v12769/m10776 v13594/m\
    10797;v12776/m10776 v13595/m10796;v12762/m10776 v13562/m10796;v13502/m10779 v13996/m10800;v136\
    03/m10779 v14042/m10800;v13509/m10780 v13885/m10800;v13582/m10779 v14022/m10800;v13589/m10780 \
    v13962/m10800;v13556/m10780 v13930/m10800;v12911/m10783 v13764/m10803;v13007/m10783 v13823/m10\
    803;v12950/m10783 v13797/m10803;v12864/m10783 v13658/m10803;v12994/m10783 v13798/m10802;v12975\
    /m10783 v13765/m10802;v13705/m10785 v14272/m10806;v13806/m10785 v14318/m10806;v13712/m10786 v1\
    4161/m10806;v13785/m10785 v14298/m10806;v13653/m10785 v14099/m10806;v13792/m10786 v14238/m1080\
    6;v13759/m10786 v14206/m10806;v02117/m10115;v02249/m10115;v02191/m10115"

/-- The block column at an offset from column 000 in row 063. -/
noncomputable def Row063From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 063 from column 000. -/
def Row063From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 63) (Row063From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row063From000Witnesses[j.val]?.getD []) (Row063From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 063 from column 000. -/
abbrev Row063From000Claim (j : Fin 95) : Prop := Row063From000Test j = true

theorem Row063From000Tail : ∀ j : Fin 32, Row063From000Claim (indexAfter (n := 95) 63 j) := by
  exact RowCheck000325.sound (fun j : Fin 32 => Row063From000Test (indexAfter (n := 95) 63 j))
    (by checked_rfl)

theorem Row063From000Check : ∀ j : Fin 95, 63 ≤ j.val + 0 → Row063From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 63) Row063From000Tail j hupper


theorem Row063From000OK (j : Fin 95) (hupper : 63 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 63).val] = some F ∧
      decodeFlag root block.flags[(Row063From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row063From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row063From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows056From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block310.Rows064From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 064 starting at column 000. -/
noncomputable def Row064From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09329 v12208;v09289 v12190;v0\
    9256 v12171;v09343 v12221;v12792 v13554;v12792 v13614;v12814 v13587;v12824 v13581;v12814 v1354\
    8;v13509 v13989;v13609 v14035;v13502 v13878;v13589 v14015;v13582 v13955;v13549 v13923;v12925 v\
    13757;v13020 v13817;v12956 v13790;v12870 v13652;v13000 v13784;v12981 v13751;v13712 v14265;v138\
    12 v14311;v13705 v14154;v13792 v14291;v13653 v14092;v13785 v14231;v13752 v14199;v02096;v02228;\
    v02171"

/-- The serialization and relabeling witnesses for row 064 from column 000. -/
noncomputable def Row064From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09329/m10769 v12208/m10791;v0\
    9289/m10769 v12190/m10820;v09256/m10770 v12171/m10822;v09343/m10769 v12221/m10820;v12792/m1077\
    5 v13554/m10797;v12792/m10776 v13614/m10796;v12814/m10807 v13587/m10797;v12824/m10808 v13581/m\
    10796;v12814/m10808 v13548/m10796;v13509/m10779 v13989/m10800;v13609/m10779 v14035/m10800;v135\
    02/m10780 v13878/m10800;v13589/m10779 v14015/m10823;v13582/m10780 v13955/m10823;v13549/m10780 \
    v13923/m10823;v12925/m10783 v13757/m10803;v13020/m10783 v13817/m10802;v12956/m10809 v13790/m10\
    803;v12870/m10809 v13652/m10802;v13000/m10809 v13784/m10802;v12981/m10809 v13751/m10802;v13712\
    /m10785 v14265/m10806;v13812/m10785 v14311/m10806;v13705/m10786 v14154/m10806;v13792/m10785 v1\
    4291/m10824;v13653/m10786 v14092/m10824;v13785/m10786 v14231/m10824;v13752/m10786 v14199/m1082\
    4;v02096/m10115;v02228/m10115;v02171/m10116"

/-- The block column at an offset from column 000 in row 064. -/
noncomputable def Row064From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 064 from column 000. -/
def Row064From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 64) (Row064From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row064From000Witnesses[j.val]?.getD []) (Row064From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 064 from column 000. -/
abbrev Row064From000Claim (j : Fin 95) : Prop := Row064From000Test j = true

theorem Row064From000Tail : ∀ j : Fin 31, Row064From000Claim (indexAfter (n := 95) 64 j) := by
  exact RowCheck000325.sound (fun j : Fin 31 => Row064From000Test (indexAfter (n := 95) 64 j))
    (by checked_rfl)

theorem Row064From000Check : ∀ j : Fin 95, 64 ≤ j.val + 0 → Row064From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 64) Row064From000Tail j hupper


theorem Row064From000OK (j : Fin 95) (hupper : 64 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 64).val] = some F ∧
      decodeFlag root block.flags[(Row064From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row064From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row064From000Check j hupper)



/-- The pattern keys and flag relabelings for row 065 starting at column 000. -/
noncomputable def Row065From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09276 v12184;v09235 v12152;v\
    09296 v12195;v12762 v13528;v12769 v13594;v12798 v13568;v12808 v13575;v12804 v13541;v13476 v139\
    82;v13582 v14022;v13495 v13871;v13570 v14009;v13576 v13949;v13542 v13917;v12890 v13731;v12950 \
    v13797;v12931 v13771;v12845 v13644;v12943 v13778;v12937 v13744;v13679 v14258;v13785 v14298;v13\
    698 v14147;v13773 v14285;v13646 v14086;v13779 v14225;v13745 v14193;v02075;v02191;v02155"

/-- The serialization and relabeling witnesses for row 065 from column 000. -/
noncomputable def Row065From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09276/m10769 v12184/m10822;v\
    09235/m10770 v12152/m10822;v09296/m10770 v12195/m10822;v12762/m10775 v13528/m10797;v12769/m107\
    76 v13594/m10797;v12798/m10807 v13568/m10797;v12808/m10807 v13575/m10797;v12804/m10808 v13541/\
    m10796;v13476/m10779 v13982/m10800;v13582/m10779 v14022/m10800;v13495/m10780 v13871/m10800;v13\
    570/m10779 v14009/m10823;v13576/m10779 v13949/m10823;v13542/m10780 v13917/m10823;v12890/m1078\
    3 v13731/m10803;v12950/m10783 v13797/m10803;v12931/m10809 v13771/m10803;v12845/m10809 v13644/m\
    10803;v12943/m10809 v13778/m10803;v12937/m10809 v13744/m10802;v13679/m10785 v14258/m10806;v137\
    85/m10785 v14298/m10806;v13698/m10786 v14147/m10806;v13773/m10785 v14285/m10824;v13646/m10785 \
    v14086/m10824;v13779/m10785 v14225/m10824;v13745/m10786 v14193/m10824;v02075/m10115;v02191/m10\
    115;v02155/m10116"

/-- The block column at an offset from column 000 in row 065. -/
noncomputable def Row065From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 065 from column 000. -/
def Row065From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 65) (Row065From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row065From000Witnesses[j.val]?.getD []) (Row065From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 065 from column 000. -/
abbrev Row065From000Claim (j : Fin 95) : Prop := Row065From000Test j = true

theorem Row065From000Tail : ∀ j : Fin 30, Row065From000Claim (indexAfter (n := 95) 65 j) := by
  exact RowCheck000325.sound (fun j : Fin 30 => Row065From000Test (indexAfter (n := 95) 65 j))
    (by checked_rfl)

theorem Row065From000Check : ∀ j : Fin 95, 65 ≤ j.val + 0 → Row065From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 65) Row065From000Tail j hupper


theorem Row065From000OK (j : Fin 95) (hupper : 65 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 65).val] = some F ∧
      decodeFlag root block.flags[(Row065From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row065From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row065From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows064From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block310.Rows064From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 066 starting at column 000. -/
noncomputable def Row066From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09228 v12146;v09270 v12177;\
    v12755 v13467;v12787 v13514;v12761 v13474;v12775 v13493;v12768 v13486;v13469 v13975;v13549 v14\
    002;v13488 v13864;v13530 v13981;v13542 v13942;v13536 v13910;v12883 v13670;v12917 v13717;v1288\
    9 v13677;v12838 v13630;v12903 v13696;v12896 v13689;v13672 v14251;v13752 v14278;v13691 v14140;v\
    13733 v14257;v13639 v14079;v13745 v14218;v13739 v14186;v02055;v02134;v02071"

/-- The serialization and relabeling witnesses for row 066 from column 000. -/
noncomputable def Row066From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09228/m10769 v12146/m10822;\
    v09270/m10769 v12177/m10821;v12755/m10807 v13467/m10797;v12787/m10807 v13514/m10797;v12761/m10\
    807 v13474/m10797;v12775/m10807 v13493/m10797;v12768/m10807 v13486/m10797;v13469/m10779 v13975\
    /m10823;v13549/m10779 v14002/m10823;v13488/m10780 v13864/m10800;v13530/m10779 v13981/m10823;v1\
    3542/m10779 v13942/m10823;v13536/m10779 v13910/m10823;v12883/m10809 v13670/m10803;v12917/m1080\
    9 v13717/m10803;v12889/m10809 v13677/m10803;v12838/m10809 v13630/m10803;v12903/m10809 v13696/m\
    10803;v12896/m10809 v13689/m10803;v13672/m10785 v14251/m10824;v13752/m10785 v14278/m10824;v136\
    91/m10786 v14140/m10806;v13733/m10785 v14257/m10824;v13639/m10785 v14079/m10824;v13745/m10785 \
    v14218/m10824;v13739/m10785 v14186/m10824;v02055/m10116;v02134/m10116;v02071/m10116"

/-- The block column at an offset from column 000 in row 066. -/
noncomputable def Row066From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 066 from column 000. -/
def Row066From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 66) (Row066From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row066From000Witnesses[j.val]?.getD []) (Row066From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 066 from column 000. -/
abbrev Row066From000Claim (j : Fin 95) : Prop := Row066From000Test j = true

theorem Row066From000Tail : ∀ j : Fin 29, Row066From000Claim (indexAfter (n := 95) 66 j) := by
  exact RowCheck000325.sound (fun j : Fin 29 => Row066From000Test (indexAfter (n := 95) 66 j))
    (by checked_rfl)

theorem Row066From000Check : ∀ j : Fin 95, 66 ≤ j.val + 0 → Row066From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 66) Row066From000Tail j hupper


theorem Row066From000OK (j : Fin 95) (hupper : 66 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 66).val] = some F ∧
      decodeFlag root block.flags[(Row066From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row066From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row066From000Check j hupper)



/-- The pattern keys and flag relabelings for row 067 starting at column 000. -/
noncomputable def Row067From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09356 v12232;v12787 v\
      13547;v12755 v13613;v12768 v13580;v12775 v13588;v12761 v13555;v13516 v14003;v13615 v1404\
      8;v13516 v13892;v13596 v14021;v13596 v13961;v13563 v13929;v12918 v13750;v13013 v13816;v1\
      2949 v13783;v12863 v13651;v12993 v13791;v12974 v13758;v13719 v14279;v13818 v14324;v1371\
      9 v14168;v13799 v14297;v13659 v14098;v13799 v14237;v13766 v14205;v02138;v02266;v02187"

/-- The serialization and relabeling witnesses for row 067 from column 000. -/
noncomputable def Row067From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09356/m10769 v12232/m\
      10822;v12787/m10808 v13547/m10797;v12755/m10808 v13613/m10797;v12768/m10808 v13580/m1079\
      7;v12775/m10808 v13588/m10796;v12761/m10808 v13555/m10796;v13516/m10779 v14003/m10800;v1\
      3615/m10779 v14048/m10823;v13516/m10780 v13892/m10800;v13596/m10779 v14021/m10823;v13596\
      /m10780 v13961/m10823;v13563/m10780 v13929/m10823;v12918/m10783 v13750/m10803;v13013/m10\
      809 v13816/m10803;v12949/m10809 v13783/m10803;v12863/m10809 v13651/m10803;v12993/m10809 \
      v13791/m10802;v12974/m10809 v13758/m10802;v13719/m10785 v14279/m10806;v13818/m10785 v143\
      24/m10824;v13719/m10786 v14168/m10806;v13799/m10785 v14297/m10824;v13659/m10785 v14098/m\
      10824;v13799/m10786 v14237/m10824;v13766/m10786 v14205/m10824;v02138/m10115;v02266/m1011\
      6;v02187/m10116"

/-- The block column at an offset from column 000 in row 067. -/
noncomputable def Row067From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 067 from column 000. -/
def Row067From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 67) (Row067From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row067From000Witnesses[j.val]?.getD []) (Row067From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 067 from column 000. -/
abbrev Row067From000Claim (j : Fin 95) : Prop := Row067From000Test j = true

theorem Row067From000Tail : ∀ j : Fin 28, Row067From000Claim (indexAfter (n := 95) 67 j) := by
  exact RowCheck000325.sound (fun j : Fin 28 => Row067From000Test (indexAfter (n := 95) 67 j))
    (by checked_rfl)

theorem Row067From000Check : ∀ j : Fin 95, 67 ≤ j.val + 0 → Row067From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 67) Row067From000Tail j hupper


theorem Row067From000OK (j : Fin 95) (hupper : 67 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 67).val] = some F ∧
      decodeFlag root block.flags[(Row067From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row067From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row067From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows064From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block310.Rows064From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 068 starting at column 000. -/
noncomputable def Row068From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07625 v12819;v07590 v1280\
    7;v07591 v12810;v07620 v12778;v07619 v12774;v10404 v13572;v10371 v13532;v10385 v13478;v10351 v\
    13577;v10305 v13496;v10396 v13591;v10400 v13567;v10349 v13574;v10367 v13527;v10381 v13473;v103\
    94 v13586;v10301 v13492;v13620 v14636;v13561 v14642;v13614 v14620;v13562 v14640;v13613 v14617;\
    v13515 v14631;v13514 v14628;v02516;v02535;v02527"

/-- The serialization and relabeling witnesses for row 068 from column 000. -/
noncomputable def Row068From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07625/m10812 v12819/m1082\
    7;v07590/m10812 v12807/m10827;v07591/m10810 v12810/m10825;v07620/m10811 v12778/m10826;v07619/m\
    10813 v12774/m10828;v10404/m10814 v13572/m10829;v10371/m10814 v13532/m10829;v10385/m10814 v134\
    78/m10829;v10351/m10815 v13577/m10830;v10305/m10814 v13496/m10830;v10396/m10815 v13591/m10829;\
    v10400/m10817 v13567/m10831;v10349/m10816 v13574/m10832;v10367/m10817 v13527/m10831;v10381/m10\
    817 v13473/m10831;v10394/m10816 v13586/m10831;v10301/m10817 v13492/m10832;v13620/m10819 v14636\
    /m10838;v13561/m10819 v14642/m10834;v13614/m10818 v14620/m10833;v13562/m10818 v14640/m10840;v1\
    3613/m10819 v14617/m10838;v13515/m10818 v14631/m10836;v13514/m10819 v14628/m10841;v02516/m1012\
    1;v02535/m10117;v02527/m10123"

/-- The block column at an offset from column 000 in row 068. -/
noncomputable def Row068From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 068 from column 000. -/
def Row068From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 68) (Row068From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row068From000Witnesses[j.val]?.getD []) (Row068From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 068 from column 000. -/
abbrev Row068From000Claim (j : Fin 95) : Prop := Row068From000Test j = true

theorem Row068From000Tail : ∀ j : Fin 27, Row068From000Claim (indexAfter (n := 95) 68 j) := by
  exact RowCheck000325.sound (fun j : Fin 27 => Row068From000Test (indexAfter (n := 95) 68 j))
    (by checked_rfl)

theorem Row068From000Check : ∀ j : Fin 95, 68 ≤ j.val + 0 → Row068From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 68) Row068From000Tail j hupper


theorem Row068From000OK (j : Fin 95) (hupper : 68 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 68).val] = some F ∧
      decodeFlag root block.flags[(Row068From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row068From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row068From000Check j hupper)



/-- The pattern keys and flag relabelings for row 069 starting at column 000. -/
noncomputable def Row069From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07566 v12797;v0757\
      9 v12803;v07584 v12771;v07573 v12760;v10371 v13532;v10357 v13525;v10364 v13471;v10323 v1\
      3544;v10291 v13489;v10363 v13558;v10349 v13574;v10309 v13567;v10321 v13539;v10342 v13492\
      \x3bv10328 v13579;v10283 v13473;v13561 v14642;v13521 v14636;v13554 v14620;v13535 v14646;\
      v13547 v14628;v13487 v14624;v13467 v14617;v02535;v02516;v02542"

/-- The serialization and relabeling witnesses for row 069 from column 000. -/
noncomputable def Row069From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07566/m10812 v12797\
      /m10827;v07579/m10812 v12803/m10827;v07584/m10813 v12771/m10826;v07573/m10813 v12760/m10\
      828;v10371/m10814 v13532/m10829;v10357/m10815 v13525/m10829;v10364/m10814 v13471/m10829;\
      v10323/m10815 v13544/m10829;v10291/m10815 v13489/m10830;v10363/m10815 v13558/m10829;v103\
      49/m10816 v13574/m10832;v10309/m10816 v13567/m10832;v10321/m10816 v13539/m10831;v10342/m\
      10816 v13492/m10831;v10328/m10816 v13579/m10832;v10283/m10816 v13473/m10832;v13561/m1081\
      9 v14642/m10834;v13521/m10819 v14636/m10839;v13554/m10819 v14620/m10834;v13535/m10819 v1\
      4646/m10839;v13547/m10819 v14628/m10840;v13487/m10818 v14624/m10837;v13467/m10819 v14617\
      /m10839;v02535/m10117;v02516/m10122;v02542/m10122"

/-- The block column at an offset from column 000 in row 069. -/
noncomputable def Row069From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 069 from column 000. -/
def Row069From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 69) (Row069From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row069From000Witnesses[j.val]?.getD []) (Row069From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 069 from column 000. -/
abbrev Row069From000Claim (j : Fin 95) : Prop := Row069From000Test j = true

theorem Row069From000Tail : ∀ j : Fin 26, Row069From000Claim (indexAfter (n := 95) 69 j) := by
  exact RowCheck000325.sound (fun j : Fin 26 => Row069From000Test (indexAfter (n := 95) 69 j))
    (by checked_rfl)

theorem Row069From000Check : ∀ j : Fin 95, 69 ≤ j.val + 0 → Row069From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 69) Row069From000Tail j hupper


theorem Row069From000OK (j : Fin 95) (hupper : 69 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 69).val] = some F ∧
      decodeFlag root block.flags[(Row069From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row069From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row069From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows064From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block310.Rows064From000

open EN.Certificate.ReplayGluingRows.Block310



/-- The pattern keys and flag relabelings for row 070 starting at column 000. -/
noncomputable def Row070From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07567 v12800;v07574 v12\
    764;v07585 v12767;v10351 v13577;v10323 v13544;v10344 v13497;v10311 v13571;v10285 v13477;v1033\
    0 v13583;v10367 v13527;v10321 v13539;v10355 v13520;v10360 v13466;v10361 v13553;v10289 v13485;v\
    13562 v14640;v13535 v14646;v13548 v14632;v13522 v14635;v13555 v14616;v13468 v14618;v13486 v146\
    23;v02527;v02542;v02514"

/-- The serialization and relabeling witnesses for row 070 from column 000. -/
noncomputable def Row070From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07567/m10810 v12800/m10\
    825;v07574/m10811 v12764/m10826;v07585/m10811 v12767/m10828;v10351/m10815 v13577/m10830;v10323\
    /m10815 v13544/m10829;v10344/m10815 v13497/m10829;v10311/m10815 v13571/m10830;v10285/m10815 v1\
    3477/m10830;v10330/m10815 v13583/m10830;v10367/m10817 v13527/m10831;v10321/m10816 v13539/m1083\
    1;v10355/m10817 v13520/m10831;v10360/m10817 v13466/m10831;v10361/m10816 v13553/m10831;v10289/m\
    10817 v13485/m10832;v13562/m10818 v14640/m10840;v13535/m10819 v14646/m10839;v13548/m10818 v146\
    32/m10834;v13522/m10818 v14635/m10840;v13555/m10818 v14616/m10840;v13468/m10818 v14618/m10837;\
    v13486/m10819 v14623/m10841;v02527/m10123;v02542/m10122;v02514/m10123"

/-- The block column at an offset from column 000 in row 070. -/
noncomputable def Row070From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 070 from column 000. -/
def Row070From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 70) (Row070From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row070From000Witnesses[j.val]?.getD []) (Row070From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 070 from column 000. -/
abbrev Row070From000Claim (j : Fin 95) : Prop := Row070From000Test j = true

theorem Row070From000Tail : ∀ j : Fin 25, Row070From000Claim (indexAfter (n := 95) 70 j) := by
  exact RowCheck000325.sound (fun j : Fin 25 => Row070From000Test (indexAfter (n := 95) 70 j))
    (by checked_rfl)

theorem Row070From000Check : ∀ j : Fin 95, 70 ≤ j.val + 0 → Row070From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 70) Row070From000Tail j hupper


theorem Row070From000OK (j : Fin 95) (hupper : 70 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 70).val] = some F ∧
      decodeFlag root block.flags[(Row070From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row070From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row070From000Check j hupper)



/-- The pattern keys and flag relabelings for row 071 starting at column 000. -/
noncomputable def Row071From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07604 v12757;v07614 v1\
    2786;v10338 v13543;v10324 v13537;v10331 v13490;v10317 v13531;v10286 v13470;v10345 v13550;v1040\
    7 v13593;v10335 v13593;v10368 v13560;v10393 v13513;v10382 v13612;v10302 v13513;v13595 v14647;v\
    13540 v14647;v13581 v14625;v13529 v14641;v13588 v14629;v13475 v14619;v13493 v14629;v02546;v025\
    46;v02530"

/-- The serialization and relabeling witnesses for row 071 from column 000. -/
noncomputable def Row071From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07604/m10810 v127\
      57/m10825;v07614/m10813 v12786/m10828;v10338/m10814 v13543/m10830;v10324/m10814 v13537/m\
      10830;v10331/m10814 v13490/m10829;v10317/m10815 v13531/m10830;v10286/m10814 v13470/m1083\
      0;v10345/m10814 v13550/m10830;v10407/m10817 v13593/m10831;v10335/m10816 v13593/m10832;v1\
      0368/m10816 v13560/m10831;v10393/m10817 v13513/m10831;v10382/m10816 v13612/m10832;v10302\
      /m10816 v13513/m10832;v13595/m10818 v14647/m10835;v13540/m10819 v14647/m10836;v13581/m10\
      818 v14625/m10834;v13529/m10818 v14641/m10837;v13588/m10818 v14629/m10838;v13475/m10818 \
      v14619/m10836;v13493/m10819 v14629/m10839;v02546/m10118;v02546/m10119;v02530/m10120"

/-- The block column at an offset from column 000 in row 071. -/
noncomputable def Row071From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- Check the stored gluing witness at an offset in row 071 from column 000. -/
def Row071From000Test (j : Fin 95) : Bool :=
    treeMaskGluingCellOK block root (blockIndex 71) (Row071From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row071From000Witnesses[j.val]?.getD []) (Row071From000[j.val]?.getD ([], [])).1

/-- The replay condition for the selected cell in row 071 from column 000. -/
abbrev Row071From000Claim (j : Fin 95) : Prop := Row071From000Test j = true

theorem Row071From000Tail : ∀ j : Fin 24, Row071From000Claim (indexAfter (n := 95) 71 j) := by
  exact RowCheck000325.sound (fun j : Fin 24 => Row071From000Test (indexAfter (n := 95) 71 j))
    (by checked_rfl)

theorem Row071From000Check : ∀ j : Fin 95, 71 ≤ j.val + 0 → Row071From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 71) Row071From000Tail j hupper


theorem Row071From000OK (j : Fin 95) (hupper : 71 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 71).val] = some F ∧
      decodeFlag root block.flags[(Row071From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row071From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row071From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block310.Rows064From000
end
end
end
