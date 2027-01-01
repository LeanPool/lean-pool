/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.ReplayPlan000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
public import LeanPool.ErdosNesetril.Replay.Coefficients.BlockSource335Rows000Count008
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource336
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0750
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge05Part0019Slice014
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource109Upper
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource110

public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0970Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice000.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice000.windowLength

theorem checked : ReplayPlan000325.merge 512 0
    [] (EN.Certificate.ReplayResidualRows.BlockSource336.rows.take 512) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0970Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice001.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice001.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength0 :
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice000.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice000.windowLength
private theorem rightWindowLength1 :
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice001.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice001.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource336.rows.drop 512).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice001.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.rightWindowLength1 (by decide))
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice002.rows)
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice007.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource336.rows.drop 512).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice002.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice002.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength2 :
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice002.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice002.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource336.rows.drop 1024).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice002.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002.rightWindowLength2 (by decide))
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice007.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource336.rows.drop 1024).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0970Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice003.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice003.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength3 :
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice003.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice003.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource336.rows.drop 1536).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice003.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice003.rightWindowLength3 (by decide))
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice007.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource336.rows.drop 1536).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0970Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0970Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice004.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice004.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength4 :
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice004.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice004.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource336.rows.drop 2048).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice004.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice003.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice004.rightWindowLength4 (by decide))
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice007.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource336.rows.drop 2048).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0970Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0970Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice005.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice005.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength5 :
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice005.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice005.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource336.rows.drop 2560).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice005.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice003.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice004.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice005.rightWindowLength5 (by decide))
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice007.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource336.rows.drop 2560).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0970Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0970Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice006.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice006.windowLength

-- Residual merge page-window format v2
private theorem rightWindowLength6 :
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice006.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice006.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource336.rows.drop 3072).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice006.rows).drop
        0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice003.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice004.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice005.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice006.rightWindowLength6 (by decide))
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice007.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.BlockSource336.rows.drop 3072).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0970Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0970Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-7461076227545 -51 22518124911788033;\
    332720727061 -46 22518124907597832;-75371227471 -45 22518124907597825;9399693241791 -51 22\
    518124907594248;6155424150375 -50 22518124907594241;14145040077629 -50 22518124907593800;-\
    4542365292577 -51 22518124907593793;-15219849237871 -51 22518124907593744;169801962738233 \
    -51 22518124907593736;-3646155040487 -48 22518124907593730;4388038996763 -49 2251812490759\
    3729;38372839013645 -51 22518124844683272;-58093075891879 -51 22518124844683265;-446457410\
    6993 -50 22518124844679688;-3949590895887 -48 22518124844679681;-679290145495 -45 22518124\
    844679240;22388478118059 -51 22518124844679233;23831099956975 -51 22518124844679184;978845\
    5427709 -49 22518124844679176;-19520220393107 -48 22518124844679170;-196333348807369 -51 2\
    2518124844679169;7170604845511 -50 22518124840488968;12038214453 -47 22518124840488961;293\
    7779742509 -50 22518124840485384;-15107018205515 -51 22518124840485377;49896843425437 -51 \
    22518124840484936;15508126193633 -51 22518124840484929;72637612581485 -51 2251812484048488\
    0;24531876004143 -49 22518124840484872;-5404982387091 -49 22518124840484866;-132084398312\
    3 -47 22518124840484865;-11253669651179 -51 22518124838388232;-835801394275 -46 2251812483\
    8388225;-21548296291 -48 22518124838387777;-523274826153 -50 22518124838387714;-1415148304\
    1621 -49 22518124838387713;-6824053613139 -51 22518064985673729;-12577177157879 -50 225180\
    64985669697;-7500922791985 -51 22518064985669634;-20712265582201 -50 22518064985669633;381\
    3251502941 -50 22518064851456008;13452079051015 -51 22518064851456001;-24968286874333 -51 \
    22518064851451976;4272103565373 -48 22518064851451969;22557815628823 -51 22518064851451920\
    \x3b58053673531471 -51 22518064851451912;44145419630705 -51 22518064851451906;655114048306\
    19 -50 22518064851451905;-11185079360537 -49 22518064849358849;-38586008674951 -51 2251806\
    4849354817;-121957259049813 -51 22518064849354754;-12944940189759 -48 22518064849354753;-2\
    7463600293673 -51 22518064847261704;-3433423731205 -51 22518064847257672;-8864374142805 -5\
    0 22518064847257616;-22083745416059 -50 22518064847257608;30082820063997 -51 2251806471723\
    8273;46654268111791 -51 22518064717234689;17381866537229 -51 22518064717234241;54430301938\
    775 -51 22518064717234178;118747295751195 -51 22518064717234177;2598377829683 -51 22518064\
    713043976;-2696099873421 -50 22518064713043969;-69574881090215 -51 22518064713040392;-2604\
    5649123193 -51 22518064713040385;-17651975571255 -51 22518064713039944;56479722173 -44 225\
    18064713039937;-31488457524951 -49 22518064713039888;-91160079033921 -51 22518064713039880\
    \x3b2575363667939 -49 22518064713039874;-8494642965931 -49 22518064713039873;343860318903\
    1 -50 22518064710946817;-4536737924907 -50 22518064710942785;464255067859 -50 225180647109\
    42722;-33859928208305 -50 22518064710942721;-3899383002547 -51 22518064708849665;-36159093\
    286739 -51 22518064708846081;-5722772077549 -50 22518064708845633;19379772393225 -51 22518\
    064708845570;-24225233169801 -51 22518064708845569;-8169645070449 -52 18014533811437569;70\
    7433336287 -50 18014533803049472;92634788773869 -52 18014533803048968;-1285015655565 -48 1\
    8014533803048961;8626069122009 -51 18014533800951872;11582703260705 -51 18014533800951809;\
    -30199380716605 -52 18014465156972608;-59688847158859 -52 18014465156972545;8109331730069 \
    -51 18014465154875456;669351060359 -49 18014465154875400;50870610423283 -52 18014465152778\
    752;-32218484792419 -52 18014465152778304;36121357520021 -51 18014465152778241;10762685699\
    697 -51 18014465150681600;12290084539735 -52 18014465150681152;2647192748271 -52 180144651\
    50681096;-12874322112003 -52 18014465083572736;44391789591211 -52 18014465083572288;-44668\
    061287117 -52 18014465083572232;-11845146365569 -50 18014465083572225;4216665310843 -49 18\
    014465081475136;7177219198583 -52 18014465081475073;16601163402493 -51 18014430929355777;3\
    088652205375 -50 18014430929355273;16998728291189 -51 18014430929355266;9895129905425 -49 \
    18014430929355265;9746892582191 -51 18014430929355264;19983676357207 -51 18014430929354825\
    \x3b114820651513473 -52 18014430929354769;18932561034237 -50 18014430929354762;48397791307\
    963 -49 18014430929354761;34853108030221 -52 18014430929354760;138088213549247 -52 1801443\
    0929354755;42886286044381 -50 18014430929354754;889186076332379 -52 18014430929354753;8433\
    968821749 -51 18014430862246913;-63179046373535 -51 18014430862246409;-16154698938543 -49 \
    18014430862246402;-170690264419653 -50 18014430862246401;-52623308441023 -52 1801443086224\
    6400;-2787343068809 -47 18014430862245961;-27221812060673 -51 18014430862245905;-117718156\
    58471 -47 18014430862245898;-138862784974811 -50 18014430862245897;-19371493654885 -51 180\
    14430862245896;-120126387292037 -51 18014430862245891;-224703378575599 -49 180144308622458\
    90;-357901556135485 -51 18014430862245889;2515155732241 -46 18014430860149761;210091311965\
    11 -50 18014430860149257;240225983774001 -51 18014430860149250;143939441859391 -51 1801443\
    0860149249;-18375147485 -46 18014430860148809;107255789563047 -52 18014430860148753;396376\
    10725423 -49 18014430860148746;27218362985767 -49 18014430860148745;590717345726217 -52 18\
    014430860148739;45440214061689 -48 18014430860148738;245925548381457 -51 18014430860148737\
    \x3b-254706276847 -46 18014430728029185;-9168012686371 -50 18014430728028737;-360179916007\
    1 -51 18014430728028681;-29693430874935 -51 18014430728028674;-5454346485351 -49 180144307\
    28028673;-6366141833489 -50 18014430728028672;-23968548203407 -51 18014430728028289;-56290\
    5847767 -46 18014430728028233;-55899240822413 -51 18014430728028226;-120392034732623 -50 1\
    8014430728028225;-31649895409403 -51 18014430728028224;1299236259535 -50 18014430728028177\
    \x3b132892805373 -47 18014430728028170;-43470965252331 -51 18014430728028169;-635556312405\
    5 -51 18014430728028168;55212545521289 -51 18014430728028163;-9703331227543 -47 1801443072\
    8028162;-283251887028167 -51 18014430728028161;272928662275 -48 18014430725932033;90241219\
    137965 -51 18014430725931585;-19465752065 -41 18014430725931529;14574545159933 -50 1801443\
    0725931522;26104202501259 -50 18014430725931521;1286973639683 -49 18014430725931520;408363\
    16654031 -51 18014430725931137;-28140924435599 -51 18014430725931081;192976460191085 -51 1\
    8014430725931074;103276995014445 -50 18014430725931073;25851125174461 -50 1801443072593107\
    2;-33696534753 -51 18014430725931025;-3887249024425 -49 18014430725931018;-3613862391101 -\
    50 18014430725931017;-97492515487827 -52 18014430725931016;24863580179085 -50 180144307259\
    31011;109684718864731 -51 18014430725931010;15425610920275 -50 18014430725931009;605438032\
    433 -49 18014430723834881;-14325038966729 -51 18014430723834377;18176429408157 -51 1801443\
    0723834370;-6050008433829 -51 18014430723834369;-7224308573295 -50 18014430723834368;-7001\
    521415387 -51 18014430723833929;66444025125 -45 18014430723833873;8990315631151 -50 180144\
    30723833866;42765427568519 -50 18014430723833865;-150901009002283 -52 18014430723833864;42\
    160314749139 -51 18014430723833859;7143979645311 -51 18014430723833858;-49202470287941 -5\
    1 18014430723833857;28113856560045 -51 18014430721737729;-6485974348151 -51 18014430721737\
    281;-2141371207927 -50 18014430721737225;3454557029177 -50 18014430721737218;1364810583325\
    1 -51 18014430721737217;14873980660937 -51 18014430721737216;29545221198477 -50 1801443072\
    1736833;-6576880665657 -51 18014430721736777;10282985350325 -51 18014430721736770;46091299\
    64369 -51 18014430721736769;-11453529315245 -51 18014430721736768;63664497967379 -52 18014\
    430721736721;-7409226438565 -50 18014430721736714;-6014416589303 -49 18014430721736713;228\
    5920882183 -49 18014430721736712;9317626828293 -48 18014430721736707;61955665819109 -51 18\
    014430721736706;314120356330219 -52 18014430721736705;-87484383656973 -52 1351081391659430\
    4;-25692700490451 -52 13510813916594241;-66251354076607 -51 13510813916594240;-47374941234\
    201 -52 13510813916594185;-14928530538193 -50 13510813916594178;-16840224629827 -50 135108\
    13916594177;13776510245415 -50 13510813914497096;728350636207 -50 13510813914497040;798102\
    2133541 -52 13510813914497033;305307166707599 -52 13510813914497032;-27896510496077 -52 13\
    510813914497026;34874460764257 -50 13510813914497025"
theorem prefixPageLength : rows.length = 218 := by decide +kernel

-- Residual merge page-window format v2
private theorem rightWindowLength7 :
    EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice007.rows.length = 169
    := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource336.rows.drop 3584).take 169) =
      ((EN.Certificate.ReplayResidualRows.Block336UpperMerge06Part0000Slice007.rows).drop
        0).take 169 := by
  have h := PrefixCheckMain.one 0 169 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice003.rightWindowLength3)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice004.rightWindowLength4)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice005.rightWindowLength5)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice006.rightWindowLength6)
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice007.rightWindowLength7 (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 218
    (certificateNumeral% "348415428727259495889845345477077555438297114729375456420321535817910\
    5162209368127543547717102355357768875219749276904412501")
    (EN.Certificate.ReplayResidualRows.BlockSource335Rows048Count003.rows.take 49)
      ((EN.Certificate.ReplayResidualRows.BlockSource336.rows.drop 3584).take 169) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0970Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0970



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource335Rows048Count003.source ++
    EN.Certificate.ReplayResidualRows.BlockSource336.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (49, 169,
    (certificateNumeral% "348415428727259495889845345477077555438297114729375456420321535817910\
    5162209368127543547717102355357768875219749276904412501"))]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice007.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.BlockSource335Rows048Count003.rows
    EN.Certificate.ReplayResidualRows.BlockSource336.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.BlockSource335Rows048Count003.rows.drop 49 =
    [] := List.drop_eq_nil_of_le (by decide +kernel)
  have rightEnd : EN.Certificate.ReplayResidualRows.BlockSource336.rows.drop 3753 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge00Part0970Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0970Slice007.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource335Rows048Count003.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource336.checked).trans
    (ReplayPlan000325.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.BlockSource335Rows048Count003.rows
      EN.Certificate.ReplayResidualRows.BlockSource336.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource335Rows048Count003.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource336.keysMatch).trans
    (ReplayPlan000325.sliceKeys _
      EN.Certificate.ReplayResidualRows.BlockSource335Rows048Count003.rows
      EN.Certificate.ReplayResidualRows.BlockSource336.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0970
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0380Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block106UpperMerge06Part0000Slice000.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block106UpperMerge06Part0000Slice000.windowLength

theorem checked : ReplayPlan000325.merge 512 0
    [] (EN.Certificate.ReplayResidualRows.Merge00Part0761.rows.take 512) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0380Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0380Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block106UpperMerge06Part0000Slice001.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block106UpperMerge06Part0000Slice001.windowLength

-- Residual merge page-window format v1
private theorem rightWindowLength0 :
    EN.Certificate.ReplayResidualRows.Merge00Part0761Slice000.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block106UpperMerge06Part0000Slice000.windowLength
private theorem rightWindowLength1 :
    EN.Certificate.ReplayResidualRows.Merge00Part0761Slice001.rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block106UpperMerge06Part0000Slice001.windowLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0761.rows.drop 512).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0761Slice001.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    EN.Certificate.ReplayResidualRows.Merge01Part0380Slice001.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge01Part0380Slice001.rightWindowLength1 (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0761Slice002.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0761Slice003.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge00Part0761.rows.drop 512).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0380Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0380Slice002



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-35941695835888816827459 -77 27023236\
    373938176;4804768947637639327375 -76 27023236371841024;-22640926999109879120793 -77 270232\
    36369743872;317411412132747824899 -75 27023236367646720;887145238571585730979 -75 27023236\
    363452416;-1021018414201320207643 -74 27023236313120768;100912446195415 -51 27023236308926\
    464;-45470671716209 -51 27023236306829312;50121968264279 -51 27023236304732160;-9366151178\
    32656303091 -75 27023236302635008;1979448522643952948269 -77 27023236300537856;67580655407\
    00913090761 -77 27023236296343552;774428258393 -51 27023236294246400;-39775352308523214545\
    697 -77 27023234769616896;-45949038566386019871971 -77 27023234635399168;-9973005123286567\
    663857 -77 27023234631204864;2065131394980721178587 -76 27023234568290304;1804979885032373\
    0917373 -75 27023234564096000;-210857172501557 -51 27023234561998848;53452078432179212905\
    5 -75 27023234501181440;-64901213424162187418363 -77 27023234496987136;5463127623188132083\
    7377 -76 27023234494889984;-154617437298560202371 -73 27023234492792832;945642365071653795\
    5269 -76 27023234434072576;-3700780851513978230633 -74 27023234429878272;42486239848008483\
    61127 -75 27023234427781120;504510183277675371221 -74 27023234425683968;-36404598693907783\
    92475 -76 27023234423586816;24099391548390585456195 -75 27023234366963712;-288702763518955\
    57489451 -77 27023234362769408;-10057187226261813266505 -77 27023234360672256;-66827479866\
    0380361389 -77 27023234358575104;18623759177036109049733 -77 27023234356477952;-6713496099\
    485219874597 -77 27023234354380800;7207627167679222799281 -75 27023234232745984;3170968106\
    855504141267 -77 27023234228551680;-62611730382805055502487 -77 27023234226454528;92257510\
    02168390373623 -76 27023234224357376;10912558062531105011623 -75 27023234222260224;7780156\
    663467232823357 -77 27023234220163072;-1869858846511543615237 -77 27023234215968768;188216\
    377881005 -51 27023232487915520;-90153557970123 -51 27023232353697792;186162245810573 -50 \
    27023232349503488;-321175229251915 -51 27023232347406336;-37841198888581 -51 2702323234530\
    9184;131317207385285 -51 27023232286588928;-36594007904195 -49 27023232282394624;-28984217\
    475383 -48 27023232278200320;-232933350952837 -51 27023232276103168;-113731785589545 -50 2\
    7023232219480064;40226611425685 -51 27023232211091456;271573489242183 -51 2702323220899430\
    4;-18191768291399 -51 27023232018153472;-7520573504361 -50 27023232013959168;9565469105401\
    7 -50 27023232009764864;11933581682997 -49 27023232007667712;-115016906281 -46 27023232005\
    570560;28464104995097 -50 27023231999279104;-18058054173297 -49 27023230340431872;19914875\
    6649329 -51 27023230336237568;8132231817691 -49 27023230206214144;-102938681065465 -51 270\
    23230202019840;1658356209444761 -52 27023230199922688;-102680050477087 -51 270232301978255\
    36;113358363717465 -50 27023230139105280;-153984210364077 -51 27023230134910976;-134809852\
    5551109 -51 27023230130716672;179281914310579 -51 27023230128619520;-94618985880125 -51 27\
    023230071996416;286594042674885 -51 27023230067802112;-150920170663973 -51 270232300636078\
    08;-700325432350085 -51 27023230061510656;380382068950593 -51 27023230059413504;2376851160\
    425 -49 27023227987427328;62575904935225 -50 27023227981135872;21246115161777 -51 27023227\
    786100736;-28392846251297 -50 27023227784003584;-228053609185275 -51 27023227779809280;103\
    205091834779 -50 27023227775614976;-39284394242065 -51 27023227712700416;-2520780945067 -4\
    9 27023227706408960;1624232151725 -47 27023227704311808;-42906216346241 -48 27023225844137\
    984;281130705248827 -51 27023225839943680;-176056773560895 -51 27023225833652224;107907440\
    520401 -50 27023225642811392;56214477403963 -51 27023225638617088;-109066622713467 -51 270\
    23225636519936;4365297546937 -51 27023225634422784;278233987052741 -51 27023225632325632;-\
    108068690934361 -50 27023225628131328;875978965513 -45 27023225626034176;-6862554924448182\
    314116715518225 -103 27023103773114368;-252592349322062673575 -75 27023103638896640;846834\
    023829484003006836442445 -101 27023103504678912;-5256474245078722120039 -77 27023103500484\
    608;2183276253802351770315 -76 27023103496290304;3217588142034441634506339555489 -103 2702\
    3103437570048;3068832745551051823031 -75 27023103433375744;768085727877586657766640204059 \
    -103 27023103429181440;-311435652309402154326575286019 -102 27023103427084288;-93765311384\
    4195784463936112893 -103 27023103370461184;-1955833960071838218327 -75 27023103366266880;-\
    174305121619993477448607797 -96 27023103362072576;186433944836195293068903606513 -102 2702\
    3103359975424;-1086730613580991514871 -77 27023103357878272;90992765696467076751620389684\
    5 -102 27023103303352320;17021942581757427933227 -76 27023103299158016;-108315931669427420\
    0707428885609 -101 27023103294963712;-106082940972924171519443781489 -101 2702310329286656\
    0;1380790694936763510663432068461 -103 27023103290769408;-1040893989308103359718037908283 \
    -103 27023103288672256;-449897997011903306724129701145 -103 27023103169134592;-13489680317\
    35934870011 -77 27023103164940288;-856455983685699705789 -75 27023103160745984;-1027725078\
    476783920117230645971 -103 27023103158648832;113381833840027335091038775323 -100 270231031\
    56551680;935507598827137713252162007187 -102 27023103154454528;823272878802987987679 -76 2\
    7023103150260224;119892663646507977647695208867 -102 27023101491412992;2048041496294800637\
    330130753357 -103 27023101487218688;-1920792381508617957410775410101 -103 2702310135300096\
    0;319582376664385427853 -71 27023101348806656;-1518423746000497770672510031421 -103 270231\
    01285892096;2061119619271464984541116754009 -102 27023101281697792;-807313476600392131387 \
    -75 27023101279600640;-3654813306371983000480905218623 -103 27023101155868672;107328198920\
    9207012747683893405 -102 27023101151674368;-3532121131381595090710760582445 -103 270231011\
    47480064;1797980990747368593742493042751 -103 27023101145382912;-1162760744147482682345780\
    126429 -103 27023101143285760;1145697101097031873087713385909 -103 27023101141188608;-1216\
    2175295581992644345 -77 27023090753994752;-1201759247746155687771 -72 27023090749800448;63\
    46209124799081468821 -75 27023090615582720;-6448046399986589711241 -77 27023090552668160;2\
    910436531565304127821 -75 27023090548473856;4631937230319831584431 -77 27023090544279552;5\
    013157545317299143475 -77 27023090542182400;2582442639215888082507 -76 27023090418450432;7\
    124692967390955816309 -77 27023090414256128;-1382661686911991956441 -77 27023090410061824;\
    -297975116598170073813 -73 27023090407964672;-613364734123977503663 -75 27023090403770368;\
    -17241142471975998992673 -77 27023090347147264;-5069949999626573769835 -77 270230903408558\
    08;6104236089110511848735 -77 27023090336661504;-11476458320591365252593 -77 2702309028423\
    2704;-5581333638897244205143 -76 27023090280038400;7342055314828992566099 -77 270230902758\
    44096;-12431093907094305990617 -77 27023090273746944;670061721838771751351 -77 27023090269\
    552640;3426204425396911214799 -75 27023090267455488;748630010326214181377 -73 270230902653\
    58336;-44424268709159 -49 27023088606511104;41244128668119 -51 27023088602316800;601182009\
    2733 -45 27023088472293376;54108212855699 -48 27023088468099072;-170461656582627 -51 27023\
    088463904768;-400855632343217 -50 27023088405184512;-49284456234351 -48 27023088400990208;\
    -35923703747997 -51 27023088396795904;-20951630712889 -51 27023088394698752;-4538239351343\
    21 -51 27023088266772480;1993597729069 -50 27023088262578176;552507409030593 -51 270230882\
    60481024;117423742737441 -49 27023088203857920;37733976843889 -51 27023088199663616;-20816\
    798850069 -50 27023088195469312;-557941056480895 -51 27023088193372160;-32945212958783 -5\
    1 27023088189177856;217202630646795 -51 27023088187080704;-510255801666240301984022571409\
    9 -103 27023086257700864;-556919626804143424821340934399 -102 27023086253506560;-105911058\
    1419082563699066952583 -103 27023086247215104;278531077127395950451483203391 -102 27023086\
    123483136;548828120492646325007271633981 -102 27023086119288832;-3835721075945476295881084\
    56695 -102 27023086115094528;623769135342241040043274222731 -103 27023086112997376;3916302\
    9219540265531136511627 -103 27023086108803072;-187254166734793622770026364375 -101 2702308\
    5989265408;1038282031090414937473400318013 -102 27023085978779648;491120108493008733952205\
    130897 -102 27023085974585344;349556175845261395547059004941 -103 27023085970391040;204135\
    93370527 -51 27023084445761536;-378153103103955 -51 27023084110217216;751539202101021 -51 \
    27023084106022912;83929894070205 -50 27023083975999488;-16216117720007 -46 270230839718051\
    84;23769937850391 -51 27023083967610880;22733475786591 -49 27023083965513728;-233799231644\
    93 -51 27023083961319424;-31984471274546325913489 -77 27023022034518016;827453677257613967\
    3291835171603 -104 27023022030323712;1075131557430939881269 -75 27023021833191424;13275381\
    5998579761611764772599 -103 27023021828997120;882387398900440661641283213869 -104 27023021\
    822705664;46985718837680809417 -74 27023021631864832;-21582336660715624538925400331 -99 27\
    023021627670528;104105664709074367267415589369 -102 27023021621379072;-2385852641036951751\
    82466434509 -103 27023021617184768;344554266464702577761 -77 27023021615087616;16850359963\
    40135724507 -77 27023021564755968;41163412459341578828544248857 -101 27023021560561664;-44\
    2213971970503206517642179179 -102 27023021554270208;279834861454333675078922514131 -101 27\
    023021547978752;624151351607498238658059772013 -102 27023021545881600;-3531874350469507663\
    1809 -77 27023013444583424;26109595925475682866257 -77 27023013440389120;60593670766011130\
    9503 -77 27023013239062528;-10457223000938319766485 -77 27023012974821376;-531043485346509\
    9685281 -75 27023012970627072;1835605256587254473209 -77 27023012964335616;-18315721545900\
    46318229 -77 27023012958044160;4350777350917108062435 -75 27023012955947008;31011575715225\
    61271453 -75 27022961837867008;53667081938701325039 -73 27022961831575552;8303579964681922\
    33001 -76 27022961764466688;10651005609493463481467 -76 27022961630248960;-135969200590992\
    4495891 -77 27022961628151808;906622647350970314797 -77 27022961626054656;5235570686799841\
    520859 -77 27022961623957504;-35323155883738389549437 -77 27022961435213824;44974560627614\
    9903537 -73 27022961428922368;831978194300565205523 -74 27022961426825216;-829148096922400\
    5482619 -76 27022961422630912;2169432306926103109621 -75 27022961418436608;528573052345685\
    655979 -75 27022961416339456;4059118694716876309249 -75 27022957475790848;1134150960466074\
    5321791 -76 27022957469499392;-5652613168568850835403 -77 27022957467402240;78011513582298\
    48326513 -77 27022957341573120;-19757540332931126662517 -77 27022957333184512;-21510428515\
    8880597629 -74 27022957331087360;-3216305626381341943211 -77 27022957328990208;-9213806370\
    268793875081 -77 27022957140246528;23569197363823736501925 -77 27022957131857920;494998918\
    9165124331717 -77 27022957127663616;2371394287339796806597 -75 27022957121372160;533109487\
    3663293379673954935943 -103 27022143573196800;1299066007206870177108196142561 -104 2702214\
    3571099648;-1532733771408148262929870807181 -103 27022143503990784;55838033216540257243748\
    7244433 -103 27022143501893632;-3359569616984050282337405489515 -102 27022143304761344;-46\
    25729982502189639492820715 -100 27022143302664192;785538310254779874230003730323 -103 2702\
    2143300567040;74426779415665019156829407669 -98 27022143296372736;322842360218705579367877\
    719697 -103 27022143294275584;2376851160425 -49 27022128475799552;62575904935225 -50 27022\
    128469508096;21246115161777 -51 27022128274472960;-28392846251297 -50 27022128272375808;-2\
    28053609185275 -51 27022128268181504;103205091834779 -50 27022128263987200;-3928439424206\
    5 -51 27022128201072640;-2520780945067 -49 27022128194781184;1624232151725 -47 27022128192\
    684032;-19815876237287521646591 -77 27022126328315904;-1683589952055506751629 -76 27022126\
    322024448;-84362896851783819445725 -77 27022126126989312;3045842520429817338321 -76 270221\
    26124892160;-223107360612416192063 -76 27022126122795008;137901766390682360765785 -77 2702\
    2126120697856;-2633107335587570517227 -75 27022126116503552;895124922318446683 -67 2702212\
    6114406400;685682956826879995751344702797 -101 27021868695289856;-135756515947773456340840\
    8090897 -103 27021868693192704;1406678439410159056134611201599 -103 27021868558974976;1605\
    55842650354764165396588785 -102 27021868556877824;-168729818255328320298686351107 -102 270\
    21868554780672;-2648302798982021432653664456381 -103 27021868426854400;9959062254189985197\
    1315388429 -102 27021868424757248;21041934044964035634996537047 -102 27021868420562944;818\
    447230263316159653082493075 -102 27021868418465792;204982505178710229410026624197 -103 270\
    21868416368640;-15102242125139616936445 -77 27021862319947776;19716212581650487294075 -77 \
    27021862252838912;12569581476158853234779 -77 27021862118621184;235558508311396049741 -75 \
    27021862116524032;-3922395055916851524735 -77 27021862114426880;5013157545317299143475 -7\
    7 27021862112329728;-11530323481538239133309 -76 27021861984403456;39914542138368112203 -7\
    3 27021861978112000;-919490817045037693955 -76 27021861917294592;263999505497586648397 -7\
    3 27021861915197440;-13551569222989394793033 -77 27021861911003136;1144493219135558291708\
    5 -77 27021861906808832;2772509565521072989345 -76 27021861904711680;179281914310579 -51 2\
    7021860172464128;-20907107827211809593147 -77 27021860105355264;4303193975770788765977 -7\
    5 27021860103258112;2471706583672258572105 -76 27021859971137536;-19671003328246965966247 \
    -76 27021859969040384;24966721444589202802073 -76 27021859966943232;-80731347660039213138\
    7 -75 27021859964846080;-27496398327932961851063 -77 27021859836919808;2838782566791114998\
    0951 -77 27021859834822656;-5997895016597863001635 -75 27021859830628352;19919174824656341\
    8439 -71 27021859826434048;-521635753784634666738702061365 -102 27021857821556736;-9412609\
    9667803252425719313667 -101 27021857819459584;-4100126724037825502349869489 -96 2702185781\
    7362432;985174784637427447490486998199 -103 27021857616035840;1687919504720996345309282531\
    61 -102 27021857609744384;3912875754570343524026595533587 -104 27021729106755584;-56361720\
    625565763417688138169 -103 27021728905428992;-4659735417299030521083740635 -103 2702172890\
    1234688;882387398900440661641283213869 -104 27021728899137536;-238059576726777704802219946\
    983 -101 27021728771211264;-359863109061725609314549880005 -102 27021728764919808;48781457\
    4584361268918853116013 -102 27021728760725504;15999438176025 -49 22519095647797249;3961636\
    6922387 -51 22519095645700104;37962158878155 -51 22519095645700097;3435620645185 -51 22519\
    095641505793;20314496228315 -51 22519095639408648;23449175866633 -51 22519095639408641;158\
    4816857659 -49 22519095515676680;-58762419534909 -51 22519095515676673;-18593062993343 -5\
    1 22519095505190920;21074264743029 -51 22519095505190913;16278621429307 -50 22519095503093\
    761;126823431932115 -52 22519061493579777;52441970588369 -52 22519061489385984;82393783940\
    91 -50 22519061489385536;3949714071487 -52 22519061489385473;-5984271420045 -51 2251906148\
    7288328;4526602160947 -50 22519061487288321;126180188005707 -52 22519061155938816;19184461\
    837531 -52 22519061155938368;-1578525364963 -49 22519061155938312;-2202923477917 -45 22519\
    061155938305;857447645897 -51 22519061151744512;25334329689465 -49 22519061151744064;-4415\
    046500461 -52 22519061151744008;8287347186125 -50 22519061151744001;-18593062993343 -51 22\
    519061145452552;21074264743029 -51 22519061145452545;3435620645185 -51 22519061143355456;1\
    6278621429307 -50 22519061143355393;20314496228315 -51 22519061141258752;23449175866633 -5\
    1 22519061141258304;1232411070379 -51 22518545961193472;2171314375955 -50 2251854596118938\
    4;22787456685833 -50 22518545961189377;-15240950915919 -51 22518545959092232;-406232141847\
    1 -51 22518545959092225;-4507163118123 -52 22518545952800776;-2725247546697 -51 2251854595\
    2800769;-7808427761921 -51 22518545826975744;37451039894167 -51 22518545826971712;10695961\
    073553 -49 22518545826971649;73691164058131 -52 22518545824875008;36836209783227 -52 22518\
    545824874560;-21257448643313 -51 22518545824874504;-23228658529375 -51 22518545824874497;-\
    813340010603 -51 22518545822777856;-3703190832105 -52 22518545822777352;-90397777444783 -5\
    1 22518545822777345;59756806502659 -52 22518545820680704;23948053533889 -52 22518545820680\
    256;-23562660978185 -51 22518545820680193;8217379625805 -50 22518545818587136;-25714438494\
    031 -52 22518545818583104;5848562397107 -52 22518545818583048;-32022563624757 -51 22518545\
    818583041;7376723446703 -51 22518545816489984;-32443176377121 -52 22518545816485896;105019\
    88452805 -50 22518545816485889;-673020870679 -52 22518545814392832;11325529638503 -52 2251\
    8545814388800;2180559850823 -48 22518545814388737;-31519225483361 -52 22518545759862792;-5\
    4139872292505 -51 22518545759862785;21795235904213 -51 22518545751478272;7240569651293 -5\
    2 22518545751474184;-430077139797 -48 22518545751474177;2690990473319 -52 2251854574728396\
    8;-11076218176841 -51 22518545747279936;17233480373157 -52 22518545747279880;1058368780541\
    9 -49 22518545747279873;-23539025160497 -51 22518543813709824;-82224683051779 -51 22518543\
    813706240;29240957739459 -50 22518543813705736;8739668895737 -50 22518543813705729;-171989\
    23696017 -51 22518543811608584;-2108761156997 -51 22518543811608577;10063005926935 -51 225\
    18543805317121;-15748488424451 -52 22518543679492096;8287347186125 -50 22518543679488512"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "3\
    18931835853875 -52 22518543679488001;19533489873987 -49 22518543677394944;-15635060778493 \
    -51 22518543677391360;113525545465341 -52 22518543677390912;-45955193149901 -51 2251854367\
    7390856;-49802778288683 -52 22518543677390849;59994703525897 -52 22518543675294208;-158856\
    254492097 -51 22518543675293697;675603942183 -46 22518543673197056;-17510892839491 -50 225\
    18543673196545;-28986297978443 -52 22518543671103488;109249658545423 -52 22518543671099904\
    \x3b519185666607 -48 22518543671099393;15285892352815 -52 22518543669006336;27328152475742\
    1 -52 22518543669002752;43220004204581 -52 22518543669002241;-11837446931635 -52 225185436\
    66909184;4526602160947 -50 22518543666905600;13895001794403 -52 22518543666905089;-5186637\
    12873269 -51 22518477443039296;-549031161066821 -52 22518477443039233;-3050050299821198514\
    4497 -77 22518477443039232;380559344889119 -51 22518477440942592;28896904206581 -50 225184\
    77440942144;48940033525827 -50 22518477440942088;671543986561909 -52 22518477440942081;388\
    7875691070685012335 -74 22518477440942080;344256759677007 -52 22518477306724864;-458552227\
    88729 -52 22518477306724416;470933018276683 -52 22518477306724360;-456041506360643 -52 225\
    18477306724353;-5096499067938280394093 -78 22518477306724352;-13895876942477 -49 225184773\
    02530112;41850843530621 -52 22518477302530049;-4508988569297284684703 -78 2251847730253004\
    8;-17008973274927 -52 22518477174607872;-126151701979015 -52 22518477174604288;19116340464\
    725 -50 22518477174603840;118616155503915 -51 22518477174603784;-34590068797981 -52 225184\
    77174603777;-6146618829880226840415 -77 22518477174603776;1796190185875 -52 22518477172510\
    720;186212410649635 -52 22518477172507136;-35062150376391 -49 22518477172506688;1422404741\
    11499 -52 22518477172506632;203799714878791 -52 22518477172506625;-307160328103923329217 -\
    75 22518477172506624;35525950576029 -52 22518477168316416;-11048355605767 -52 225184771683\
    12832;140125368850541 -52 22518477168312384;-117970109508781 -52 22518477168312328;-895782\
    48900407 -50 22518477168312321;8402864850281844010019 -77 22518477168312320;-3672438486306\
    1 -52 22518477166219264;5848562397107 -52 22518477166215232;-57542472491993 -52 2251847716\
    6215169;-18677705543615 -52 22518477164122112;-4507163118123 -52 22518477164118528;-235923\
    19304523 -52 22518477164118024;-8754192878659 -52 22518477164118017;-10363893908375 -50 22\
    518477040386560;-376578050413669 -52 22518477040386112;-210711511333271 -52 22518477040386\
    056;-196815492839749 -51 22518477040386049;-8364084823272500504091 -77 22518477040386048;1\
    0874595030599 -52 22518477038292992;156519428250145 -51 22518477038289408;22096824596137 -\
    52 22518477038288960;179429735022595 -52 22518477038288904;103473858132541 -51 22518477038\
    288897;2560641955926121765971 -75 22518477038288896;42481648880653 -52 22518477034098688;3\
    2476022878535 -51 22518477034095104;16075317808727 -51 22518477034094656;-1353700224611 -5\
    0 22518477034094600;-49010643167971 -51 22518477034094593;-683650389747684178693 -75 22518\
    477034094592;46823274405763 -51 22518477032001536;-32443176377121 -52 22518477031997952;72\
    40569651293 -52 22518477031997504;72942137760305 -52 22518477031997448;-12906993798519 -5\
    2 22518477031997441;24925250331109 -52 22518477029904384;-25714438494031 -52 2251847702990\
    0800;17233480373157 -52 22518477029900352;-37056417063793 -51 22518477029900296;9455980274\
    1409 -52 22518477029900289;8729179838431 -51 22518477027807232;-11076218176841 -51 2251847\
    7027803200;85378132331281 -52 22518477027803137;29882622630091 -52 22518477025710080;11325\
    529638503 -52 22518477025706496;2180559850823 -48 22518477025705992;115579717210929 -50 22\
    518473215181312;547847036577127 -49 22518473215180808;107548514415911 -50 2251847321518080\
    1;49050093557353150860507 -76 22518473215180800;-1013719575323711 -51 22518472946749440;-1\
    52955747063603 -51 22518472946745856;-518486544225909 -52 22518472946745408;-2035089434148\
    43 -50 22518472946745352;-489201995857565 -50 22518472946745345;-127302782526841833710799 \
    -77 22518472946745344;605522488688295 -52 22518472944648704;-229426005599029 -51 225184729\
    44648200;180831894862571 -50 22518472944648193;4196991160447459309299 -77 2251847294464819\
    2;67056809973341 -48 22518472938360832;68615285121909 -50 22518472938356800;14267052565571\
    1 -51 22518472938356744;449515356390317 -51 22518472938356737;42679461653396704013787 -77 \
    22518472938356736;-61801186922915 -48 22518472879640576;-201616037435667 -51 2251847287963\
    6992;-503898944058479 -51 22518472879636544;553999303345069 -51 22518472879636488;31550717\
    2506447 -50 22518472879636481;-43224178427523914793657 -77 22518472879636480;-956665704306\
    09 -50 22518472877543424;525762355093127 -51 22518472877539840;-194688089972843 -50 225184\
    72877539392"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1
private theorem rightWindowLength2 :
    EN.Certificate.ReplayResidualRows.Merge00Part0761Slice002.rows.length = 512 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0761.rows.drop 1024).take 415) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0761Slice002.rows).drop 0).take 415 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.one 0 415 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0380Slice001.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge01Part0380Slice001.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge01Part0380Slice002.rightWindowLength2 (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0761Slice003.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 563
    (certificateNumeral% "116147657740046957897128719527182907111688020981005265463059021266386\
    2755097586886438841241515071172143747578731656758495034768366707258606924870503007960727\
    7501094953855293922638756078603343144628750237351085640032652677520224273399219248081773\
    6872631597496228274855063696118766469569756684199076154842633557")
    (EN.Certificate.ReplayResidualRows.Merge00Part0760.rows.take 148)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0761.rows.drop 1024).take 415) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0380Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0380Slice003



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-249149558843453 -52 2251847287753933\
    6;408882107327037 -51 22518472877539329;-20465960866141464072261 -76 22518472877539328;217\
    47696747697 -52 22518472873345536;-65494466214645 -50 22518472873345032;-161346729113283 -\
    51 22518472873345025;16146498243891807393 -72 22518472873345024;14428681518635 -52 2251847\
    2871251968;464822815726159 -51 22518472871247936;-329780495416473 -51 22518472871247880;-1\
    35111257503883 -51 22518472871247873;-60492884182302734069369 -78 22518472871247872;195282\
    476279955 -51 22518472869154816;-167373895608353 -51 22518472869150784;224903137358661 -5\
    2 22518472869150728;-41232545115605 -50 22518472869150721;70351421380764468079233 -78 2251\
    8472869150720;27446350798139 -52 22518472745419264;-121301699384443 -52 22518472745418760;\
    23968629600399 -50 22518472745418753;-13816795496773440689973 -77 22518472745418752;210216\
    692357311 -52 22518472737034240;-24811395523035 -51 22518472737030656;244491540608027 -51 \
    22518472737030208;-108870440855301 -51 22518472737030152;49248358509315 -50 22518472737030\
    145;4210829164393646136615 -77 22518472737030144;2350187875589 -51 22518472734937088;16698\
    686551475 -51 22518472734933504;-2988182065267 -46 22518472734933056;41593195963341 -50 22\
    518472734933000;-13353335244297 -48 22518472734932993;177288221000096099455 -72 2251847273\
    4932992;19018080911199 -52 22518472730739200;13895001794403 -52 22518472730738696;52693548\
    411711588306183 -77 22518470725861888;-16837981630844960347115 -77 22518470725861384;75707\
    17719443247451465 -75 22518470725861377;-1223129828094113850229233216433 -103 225184707258\
    61376;808104692937588232619 -74 22518470723768320;-1831956553170628719361 -73 225184707237\
    64288;2291904785197696774695 -73 22518470723764225;2671870827710185662269956193521 -102 22\
    518470723764224;318138904083246750831 -77 22518470721667584;-1628476128817183187623 -75 22\
    518470721667080;-44645990076581692318703 -77 22518470721667073;-26042839584254007136925883\
    16303 -102 22518470721667072;20702178199423 -50 22518443083300865;-24879643875809 -52 2251\
    8442680651776;21926874287591 -50 22518442680648192;-46232095360255 -52 22518442680647688;-\
    45170144313899 -52 22518442680647681;-1294625721121 -49 22518442678554624;-1181461542785 -\
    52 22518442678551040;-19544142562177 -52 22518442678550536;46547534395973 -51 225184426722\
    63168;30934183949085 -52 22518442672259080;-6025759561767 -52 22518442672259073;2963733994\
    9925 -51 22518442668068864;-67610179370065 -52 22518442668064832;47634216314669 -51 225184\
    42668064769;72099388296477 -52 22518442665971712;-18141824211129 -52 22518442665968128;-87\
    54192878659 -52 22518442665967624;77252343744501 -51 22518408585150465;76155986198889 -52 \
    22518408515948544;-3711632220533 -49 22518408515944449;28564227624009 -52 2251840851384729\
    7;-813340010603 -51 22518408320913408;-100458425344373 -51 22518408320909313;4413995097881\
    7 -52 22518408314621952;-11291167153163 -50 22518408314617857;38229995155823 -51 225184083\
    12524800;3445474312833 -51 22518408312520705;17444437366725 -52 22518408308330496;14806486\
    4430593 -52 22518408308326401;-673020870679 -52 22518408306233344;4391718185023 -49 225184\
    08306229249;-592079252288569 -52 22518400066523136;-43317304780081 -49 22518400066519104;4\
    806287756053 -52 22518400066519048;39874094564135 -51 22518400066519041;-26888318994763308\
    889443 -77 22518400066519040;21282104746301 -50 22518400062328832;14287019699237 -51 22518\
    400062325248;-282971602905971 -52 22518400062324744;11033268672681 -51 22518400062324737;5\
    538955359864945286905 -76 22518400062324736;303734540887575 -52 22518399995219968;-2153507\
    5319509 -49 22518399995216384;-104706429065799 -50 22518399995215880;373779874903859 -52 2\
    2518399995215873;7998863783818312550145 -77 22518399995215872;-297134088435411 -52 2251839\
    9928111104;-225913840083019 -51 22518399928107520;-15302952999271 -48 22518399928107072;63\
    681902625485 -51 22518399928107016;334427243322775 -52 22518399928107009;-3093839493761478\
    042945 -73 22518399928107008;-74309569662769 -50 22518399926013952;167858566446301 -51 225\
    18399926009920;-143207402615437 -52 22518399926009864;-650972059608961 -52 225183999260098\
    57;8592716197843912330833 -77 22518399926009856;235611698936589 -51 22518399923916800;6040\
    231073807 -51 22518399923912768;57828911378225 -50 22518399923912712;605487147476029 -52 2\
    2518399923912705;4717481724187280789559 -75 22518399923912704;591543690114925 -52 22518399\
    730978816;64617393935799 -51 22518399730975232;139946399257861 -51 22518399730974784;-1544\
    0020570169 -50 22518399730974728;-618295236060179 -52 22518399730974721;310853489487866930\
    56829 -76 22518399730974720;-4713946345861 -50 22518399726784512;-100921527102583 -51 2251\
    8399726780928;66930886144567 -52 22518399726780424;7740075629603 -48 22518399726780417;-21\
    760721887363078576369 -78 22518399726780416;-34839268886021 -50 22518399724687360;-1797038\
    7884587 -50 22518399724683776;150577717097597 -51 22518399724683272;5386646959159 -48 2251\
    8399724683265;-22109037231383280909859 -78 22518399724683264;381427995587681 -51 225183997\
    22590208;25772129140477 -51 22518399722586624;-5160273374161 -50 22518399722586176;5772203\
    9759515 -51 22518399722586120;-363876412124485 -52 22518399722586113;789150321227537200487\
    3 -75 22518399722586112;-277748287099695 -52 22518399718395904;-4123309395039 -50 22518399\
    718391872;-55915684778173 -51 22518399718391816;227882074505803 -52 22518399718391809;-186\
    57336798721828852439 -77 22518399718391808;-48210653623123 -52 22518399716298752;-16162113\
    791129 -49 22518399716295168;110245240112893 -52 22518399716294664;-57128662417629 -51 225\
    18399716294657;-5935125149459224362889 -76 22518399716294656;-272157524307931 -51 22518395\
    704446976;-256302804298495 -51 22518395704443392;-5073220835223 -51 22518395704442944;-908\
    36860395813 -50 22518395704442881;-32095689939980411229849 -77 22518395704442880;482462167\
    461787 -52 22518395700252672;-396743686667485 -51 22518395700249088;-332031665015893 -50 2\
    2518395700248584;-18855288793121 -48 22518395700248577;-780089395999654543803 -76 22518395\
    700248576;15070075937849 -47 22518395698155520;343528398943 -48 22518395698151936;-2083050\
    71946311 -51 22518395698151488;18281369081505 -51 22518395698151425;1034718322873357370784\
    9 -76 22518395698151424;1214513881901731 -52 22518395637338112;-46475480789779 -51 2251839\
    5637334528;2600399596669 -46 22518395637334024;156332658458679 -49 22518395637334017;91626\
    22604819449951185 -76 22518395637334016;755233648831027 -52 22518395631046656;914377941084\
    751 -51 22518395631043072;-68575810865857 -51 22518395631042624;11211375679407 -49 2251839\
    5631042568;-507138099006993 -51 22518395631042561;44970362429509914810777 -76 225183956310\
    42560;-269615360100659 -50 22518395628949504;61227929951173 -50 22518395628945920;-1994273\
    92508709 -51 22518395628945416;-24045208503309 -46 22518395628945409;-49371388861835406669\
    03 -76 22518395628945408;223972929003845 -52 22518395436011520;-3362989095967 -48 22518395\
    436007936;49408028746649 -51 22518395436007432;-161596568218029 -50 22518395436007425;1153\
    7920711114478292345 -78 22518395436007424;-79349323950541 -51 22518395429720064;-124139546\
    513079 -50 22518395429716480;22226752646019 -51 22518395429716032;6670027878135 -45 225183\
    95429715976;303537743620685 -51 22518395429715969;-99067749670316778713179 -78 22518395429\
    715968;-140047303620665 -50 22518395427622912;117631813564073 -51 22518395427619328;219539\
    02176641 -51 22518395427618824;206226283143837 -51 22518395427618817;-51052932693309320345\
    211 -78 22518395427618816;-265739184775479 -52 22518395421331456;-32855166551507 -51 22518\
    395421327872;10864665075771 -50 22518395421327368;49172852169341 -50 22518395421327361;-12\
    080204172908084095019 -77 22518395421327360;41899338667407 -51 22518270944870408;-80314994\
    635191 -52 22518270944870401;7921911897573 -50 22518270942773312;3839214263953 -49 2251827\
    0942773249;-74462225557193 -52 22518270938578952;3880586424047 -52 22518270938578945;30106\
    83549447 -49 22518270936481856;-12088794064669 -52 22518270936481793;-57814740001199 -52 2\
    2518270869372992;14152187975207 -52 22518270869372929;44697915472289 -52 22518268797387264\
    \x3b86525143457791 -51 22518268797386760;-60144472594351 -51 22518268797386753;33365579460\
    435 -51 22518268795289601;111411674983535 -51 22518268791095808;77252343744501 -51 2251813\
    3707243521;52281999276415 -52 22518133638041600;-3431809533847 -49 22518133638037568;-8031\
    4994635191 -52 22518133638037512;46214594785123 -51 22518133638037505;26999995210771 -52 2\
    2518133635940353;-14959858514511 -52 22518133505921024;10114656997393 -49 2251813350591699\
    2;15167948813223 -51 22518133505916936;-132166179908231 -51 22518133505916929;-17008973274\
    927 -52 22518133503823872;7921911897573 -50 22518133503819840;3839214263953 -49 2251813350\
    3819784;25253890731645 -51 22518133503819777;57044806157895 -52 22518133501726720;-1043294\
    1686625 -50 22518133501722688;3880586424047 -52 22518133501722632;-5958589777161 -50 22518\
    133501722625;9402243967917 -52 22518133499629568;-32730458810693 -52 22518133499625480;152\
    266423213159 -52 22518133499625473;-18677705543615 -52 22518133497532416;3010683549447 -4\
    9 22518133497528384;-12088794064669 -52 22518133497528328;-3303836663665 -52 2251813349752\
    8321;13339060977813 -50 22518133436715008;-11291167153163 -50 22518133436710913;1940375795\
    399 -49 22518133434617856;12854330074065 -51 22518133434613768;-11982539822737 -50 2251813\
    3434613761;2166964683429 -49 22518133430423552;-57814740001199 -52 22518133430419520;-1155\
    6472172923 -52 22518133430419464;46982516874273 -51 22518133430419457;29882622630091 -52 2\
    2518133428326400;4391718185023 -49 22518133428322305;-57253337568901129760509 -77 22518131\
    559763968;3366201210779638887135 -75 22518131559760384;-36458016924357579470453 -77 225181\
    31559759880;-10905420328124567475433 -77 22518131559759873;-83287160860603640403406582793\
    7 -100 22518131559759872;-3955563711799598541687 -76 22518131557666816;3628571018718578817\
    3945 -77 22518131557663232;21425299161541890412975 -77 22518131557662784;-7611927294069361\
    96917 -76 22518131557662721;502062761261350360110597372633 -103 22518131557662720;41330392\
    755181278214911 -76 22518131490557952;-3590067331181026432131 -75 22518131490554368;-33225\
    460925018535785797 -77 22518131490553920;-32071578133959702447575 -77 22518131490553864;27\
    099923627231158228123 -75 22518131490553857;72208193307407502569180904129 -101 22518131490\
    553856;6767591358316487866469 -77 22518131488460800;6663884207667713312663 -77 22518131488\
    457216;19114725752340182587867 -77 22518131488456712;-5385189058136645892957 -77 225181314\
    88456705;1201479347513177112821254577673 -103 22518131488456704;66796568051491516313403 -7\
    7 22518131358437376;-32029786955621344472713 -77 22518131358433792;1395511628437318817323\
    7 -77 22518131358433344;-854527668829914630477 -77 22518131358433288;-57505665896442945328\
    629 -77 22518131358433281;6494927810699581150263779136901 -103 22518131358433280;349524993\
    6516984424607 -76 22518131356340224;-10207275661730272464087 -76 22518131356336640;1294434\
    8222241987712801 -77 22518131356336192;33365579460435 -51 22518131356336136;-1954328617434\
    824845217 -76 22518131356336129;1943925263654529260543913653889 -104 22518131356336128;-21\
    020934565955479074835 -77 22518131354243072;20026119745485331833395 -77 22518131354239488;\
    -7231230633917257053167 -77 22518131354239040;23370325124913701611119 -77 2251813135423898\
    4;-52040348749208132291187 -77 22518131354238977;388678838272387036104249161417 -104 22518\
    131354238976;-23935513510201859470157 -77 22518131352145920;15559498698864113881523 -77 22\
    518131352142336;-3417838513220214130725 -75 22518131352141832;17256100143655933718833 -77 \
    22518131352141825;-7457100972865527962597228380565 -104 22518131352141824;-398028319716763\
    498463 -74 22518131350048768;1171892385286560919297 -76 22518131350045184;-294005913354474\
    716137 -75 22518131350044736;4020080177323517099023 -76 22518131350044673;-468310775017093\
    636743440893525 -103 22518131350044672;-306448609158155 -51 22518125050200576;-12365173863\
    9381 -52 22518125050200065;-28285416446547486828147 -77 22518125050200064;190055095993571 \
    -51 22518125046009856;-64597114801273 -51 22518125046006272;56992944287945 -50 22518125046\
    005768;465893748513539 -52 22518125046005761;9093188571356431925565 -77 22518125046005760;\
    146715477729935 -51 22518124915986432;378775812442279 -51 22518124915982848;46283885132450\
    5 -52 22518124915982344;-187852036566165 -52 22518124915982337;16869432870398786400723 -7\
    6 22518124915982336;9742719497489 -52 22518124913885696;-521331615485415 -52 2251812491179\
    2128;-35395651610199 -50 22518124911788544;12120444490905 -52 22518124911788040;-194611955\
    266491 -51 22518124911788033;-5024788012591812732267 -75 22518124911788032;-4885193903241 \
    -50 22518124907597824;99117337560517 -51 22518124844683264;86733212828731 -50 225181248446\
    79680;7073138291635 -48 22518124844679176;-643600619422917 -52 22518124844679169;145163729\
    62097929134659 -76 22518124844679168;-234397834546929 -52 22518124840488960;-1430416359689\
    1 -49 22518124840485376;-227965885165027 -51 22518124840484872;543204961062989 -52 2251812\
    4840484865;-23768997223274638939127 -77 22518124840484864;-93986702675841 -52 225181248383\
    88224;4363357358733 -47 22518124838387713;-12874987598137138707867 -78 22518124838387712;1\
    58019495874701 -49 22518122902716928;-90535205778245 -48 22518122902716480;33365711993235\
    7 -49 22518122902716417;-20371049526983903261787 -77 22518122902716416;-295820785216059 -5\
    1 22518122898526208;31394531252077 -50 22518122898522624;-52441567573611 -51 2251812289852\
    2176;-314630140312287 -51 22518122898522113;-15482618615003441393037 -76 22518122898522112\
    \x3b492276567195311 -51 22518122768502784;-20741082531647 -47 22518122768499200;6289808671\
    35991 -51 22518122768498752;-79453853902993 -50 22518122768498696;-160368444615365 -49 225\
    18122768498689;175686497359401128381191 -78 22518122768498688;-2116897747619 -47 225181227\
    66402048;-42734486851969 -49 22518122766401600;16502753691219 -51 22518122766401537;-35040\
    231556369054284121 -78 22518122766401536;118225742281513 -48 22518122764308480;-1063964808\
    671487 -51 22518122764304896;487768774913295 -51 22518122764304448;-51531409104463 -50 225\
    18122764304392;126532760251301 -51 22518122764304385;-10665900415725747149681 -77 22518122\
    764304384;-183210035215485 -50 22518122760114176;444614602078595 -51 22518122760110592;-21\
    355794458647 -47 22518122760110144;-46184330437997 -51 22518122760110088;11203005732677 -5\
    1 22518122760110081;-12849301955904457485515 -76 22518122760110080;-24879643875809 -52 225\
    18064851456000;61061123667255 -51 22518064851451912;-15853877281929 -50 22518064851451905;\
    29919755664393 -50 22518064849358848;355589742157 -47 22518064849354753;-782116206619 -51 \
    22518064847257608;-1294625721121 -49 22518064717238272;25253890731645 -51 2251806471723417\
    7;29637339949925 -51 22518064713043968;-45017169387141 -51 22518064713039880;1244709916004\
    33 -52 22518064713039873;-13291976932813 -51 22518064710946816;-26304399069321 -52 2251806\
    4710942721;72099388296477 -52 22518064708849664;-3303836663665 -52 22518064708845569;-2131\
    910616669941773723 -76 22518060690706432;-50880351318473264964347 -77 22518060690702848;-3\
    544923261214280719975 -73 22518060690702400;-9187111331273465719883 -77 22518060690702337;\
    -3297718542379653804716194767513 -103 22518060690702336;12840740204212729861709 -76 225180\
    60556488704;12482705035769852515529 -76 22518060556485120;9633233465579851881425 -76 22518\
    060556484672;2672097051973300614537 -74 22518060556484616;-1149075657981439097675 -75 2251\
    8060556484609;3192593746649888099934666209049 -103 22518060556484608;661736151402253867435\
    9 -77 22518060554391552;-120990105085309313879 -77 22518060554387968;-20570700916471234481\
    97 -77 22518060554387520;4925045338987182912143 -76 22518060554387457;27973999193063563290\
    3370322823 -103 22518060554387456;-29778448914123758999 -72 22518060552294400;-52294800073\
    72040688211 -77 22518060552290816;126403084175485629763 -76 22518060552290368;232357234792\
    610846773 -73 22518060552290312;-186505076379136921414619898105 -103 22518060552290304;149\
    56641943508707583221 -76 22518060422270976;-1053831751372833838885 -75 22518060422267392;2\
    220441872872855883371 -73 22518060422266944;-20651313698100512015841 -77 22518060422266881\
    \x3b2200422687143443705802922298815 -103 22518060422266880;1202769533420711995813 -77 2251\
    8060418076672;966609623795903714643 -74 22518060418073088;-7172049617020807632777 -77 2251\
    8060418072640;-23954501530167879329177 -77 22518060418072584;-1285507377915395773767 -76 2\
    2518060418072577;1422702810718637305917888253339 -104 22518060418072576;-16584541202507133\
    211717 -77 22518060413882368;-3106812985093334406389 -77 22518060413878784;702032687917889\
    839839 -77 22518060413878336;6380810314120014757999 -76 22518060413878273;-619906288065341\
    7271431274655465 -104 22518060413878272;-126011370607621 -52 18014533811437570;-2321963900\
    3169 -50 18014533811437569;12273979460297 -52 18014533803049984;55917811674381 -52 1801453\
    3803049472;1332701712535 -46 18014533803048976;142403687005891 -52 18014533803048968;-3757\
    2445762043 -52 18014533803048961;-26856142124923 -52 18014533800951936;-13176986690681 -5\
    1 18014533800951872;-13635502313177 -52 18014533800951809"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-37538372895133 -50 180144651569\
    72672;860339092941 -52 18014465156972616;-88665708647487 -52 18014465156972609;-1115102043\
    84831 -52 18014465156972608;516361143443 -47 18014465156972553;-247835971032269 -52 180144\
    65156972546;-10681534585479 -51 18014465156972545;4089778459207 -51 18014465154875520;-889\
    7131909935 -52 18014465154875464;-1838068218191 -48 18014465154875457;-2205688012755 -52 1\
    8014465154875456;34259084794653 -52 18014465154875408;13662186563195 -50 18014465154875401\
    \x3b57856890958029 -52 18014465154875400;-594324272751 -51 18014465154875394;-207078669476\
    757 -52 18014465154875393;5209205276367 -50 18014465152779264;9309732521147 -50 1801446515\
    2778753;32052062369151 -51 18014465152778752;-14664237967077 -51 18014465152778304;-442917\
    4250881 -52 18014465152778249;6817561745005 -48 18014465152778242;49578996345235 -51 18014\
    465152778241;-580596392353 -52 18014465150682112;-34136061822985 -52 18014465150681608;135\
    9952493093 -51 18014465150681601;10813827645035 -52 18014465150681600;4591102764415 -51 18\
    014465150681152;-44600046664105 -51 18014465150681104;-40163648824421 -52 1801446515068109\
    7;9786392770011 -51 18014465150681096;2724767772553 -49 18014465150681090;162303947600539 \
    -52 18014465150681089;-30706852423133 -51 18014465083573248;45635990379079 -52 18014465083\
    572744;3450299793323 -50 18014465083572737;-24390969440873 -52 18014465083572736;268647843\
    62721 -50 18014465083572352;36958606364381 -50 18014465083572288;25504796395939 -51 180144\
    65083572240;-48265076436933 -52 18014465083572233;-26971144500451 -51 18014465083572232;20\
    87002436421 -52 18014465083572226;68453836668439 -51 18014465083572225;10516087748947 -52 \
    18014465081475200;5147948944583 -51 18014465081475136;267835301471 -50 18014465081475073;-\
    170952978880657 -52 18014463009488961;27121721141771 -51 18014463009488905;-20055880560719\
    9 -52 18014463009488898;199263283318055 -52 18014463009488897;30274360359339 -50 180144630\
    05295168;9203365095879 -52 18014463005295104;-58383868659213 -52 18014463005294720;-703530\
    28015579 -52 18014463005294657;-497056293945075 -52 18014463005294656;-1627370123605 -49 1\
    8014463005294593;-8158272738463 -51 18014463003197448;3087967133439 -48 18014463003197441;\
    9025769431681 -51 18014430929355264;-7441463547115 -51 18014430929354768;-335961574387 -4\
    8 18014430929354760;-9681277070917 -49 18014430862246912;-15740872230693 -51 1801443086224\
    6408;-64913590386247 -51 18014430862246401;-11665635948143 -49 18014430862246400;-14768565\
    7268057 -52 18014430862245904;14974203452365 -51 18014430862245897;-186426394847415 -52 18\
    014430862245896;-17604287585891 -49 18014430862245890;142013283424719 -52 1801443086224588\
    9;-155303331283 -52 18014430860149249;5920363999107 -52 18014430860148745;3687921062931 -5\
    2 18014430860148744;2836021123655 -52 18014430860148738;-7415670412991 -52 180144308601487\
    37;-6048533166057 -52 18014430728029184;3271582903579 -50 18014430728028736;-793795168805\
    9 -52 18014430728028680;-8402108100819 -51 18014430728028673;-42729426723819 -51 180144307\
    28028672;17586759017213 -51 18014430728028288;92999183623417 -52 18014430728028225;2120491\
    33155 -49 18014430728028224;46770754754745 -52 18014430728028176;16459290970021 -51 180144\
    30728028168;-20727762519345 -51 18014430728028162;-340046820934849 -52 18014430728028161;1\
    040606191617 -50 18014430725932032;-10806703350129 -52 18014430725931584;54453498543461 -5\
    2 18014430725931528;127101962570169 -52 18014430725931521;62402359638499 -51 1801443072593\
    1520"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1
private theorem rightWindowLength3 :
    EN.Certificate.ReplayResidualRows.Merge00Part0761Slice003.rows.length = 381 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0761.rows.drop 1439).take 395) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0761Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Merge00Part0761Slice003.rows).drop 415).take 395 := by
  have h := PrefixCheckMain.two 415 395 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0380Slice001.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge01Part0380Slice001.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge01Part0380Slice002.rightWindowLength2
      EN.Certificate.ReplayResidualRows.Merge01Part0380Slice003.rightWindowLength3 (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 597
    (certificateNumeral% "369046069812755238372893242850594113552039035692542772574490097842768\
    3667920384136952327652627941808954643404387634490102832965005477678849188051563570051003\
    8305853177442527537389705993223904325284987628925480007194980176368728435207179474912598\
    24924146061154640058994379417432671145127621002027433362871958")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0760.rows.drop 148).take 202)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0761.rows.drop 1439).take 395) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0380Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0380Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "18339574735441 -50 18014430725931136;\
    -4582858589919 -51 18014430725931073;30207518360481 -51 18014430725931072;-19294352369047 \
    -52 18014430725931017;-43010064297071 -51 18014430725931016;153445474376791 -52 1801443072\
    5931010;-121221084350981 -51 18014430725931009;-28189843339693 -51 18014430723834880;-2711\
    236041859 -47 18014430723834376;3103698303845 -48 18014430723834369;-4837892231595 -48 180\
    14430723834368;-22706674291133 -52 18014430723833872;-70760258879137 -52 18014430723833865\
    \x3b-244208447213931 -52 18014430723833864;9209760512665 -51 18014430723833858;15699852438\
    0185 -52 18014430723833857;12285533497193 -50 18014430721737728;33762631887249 -52 1801443\
    0721737280;42317261166979 -52 18014430721737224;3184668366219 -51 18014430721737217;764433\
    2116977 -48 18014430721737216;-22010323992067 -51 18014430721736832;-10472235271313 -52 18\
    014430721736769;398984305119 -51 18014430721736768;27158367670109 -52 18014430721736712;43\
    05425472855 -51 18014430721736706;55083462499651 -52 18014430721736705;-28132151296255 -5\
    0 18014426567279168;-119456399527427 -49 18014426567278720;-1222464452581913 -51 180144265\
    67278664;-82433036037503 -50 18014426567278657;-58170055162354575023325 -77 18014426567278\
    656;254356183537239 -51 18014426567278601;-181414930446163 -50 18014426567278594;-90320448\
    65610570001105 -74 18014426567278593;-781748822014209365319377836371 -102 1801442656727859\
    2;887033897764679 -52 18014426565182464;2103794024617 -48 18014426565182016;3026822004548\
    9 -49 18014426565181960;489003922114017 -50 18014426565181953;22052497213843204731441 -76 \
    18014426565181952;79216192390849 -49 18014426565181568;92158928688983 -50 1801442656518151\
    2;-49805735393527 -48 18014426565181505;28463277935659277687725 -77 18014426565181504;1115\
    92050248141 -51 18014426565181456;52713856448027 -51 18014426565181449;8867716263016810246\
    593 -77 18014426565181448;1571412232050953 -52 18014426565181442;15539641679177419902701 -\
    77 18014426565181441;5783550653018311552409457370671 -104 18014426565181440;20064197601113\
    3 -51 18014426430964736;-223873344310629 -51 18014426430964288;72485175329077 -49 18014426\
    430964232;-106951232990361 -51 18014426430964225;-16555958092258576524093 -78 180144264309\
    64224;-159434818768845 -50 18014426430963840;301813181117335 -51 18014426430963784;1488639\
    53717499 -51 18014426430963777;-5143980371703072623417 -74 18014426430963776;1439903945527\
    39 -51 18014426430963728;-91150108368501 -50 18014426430963721;88592957827048149827097 -7\
    8 18014426430963720;-89233418308185 -48 18014426430963714;-7161777470093160627425 -78 1801\
    4426430963713;-2676197185742706618655158931071 -103 18014426430963712;-876049971843 -48 18\
    014426426769984;306559263142323 -52 18014426426769536;-96558845470833 -50 1801442642676948\
    0;-7735721569135 -49 18014426426769473;22195982168158458289455 -77 18014426426769472;-3659\
    1895839731 -51 18014426426769417;223921715865873 -51 18014426426769410;-240657859485079572\
    97945 -78 18014426426769409;15771021434411175168391871535657 -106 18014426426769408;-24798\
    609338075 -49 18014413543964680;464838367289 -51 18014413543964673;24070844609809 -52 1801\
    4413541867584;-40558761938425 -52 18014413541867521;-37055443129473 -51 13510813916594368;\
    -155385009715871 -52 13510813916594305;-270802726803199 -52 13510813916594304;188742920951\
    21 -52 13510813916594242;-100244116175623 -51 13510813916594241;-74878747148727 -51 135108\
    13916594240;-9094155235407 -50 13510813916594186;-58386608568675 -52 13510813916594185;323\
    17448264507 -52 13510813916594179;17454884539743 -52 13510813916594178;-86540358449461 -5\
    2 13510813916594177;178514851954839 -52 13510813914497104;151239876089019 -52 135108139144\
    97096;69561466178039 -51 13510813914497048;-1737334651047 -51 13510813914497041;1387845535\
    58769 -52 13510813914497040;43585692380983 -51 13510813914497033;288748772169535 -52 13510\
    813914497032;36177886259587 -52 13510813914497026;74427646419427 -52 13510813914497025;406\
    51537267823 -52 13510805326659649;575188486243 -52 13510805326659593;20217060610549 -50 13\
    510805326659586;-96878102276841 -52 13510805326659585;-58963155568015 -52 1351080532456250\
    4;23668138814385 -52 13510805324562497;-20866205489325 -50 13510805324562448;-397841672530\
    7 -48 13510805324562441;21384989610761 -50 13510805324562440;45967971503945 -52 1351080532\
    4562434;293004600080023 -52 13510805324562433"
theorem prefixPageLength : rows.length = 110 := by decide +kernel

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0761.rows.drop 1834).take 83) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0761Slice003.rows).drop 298).take 83 := by
  have h := PrefixCheckMain.one 298 83 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0380Slice001.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge01Part0380Slice001.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge01Part0380Slice002.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge01Part0380Slice003.rightWindowLength3 (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 124
    (certificateNumeral% "133911503688127964171756087089440655173774126343702428336673")
    ((EN.Certificate.ReplayResidualRows.Merge00Part0760.rows.drop 350).take 41)
      ((EN.Certificate.ReplayResidualRows.Merge00Part0761.rows.drop 1834).take 83) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0380Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0380



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0760.source ++
    EN.Certificate.ReplayResidualRows.Merge00Part0761.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(0, 512, 0), (0, 512, 0), (148, 415,
    (certificateNumeral% "116147657740046957897128719527182907111688020981005265463059021266386\
    2755097586886438841241515071172143747578731656758495034768366707258606924870503007960727\
    7501094953855293922638756078603343144628750237351085640032652677520224273399219248081773\
    6872631597496228274855063696118766469569756684199076154842633557")
    ), (202, 395,
    (certificateNumeral% "369046069812755238372893242850594113552039035692542772574490097842768\
    3667920384136952327652627941808954643404387634490102832965005477678849188051563570051003\
    8305853177442527537389705993223904325284987628925480007194980176368728435207179474912598\
    24924146061154640058994379417432671145127621002027433362871958")
    ), (41, 83,
    (certificateNumeral% "133911503688127964171756087089440655173774126343702428336673"))]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0380Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0380Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0380Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0380Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge01Part0380Slice004.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.Merge00Part0760.rows
    EN.Certificate.ReplayResidualRows.Merge00Part0761.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Merge00Part0760.rows.drop 391 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  have rightEnd : EN.Certificate.ReplayResidualRows.Merge00Part0761.rows.drop 1917 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge01Part0380Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0380Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0380Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0380Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge01Part0380Slice004.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge00Part0760.checked.append
    EN.Certificate.ReplayResidualRows.Merge00Part0761.checked).trans
    (ReplayPlan000325.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Merge00Part0760.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0761.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge00Part0760.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge00Part0761.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.Merge00Part0760.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0761.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge01Part0380
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0765Slice000



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-28852884582469 -50 27056780206931968\
    \x3b43861949479123 -51 27056780204834816;27636420571455 -51 27056780198543360;205125317460\
    381 -52 27056780196446208;71637879129977 -51 27056780009799680;-5196957026673 -51 27056780\
    007702528;-26669967096685 -51 27056779995119616;13987125625379 -49 27056779990925312;25123\
    22194365 -48 27056779988828160;41402371283607 -51 27055681175552000;74714099921517 -51 270\
    55681171357696;70317337824721 -51 27055681169260544;-9392309560333 -48 27055680569475072;1\
    22745218162099 -50 27055680565280768;26785585607951 -49 27055680558989312;-13205830143893 \
    -50 27055680556892160;115271689232789 -51 27055680554795008;9411962305913 -50 270556805506\
    00704;7057216022427 -47 27055680548503552;279180675116091 -52 27055680546406400;7681692954\
    377 -49 27055680498171904;18201737726273 -51 27055680479297536;2512322194365 -48 270556804\
    77200384;836089435773 -47 27055678411505664;8167492807933 -49 27055678409408512;4946164003\
    1911 -50 27055678403117056;66618329364301 -50 27055678401019904;68820484873321 -51 2705567\
    8398922752;-16966363975289 -51 27039188096385024;-27820888085603 -51 27039188087996416;-30\
    51005061915 -49 27039188079607808;-9872081434555 -50 27039187962167296;17630216384887 -48 \
    27039187953778688;99235842837921 -51 27039187951681536;3109661978601 -50 27039187949584384\
    \x3b-25162477790597 -49 27039187945390080;-91327792455293 -51 27039187943292928;-323110740\
    97811 -51 27039187941195776;1078804444199 -48 27039187827949568;-24789516454129 -51 270391\
    87825852416;-96689208043683 -51 27039187821658112;13617774979033 -50 27039187811172352;176\
    525798204527 -51 27039187806978048;-30907247635837 -51 27039187804880896;6112353605343 -5\
    0 27039187802783744;-858637262883 -48 27039119913779200;-36425352913381 -50 27039119645343\
    744;-28299564144087 -50 27039119643246592;182482230813909 -52 27039119636955136;1144769194\
    0535 -51 27039119511126016;-29647038102325 -51 27039119509028864;-260898450245067 -51 2703\
    9119506931712;-18496587732829 -50 27039119504834560;215356690774323 -50 27039119502737408;\
    410654912189273 -52 27039119500640256;8179137101929 -51 27039119498543104;-4597388338613 -\
    47 27039119376908288;-316165078543 -51 27039119368519680;2855251797101 -45 270391193643253\
    76;56936578869331 -51 27039119360131072;-4613661387371 -48 27039119242690560;1646915597961\
    85 -51 27039119234301952;147831554091813 -51 27039119232204800;-15593758968253 -50 2703911\
    9230107648;-10895421832145 -49 27039119225913344;-2202033242819 -52 27039119223816192;-646\
    29910570533 -51 27039119221719040;5600695877965 -49 27039119108472832;-135587356379549 -5\
    1 27039119106375680;-200770607207967 -51 27039119102181376;103852917403537 -51 27039119100\
    084224;264642132282277 -51 27039119095889920;40790907725149 -50 27039119091695616;58628483\
    51273 -49 27039119087501312;49678805062153 -51 27039119085404160;264957381282967 -52 27039\
    119083307008;231684831125 -50 27039115549605888;-194171498830371 -51 27039115079843840;128\
    359706205735 -50 27039115075649536;-108891113077345 -51 27039115073552384;-11851010525773\
    5 -51 27039115065163776;25042742636617 -49 27039114945626112;271562925994615 -51 270391149\
    39334656;-52184621883457 -51 27039114937237504;3501166384647 -51 27039114930946048;-356348\
    50304405 -50 27039114928848896;13049467466169 -51 27039114926751744;-933053700007 -49 2703\
    9114813505536;-145397870505453 -51 27039114811408384;-188420185466813 -51 2703911480721408\
    0;-36331183261083 -51 27039114796728320;160785773935729 -51 27039114792534016;-51676657120\
    1 -50 27039114788339712;33329237685095 -51 27036989542891520;-66807455916733 -51 270369895\
    40794368;-21934519745341 -49 27036989406576640;-16656735438347 -51 27036989402382336;19413\
    4855499243 -51 27036989006020608;39669195658065 -51 27036989003923456;24822925084557 -51 2\
    7036988999729152;694033666281 -51 27036988997632000;6639109135957 -51 27036988995534848;-4\
    0268921197529 -49 27036988989243392;-68042792683227 -51 27036988987146240;-38019426038331 \
    -50 27036988871802880;34755350788289 -50 27036988869705728;5577743261145 -46 2703698886551\
    1424;83402430012827 -50 27036988863414272;-108026580424169 -50 27036988861317120;-10928737\
    3848519 -51 27036988859219968;189833267523991 -51 27036988857122816;-58665498142247 -50 27\
    036988855025664;8867638674111 -51 27036988852928512;29497327250839 -49 27036988850831360;-\
    54876789366733 -51 27036988848734208;1297487214847 -48 27036988802596864;-4884835433451 -4\
    8 27036988798402560;94786942497419 -51 27036988785819648;15390891833551 -51 27036988781625\
    344;14395901182821 -51 27036988779528192;-8517949917351 -51 27036987395407872;-17207064309\
    541 -50 27036987393310720;35826126213697 -51 27036987259092992;-686084630953 -45 270369872\
    54898688;-17920924496583 -48 27036986858536960;119904702404675 -51 27036986856439808;87617\
    41428729 -50 27036986852245504;-104470931741167 -50 27036986850148352;-10756391641177 -51 \
    27036986848051200;-20958331355369 -51 27036986841759744;80232282273623 -50 270369868396625\
    92;-8901380311477 -50 27036986724319232;65205116314443 -51 27036986722222080;8814833703790\
    3 -51 27036986718027776;-12251443501329 -48 27036986715930624;-237328965926805 -51 2703698\
    6713833472;-124126265217751 -50 27036986711736320;61932209364521 -51 27036986709639168;205\
    984860583431 -51 27036986707542016;226962670965995 -50 27036986705444864;7921924916507 -5\
    1 27036986703347712;2890209433455 -51 27036986701250560;35824523865645 -50 270368521710469\
    12;-391692732360003 -51 27036851902611456;53713549041739 -51 27036851900514304;47592148247\
    553 -50 27036851894222848;436360559827 -43 27036851835502592;-121081226001881 -51 27036851\
    833405440;-76419462076603 -50 27036851829211136;69672651578603 -51 27036851827113984;-9734\
    9105095193 -51 27036851825016832;-235441436636803 -50 27036851701284864;20698553700703 -4\
    8 27036851692896256;257876938806915 -51 27036851690799104;2479890815157 -50 27036851686604\
    800;13119353804445 -48 27036851634176000;-58727306867593 -50 27036851625787392;62620078706\
    371 -51 27036851623690240;33263060193301 -51 27036851619495936;2765361205053 -48 270368516\
    17398784;253620391896753 -51 27036851499958272;-131816414115035 -51 27036851497861120;8762\
    2458940555 -51 27036851493666816;-215191773294151 -51 27036851491569664;-24414331346567 -5\
    0 27036851489472512;-166796354157375 -50 27036851485278208;103550354009881 -51 27036851483\
    181056;42577222910619 -50 27036851481083904;11781631622547 -49 27036851478986752;-26505908\
    7004873 -51 27036851365740544;16475446550059 -50 27036851363643392;-39557950800573 -51 270\
    36851359449088;117992759571573 -51 27036851357351936;113470097307587 -51 27036851355254784\
    \x3b124568998562885 -50 27036851351060480;-51775058167755 -51 27036851348963328;3591283938\
    8673 -49 27036851346866176;-1097663062673 -47 27036851344769024;-10620604603579 -51 270368\
    51342671872;-16542489860343 -49 27036851340574720;-68967195837005 -51 27036847808970752;37\
    689080457425 -51 27036847806873600;193444611713845 -51 27036847672655872;-8730380123939 -4\
    8 27036847668461568;26483476544743 -49 27036847339208704;-558719064726271 -51 270368473371\
    11552;18596661416221 -49 27036847332917248;-135555604670225 -51 27036847328722944;19604113\
    978679 -48 27036847322431488;532682748581345 -51 27036847272099840;-292458590259491 -51 27\
    036847270002688;-137583144860969 -50 27036847265808384;-78089427860305 -50 270368472637112\
    32;-3920009601739 -48 27036847261614080;1425159810387 -47 27036847255322624;5350617551308\
    7 -49 27036847253225472;-56431063959389 -51 27036847204990976;-27641854606077 -48 27036847\
    202893824;-121180955751583 -51 27036847198699520;-316452295882099 -50 27036847196602368;81\
    662915772653 -50 27036847194505216;-148651976353539 -51 27036847190310912;72083889014599 -\
    50 27036847188213760;123850239123639 -51 27036847186116608;-89910451756793 -51 27036847184\
    019456;348417646642019 -51 27036847068676096;-24966655591807 -49 27036847064481792;9444041\
    0154803 -51 27036847053996032;-49822313078253 -50 27036847051898880;75345619780225 -49 270\
    36847049801728;99360653287245 -51 27036847045607424;4138430612989 -46 27036845181239296;47\
    60589548885 -47 27036845174947840;-14338047850319 -48 27036845055410176;-95547373869963 -5\
    0 27036845047021568;-364513815879285 -51 27036845042827264;-67615665812593 -48 27036845040\
    730112;954401751312221 -51 27036845038632960;16204234918367 -49 27036845036535808;-2136457\
    071367 -48 27036783109734400;-8146264271971 -46 27036783107637248;4525711881517 -45 270367\
    83105540096;-98008130776721 -50 27036782644166656;-36265378268345 -50 27036782639972352;16\
    2996703598549 -51 27036782635778048;-56893833665749 -51 27036782627389440;58579030302883 -\
    51 27036782623195136;128065724542923 -51 27036782621097984;405106069123 -48 27035890031263\
    744;5632187347853 -48 27035889360175104;-51560937633339 -51 27035889358077952;812588939188\
    7 -51 27035889351786496;-151505215612991 -51 27035889347592192;806098997461 -50 2703588934\
    5495040;-13535976028089 -51 27035889343397888;482851545759 -44 27035889339203584;-50890491\
    345731 -51 27035889337106432;1155857950293 -49 27035889290969088;-218179540723 -46 2703588\
    9269997568;2171193972135 -51 27035889267900416;-8200868917765 -51 27035887883780096;232064\
    13158949 -52 27035887881682944;4113793645159 -50 27035887212691456;-84159309748709 -50 270\
    35887210594304;10230742654077 -50 27035887204302848;-171000570284121 -50 27035887200108544\
    \x3b-3149287211457 -50 27035887198011392;22849661162659 -49 27035887195914240;186801775381\
    7 -46 27035887191719936;24378881099905 -48 27035887189622784;34824958137051 -51 2703479038\
    1223936;3742495680881 -49 27034790043582464;6383493890783 -50 27034790041485312;2437943917\
    04871 -52 27034790033096704;2620252914553 -51 27034789848547328;13258520535837 -50 2703478\
    9842255872;-7921040688201 -51 27034789840158720;-78760808721465 -50 27034789835964416;-451\
    88802633525 -51 27034789833867264;21399127818887 -50 27034789831770112;526318902033737 -5\
    2 27034789827575808;97625728982609 -51 27034789825478656;14982211245521 -51 27034789775147\
    008;3662710682141 -48 27034789764661248;22502056567577 -50 27034789758369792;9039791909947\
    7 -52 27034789756272640;211199829806989 -52 27034788233740288;-858637262883 -48 2703478823\
    1643136;153485916669163 -51 27034787896098816;25434635537253 -51 27034787894001664;4975011\
    58939929 -52 27034787885613056;-26733326116961 -50 27034787701063680;-83046424169689 -51 2\
    7034787694772224;39970060745171 -51 27034787692675072;-427513597847071 -51 270347876884807\
    68;44128168843237 -51 27034787686383616;62186256402747 -51 27034787684286464;6548449508525\
    45 -52 27034787680092160;285032307133869 -52 27034787677995008;67378045157959 -49 27034515\
    574620160;-54911991270639 -49 27034515570425856;27043183331487 -50 27034515503316992;17983\
    50151367 -51 27034515501219840;93037337170259 -51 27034515436208128;-6929933320819 -48 270\
    34515434110976;-8750425236461 -47 27034515432013824;-77694154249689 -50 27034515239075840;\
    -281474549291609 -51 27034515234881536;111852788082589 -51 27034515232784384;8642558748376\
    3 -49 27034515230687232;283776697254957 -51 27034515226492928;-17668868220911 -50 27034515\
    224395776;43055825382853 -50 27034515167772672;-23420383100789 -50 27034515165675520;44175\
    563505203 -51 27034515163578368;13965737486581 -48 27034515157286912;9119934189691 -50 270\
    34515155189760;84443805518977 -50 27034515100663808;-92493303443157 -51 27034515098566656;\
    -1524189064375 -47 27034515096469504;-66692253637333 -49 27034515090178048;-4446611734271\
    1 -51 27034515088080896;-1237070272459 -49 27034515085983744;-109241459719923 -51 27034514\
    970640384;99773075784523 -50 27034514966446080;37078321566533 -51 27034514964348928;419838\
    0865467 -51 27034514962251776;-363033275906461 -51 27034514958057472;-79447036815699 -50 2\
    7034514955960320;21944645990989 -48 27034514953863168;288004228849247 -51 2703451495176601\
    6;31226285386053 -51 27034514949668864;59522388118187 -50 27034514947571712;-4765857598069\
    3 -51 27034514899337216;-73789054021 -45 27034514897240064;-81111271442713 -51 27034514895\
    142912;349779569167881 -51 27034514888851456;-155539278747451 -51 27034514886754304;-91255\
    6274753 -45 27034514884657152;-72593144834903 -51 27034514880462848;-16961272223135 -50 27\
    034514878365696;-234319968130365 -51 27034513427136512;54840080484693 -49 2703451342294220\
    8;334092659012593 -51 27034513355833344;-3613937406253 -50 27034513353736192;-151934535262\
    89 -49 27034513288724480;-90585516975475 -50 27034513286627328;-429704706329 -42 270345132\
    84530176;-9546950198331 -46 27034513091592192;-128653743234183 -50 27034513087397888;34051\
    298198309 -50 27034513085300736;264719632014673 -51 27034513083203584;17089534554553 -48 2\
    7034513079009280;-205512681219081 -51 27034513076912128;11840431841779 -49 270345130202890\
    24;-24949313853573 -51 27034513018191872;-608784789050469 -51 27034513016094720;-692440656\
    6023 -48 27034513009803264;29912521877833 -50 27034513007706112;11848387424227 -50 2703451\
    2953180160;241027079399819 -51 27034512951083008;-12131163216983 -49 27034512948985856;-68\
    3975060590631 -51 27034512942694400;-31634653741909 -51 27034512940597248;-12846202355499\
    1 -51 27034512823156736;59611494990545 -50 27034512818962432;8548941851917 -48 27034512816\
    865280;-561816421189049 -51 27034512814768128;-114597099574329 -51 27034512810573824;73878\
    053315599 -51 27034512808476672;84277404762477 -49 27034512806379520;145281174545123 -51 2\
    7034512804282368;48873513633833 -50 27034512802185216;4374019671221 -49 27034512800088064;\
    -5718779628021 -50 27034507118903296;303493459531257 -51 27034506917576704;-8337045101803 \
    -49 27034506913382400;-151850304366323 -51 27034506911285248;-11299034161729 -46 270345065\
    82032384;37240576846897 -49 27034506577838080;16697514393523 -51 27034506575740928;-789667\
    99934023 -51 27034506573643776;43260056308445 -50 27034506565255168;107333236768935 -51 27\
    034506514923520;5237903993619 -46 27034506510729216;-124359422275919 -50 27034506508632064\
    \x3b-76361299481473 -51 27034506506534912;-296905883887573 -51 27034506502340608;-80436083\
    215639 -50 27034506498146304;-5627298223661 -50 27034506496049152;-243628997055321 -51 270\
    34506380705792;205765480007671 -51 27034506376511488;-76360238707739 -49 27034506374414336\
    \x3b159279464308889 -51 27034506372317184;-154308572459763 -51 27034506368122880;202095168\
    55027 -51 27034506366025728;175805880928157 -51 27034506363928576;4523846956213 -45 270345\
    06361831424;29884415362905 -50 27034506357637120;-463525090239131 -51 27034506313596928;13\
    5423380839 -44 27034506307305472;9760149666585 -49 27034506296819712;238262759976021 -51 2\
    7034506294722560;-40123138255083 -49 27034506290528256;11718985802657 -49 2703450628843110\
    4;264957932879791 -51 27034504971419648;-332602866974919 -51 27034504770093056;-1113006075\
    72739 -51 27034504765898752;317148720867631 -51 27034504763801600;-2567492110183 -46 27034\
    504434548736;614070605374619 -51 27034504430354432;-9753675027323 -46 27034504428257280;-3\
    59222083824191 -50 27034504426160128;822125909704255 -51 27034504417771520;-27965550145202\
    5 -51 27034504367439872;428246617335709 -51 27034504363245568;266248089704825 -51 27034504\
    361148416;551221226217 -49 27034504359051264;127774947864709 -50 27034504354856960;3485259\
    05340407 -51 27034504350662656;128444701898205 -50 27034504348565504;-370463927511043 -51 \
    27034504233222144;271508615079661 -50 27034504229027840;-1971541911147 -48 270345042269306\
    88;257970354562375 -51 27034504224833536;54886609119939 -50 27034504220639232;-14582770973\
    91 -46 27034504218542080;-141492902845185 -51 27034504216444928;-50458483858581 -50 270345\
    04214347776;68447385067431 -51 27034504210153472;35927582216889 -51 27034497987903488;2787\
    2388964961 -50 27034497983709184;-142039946421891 -51 27034497975320576;-84931460886347 -4\
    9 27034497782382592;-142048120310711 -51 27034497778188288;97011958771549 -49 270344977739\
    93984;4668240034521 -51 27034497769799680;103418932033413 -51 27034497767702528;-455660336\
    9305 -51 27034497719468032;23281331260999 -51 27034497717370880;-20449471205217 -50 270344\
    97706885120;6895957020895 -50 27034497700593664;25735341087785 -51 27034497698496512;53713\
    549041739 -51 27034378068557824;279882382510127 -51 27034378064363520;47592148247553 -50 2\
    7034378062266368;-25577769948553 -51 27034378001448960;-90008991986033 -50 270343779951575\
    04;626999758400319 -52 27034377993060352;-32608695866779 -51 27034377800122368;13008751794\
    6663 -51 27034377793830912;-2731266576149 -45 27034377791733760;171403823724635 -52 270343\
    77785442304;7896460826093 -51 27034377733013504;-192050735683963 -51 27034377726722048;-19\
    212238260653 -51 27034377724624896;-10780628820441 -49 27034377718333440;78613673640351 -5\
    1 27034377716236288;-653332935587 -51 27034377598795776;-81855568976659 -51 27034377594601\
    472;-116801280799599 -51 27034377592504320;11777006798525 -51 27034377590407168;-372119658\
    70657 -49 27034377584115712;215576189143007 -51 27034377582018560;105957825136271 -50 2703\
    4377579921408;2765361205053 -48 27034377577824256;-11857238842679 -51 27034377531686912;14\
    2707374030079 -50 27034377525395456;-44688129685211 -49 27034377523298304;-36048786309015 \
    -51 27034377517006848;16174012029355 -50 27034377514909696;52580856013259 -51 270343775107\
    15392;501897288632321 -52 27034377508618240;-11682124543221 -51 27034377464578048;-1360917\
    43157169 -50 27034377458286592;13107327877 -46 27034377456189440"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "62716981785325 -51 270343\
    77449897984;-31990302599937 -50 27034377447800832;47030356965641 -50 27034377443606528;-13\
    6249228619871 -51 27034377441509376;96154961186939 -51 27034377439412224;802797948436173 -\
    51 27034375845576704;-776397044135179 -51 27034375577141248;15854707999193 -49 27034375570\
    849792;312100795847827 -51 27034375568752640;593996746956517 -51 27034375447117824;-173797\
    74060253 -51 27034375442923520;86469999231919 -51 27034375436632064;44357263367463 -50 270\
    34375434534912;399081233341033 -50 27034375432437760;-109530565019943 -51 2703437537581465\
    6;2271450789839 -47 27034375367426048;85231617106147 -49 27034375363231744;27601037809235 \
    -49 27034375361134592;3414379256831 -49 27034373974917120;202761768487463 -50 270343737735\
    90528;10211460668647 -49 27034373769396224;6420653110181 -51 27034373767299072;83152675573\
    967 -51 27034373706481664;-303899715210571 -51 27034373700190208;-111996425111457 -51 2703\
    4373505155072;88540797677483 -49 27034373498863616;-93355850123739 -50 27034373496766464;-\
    35153205326881 -50 27034373490475008;2459702890395 -50 27034373438046208;-739111794062301 \
    -51 27034373431754752;-196331993687735 -51 27034373423366144;35423132801885 -51 2703437330\
    3828480;60682817302983 -51 27034373299634176;-495881678184125 -51 27034373297537024;312823\
    265806091 -51 27034373295439872;11545996496755 -48 27034373289148416;-543738437869 -47 270\
    34373287051264;-36021095657905 -50 27034373284954112;55038368260617 -51 27034373282856960;\
    63377194587991 -51 27034373169610752;4696466492589 -51 27034373163319296;-70650541691937 -\
    51 27034373161222144;-115727184138477 -51 27034373154930688;-279922623127 -47 270343731528\
    33536;37799675770389 -49 27034373148639232;-100341038081731 -51 27034373144444928;-2050371\
    278475 -48 27034371827433472;6678409141265 -51 27034371290562560;207304935314135 -51 27034\
    371275882496;27217635718175 -49 27034371156344832;-68552200380373 -51 27034371152150528;66\
    338149113715 -50 27034371150053376;6006353370225 -47 27034371141664768;23409281767191 -50 \
    27034371139567616;-402401044565631 -51 27034371137470464;365572124446879 -51 2703437113537\
    3312"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

theorem checked : ReplayPlan000325.merge 735
    (certificateNumeral% "268993102206018045389856801658992317568974252362096747083408963692805\
    9194525481440132300624440842636468783895802754708682200874698221259772297094075388424594\
    0118592319732821589797749751812539699049886171410181589280218116205837211143410122916517\
    348002824947832929415424784540967061032765252684835542357")
    (EN.Certificate.ReplayResidualRows.BlockSource109Upper.rows.take 262)
      (EN.Certificate.ReplayResidualRows.BlockSource110.rows.take 473) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0765Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0765Slice001



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-5996646056085 -49 27034360821579776;\
    58161453846351 -48 27034360813191168;-28811175909897 -49 27034360553144320;-9561975228906\
    1 -50 27034360548950016;-195656732548767 -50 27034360544755712;46512631043263 -51 27034360\
    536367104;-8590431067581 -47 27034360418926592;-99403268050655 -51 27034360414732288;-2283\
    25434323519 -51 27034360410537984;-250740101659665 -51 27034360404246528;117097243336879 -\
    50 27034360402149376;229870987109385 -51 27034360397955072;-1153215474943 -47 270343603434\
    29120;4256174696547 -47 27034360335040512;-128573221729175 -51 27034360330846208;662777717\
    22583 -51 27034360328749056;-233471534545345 -51 27034360284708864;11492749738747 -48 2703\
    4360280514560;-45163199532859 -50 27034360278417408;137289986259295 -51 27034360276320256;\
    221718942227783 -51 27034360270028800;218471127747713 -51 27034360267931648;-1567841483884\
    19 -51 27034360263737344;-4710871177143 -48 27034360261640192;122820725047661 -50 27034360\
    259543040;-76220765380661 -50 27034356258177024;-58272707983403 -50 27034356253982720;-955\
    47373869963 -50 27034356115570688;4138430612989 -46 27034356109279232;-72138637651389 -50 \
    27034356107182080;4760589548885 -47 27034356102987776;-247968399912479 -51 270343559855472\
    64;18868573979385 -50 27034355983450112;954401751312221 -51 27034355972964352;-19832402559\
    8983 -50 27034355968770048;16204234918367 -49 27034355964575744;-311749079263465 -51 27034\
    292236320768;429015289546313 -51 27034292232126464;876879340581 -50 27034292165017600;1083\
    70531539949 -52 27034292162920448;-59439460329113 -50 27034291632340992;3677366419297 -51 \
    27034291628146688;-7820205903969 -51 27034291626049536;-79532433307591 -50 270342916113694\
    72;543792288336633 -52 27034291609272320;30139800552933 -50 27034291561037824;297147569791\
    79 -50 27034291558940672;143857078953273 -50 27034291548454912;9338906971095 -50 270342915\
    42163456;79928099655285 -50 27034223311323136;-152840509165823 -51 27034223305031680;-2120\
    68958695669 -51 27034223181299712;21280438120263 -49 27034223170813952;-45314610093773 -5\
    1 27034223168716800;1798350151367 -51 27034223166619648;41063982057689 -51 270342231037050\
    88;1033395533401 -49 27034223099510784;76214847702233 -51 27034222841561088;-3542989169173\
    9 -51 27034222839463936;-90057778428207 -51 27034222835269632;57092971315355 -51 270342228\
    31075328;99549607341467 -51 27034222828978176;16459286174325 -49 27034222822686720;-803745\
    26734341 -51 27034222820589568;11848387424227 -50 27034214658473984;-186155888648499 -50 2\
    7034214654279680;-234319968130365 -51 27034214652182528;282447220068791 -51 27034214647988\
    224;54840080484693 -49 27034214645891072;-1125432087751 -47 27034214591365120;-35301884900\
    809 -51 27034214578782208;-774292708763 -48 27034214576685056;-20073838633121 -50 27034214\
    524256256;-91110717494365 -51 27034214511673344;-15359180978279 -51 27034214509576192;-423\
    47437538543 -51 27034214255820800;-110237499383643 -51 27034214249529344;186214976970731 -\
    51 27034214243237888;-7709353140943 -51 27034214241140736;-11246591040363 -50 270342142390\
    43584;46177566509701 -50 27034214232752128;-20840374068121 -49 27034214230654976;774898697\
    0395 -51 27030391858659328;128927298775715 -51 27030391856562176;-29349920624403 -50 27030\
    391850270720;-86961711587799 -51 27030391848173568;-127848658556671 -51 27030391728635904;\
    2761746708351 -46 27030391713955840;27521624940061 -51 27030391711858688;-12121885399399 -\
    51 27030391709761536;-4011544644590089271979 -74 27030323413909504;790746587369609856717 -\
    77 27030323411812352;710641844397740998573 -76 27030323407618048;9310305463582233616247 -7\
    7 27030323405520896;2822643992217158515235 -75 27030323139182592;8326907426304630978123 -7\
    6 27030323137085440;-115008562268811 -52 27030323130793984;-30147873694793 -51 27030323128\
    696832;-3800426620773863214203 -75 27030323009159168;817453295608909641499 -76 27030323002\
    867712;876338765985 -46 27030322994479104;3186016780637 -49 27030322992381952;155096829285\
    567 -52 27030322990284800;616835249685659036541 -76 27030319320268800;-1002257006463879045\
    279 -75 27030319318171648;-2849266484660510811169 -75 27030318850506752;641407437745134181\
    9573 -76 27030318848409600;606196477847483872713 -77 27030318844215296;7229570579462437334\
    97 -76 27030318842118144;-26701296295589885131577 -77 27030318835826688;525181076809837462\
    6061 -77 27030318833729536;3282262530958698567143 -77 27030318714191872;137835119304462401\
    31915 -77 27030318699511808;5363565426769 -50 27030318695317504;-1766799764624278084547355\
    0885 -99 27030316696731648;707393976386137035698436259077 -103 27030316688343040;136614211\
    909311723221030744907 -102 27030316686245888;33756770025959 -51 27025994288201728;47858555\
    57275 -50 27025994286104576;90460585943895 -50 27025993950560256;79093050313747 -51 270259\
    93948463104;54559138659913 -52 27025993940074496;-221865451984957 -51 27025993818439680;21\
    8886584613251 -51 27025993816342528;15608409022903 -51 27025993814245376;-347177664344939 \
    -51 27025993812148224;26098755901105 -50 27025993810051072;21570460366979 -50 270259938058\
    56768;301742658259733 -52 27025993803759616;-20995225233581 -48 27025993801662464;-1321794\
    2050869 -51 27025993749233664;-64281500128819 -49 27025993747136512;-75554916829831 -48 27\
    025993742942208;-30723200309213 -50 27025993740845056;60729049798355 -50 27025993738747904\
    \x3b574869688963243 -51 27025993734553600;92092760278329 -51 27025993732456448;20005715043\
    125 -50 27025993682124800;66821966387057 -50 27025993671639040;51492795683761 -50 27025993\
    667444736;51471171551699 -51 27025993665347584;12176933970223 -52 27025993663250432;200977\
    112910911 -52 27025992140718080;-3461022614603 -50 27025992138620928;194596431008842181984\
    41 -76 27025991803076608;-156213392995587059841 -76 27025991800979456;74543723911532306689\
    65 -76 27025991792590848;-25704221011886868951839 -77 27025991670956032;439459477975569961\
    9093 -77 27025991668858880;-12370557785293243519823 -76 27025991666761728;-536123127582980\
    48780149 -77 27025991664664576;-3747309684022171499177 -76 27025991662567424;-804702534285\
    526879915 -77 27025991658373120;6779154801506673202887 -77 27025991656275968;1618451566724\
    7206712149 -77 27025991654178816;-60115859354647 -51 27025991601750016;1991309680007303274\
    561 -76 27025991599652864;-20313399694503386056937 -76 27025991595458560;-10373718672807 -\
    49 27025991593361408;12035525149110506916391 -77 27025991591264256;1148824181140565725490\
    3 -76 27025991587069952;239693169079261 -52 27025991584972800;-1021548344941670847669 -76 \
    27025925568724992;1133843355191146266625 -73 27025925566627840;-11408462805703788528833 -7\
    7 27025925499518976;322480313466041 -51 27025925497421824;-41352359473681391004823 -77 270\
    25925367398400;-640657267186876869175 -73 27025925365301248;-9138158174843917202739 -76 27\
    025925363204096;494544210725831077123 -77 27025925361106944;20818783020829663497163 -77 27\
    025925359009792;48814289372057 -51 27025925231083520;-96888971560333 -51 27025925228986368\
    \x3b130947965060739 -51 27025925224792064;64272594327597 -51 27025925220597760;-2381525139\
    12969989545 -71 27025925098962944;10966749643024761463531 -77 27025925096865792;-322742988\
    6874644595673 -77 27025925094768640;-24861562650388587233487 -77 27025925092671488;1577685\
    5885747975430431 -77 27025925090574336;-2106377620317 -46 27025925086380032;-1489255688907\
    69 -51 27025925084282880;92560813498641 -51 27025925082185728;-537385221377761307089 -76 2\
    7025925029756928;-10213890138080892345171 -77 27025925027659776;-17440374892727050788149 -\
    76 27025925023465472;-23238121000377 -51 27025925019271168;327294060755397 -51 27025925015\
    076864;-27084862345167 -51 27025925012979712;-6811540075399063547935 -77 27025924962648064\
    \x3b-1890477190112009710325 -77 27025924960550912;23570583549494626730173 -77 270259249563\
    56608;56106206326445 -51 27025924952162304;-200976107920509 -51 27025924947968000;-7140010\
    6174979 -50 27025924945870848;-35744245251517 -49 27025924943773696;362023535833713847671\
    1 -76 27025923421241344;6164845847420129156659 -75 27025923419144192;835620149916204316868\
    1 -77 27025923352035328;577366600674024804423 -74 27025923349938176;-203150711098002576476\
    01 -76 27025923219914752;4255936408468883507223 -77 27025923217817600;31103258645292145556\
    079 -77 27025923215720448;662417801212085924925 -74 27025923213623296;-1819098939014891877\
    69 -76 27025923211526144;63409281746135657549 -75 27025923083599872;2254897268808635266017\
    3 -77 27025923081502720;-6605929825940668832619 -77 27025923077308416;-4396928307815796387\
    39 -74 27025923073114112;5261704826429236426153 -75 27025922951479296;18470657920741399632\
    263 -77 27025922949382144;2077062361108484225985 -74 27025922947284992;-143099942201761704\
    1563 -73 27025922945187840;1179142451840836714533 -73 27025922943090688;-23083453615369808\
    80543 -76 27025922938896384;-12450606976635911368937 -76 27025922936799232;147070042003737\
    21599599 -77 27025922934702080;-17236849911516202516881 -77 27025922882273280;155193731661\
    43737321453 -77 27025922880176128;28484410177308866760189 -77 27025922875981824;2497566482\
    3331550314775 -77 27025922871787520;23871865343678432698747 -76 27025922867593216;-1110680\
    84713 -48 27025922865496064;6932676537221425420521 -76 27025921273757696;55815738485781709\
    58697 -76 27025921271660544;-840673493969049617783 -73 27025920936116224;-366416701674401 \
    -51 27025920934019072;14435995791335 -46 27025920925630464;-44388705987975146467923 -77 27\
    025920803995648;-2783907237121504162985 -76 27025920801898496;-23273995197189703330353 -7\
    7 27025920799801344;1416073172915097727199 -76 27025920797704192;-16226872016977492671941 \
    -77 27025920795607040;3796104060539664200711 -77 27025920791412736;355131852005351849627 -\
    75 27025920789315584;6334410753477319975531 -75 27025920787218432;11083085066647397436469 \
    -77 27025920667680768;-917134332395039030059 -75 27025920657195008;948681679271275771775 -\
    74 27025920653000704;-11037838532441 -51 27025920648806400;-47431708260001566239455694037 \
    -102 27025918788632576;-983011581524559316245096839895 -103 27025918786535424;-19994345968\
    9715017732227595005 -102 27025918778146816;902752134680305906362672208461 -103 27025918652\
    317696;310786799682830617321325476443 -102 27025918650220544;61483671546943860474663061617\
    3 -102 27025918643929088;-18911152049539730536168603209 -103 27025918641831936;10455965226\
    0414478758101303961 -100 27025918639734784;25903713740565 -51 27025719343185920;-222895501\
    589699 -51 27025719338991616;-191319013806005 -51 27025719208968192;1131750496173 -48 2702\
    5719206871040;74655578117709 -51 27025719204773888;68640917465 -48 27025719200579584;23795\
    289409645 -51 27025719137665024;78002049445347 -51 27025719133470720;30846762865433 -50 27\
    025719131373568;99301169526137 -51 27025719007641600;-200266497247131 -51 2702571900554444\
    8;58639462330659 -50 27025719003447296;-233608327000849 -50 27025718999252992;-27582387220\
    4169 -50 27025718997155840;26696744804933 -51 27025718995058688;-48760509286289 -49 270257\
    18992961536;-21934461435719 -50 27025718936338432;-42240592958197 -51 27025718932144128;-9\
    0496313987839 -49 27025718930046976;674897441374775 -51 27025718925852672;137170176858625 \
    -51 27025718923755520;7327496442197 -51 27025718806315008;-114637257277203 -51 27025718804\
    217856;11288776996905 -51 27025718802120704;2080986977715 -46 27025718797926400;-122715051\
    944637 -51 27025718795829248;320958662530657 -51 27025718793732096;79470586247801 -50 2702\
    5718791634944;157825626359275 -50 27025718789537792;-20661013540059 -50 27025718787440640;\
    116007280505135 -51 27025718785343488;-27595203630847756178497 -77 27025715182436352;19623\
    253813873091878857 -76 27025715115327488;5328241185593543085165 -77 27025715113230336;4649\
    1229335217 -51 27025715048218624;-76823524595123 -49 27025715046121472;10394045052139 -51 \
    27025715044024320;-2919529247555417649443 -75 27025714914000896;-938940066681673125515 -7\
    5 27025714911903744;111384072997457 -50 27025714909806592;57635103193797 -51 2702571490561\
    2288;-2188298058588572768625 -74 27025714846892032;-8467415846459769011465 -76 27025714844\
    794880;-442246722725301 -51 27025714842697728;18035221246203 -49 27025714838503424;1697376\
    659019 -49 27025714836406272;948445138336065282613 -76 27025714779783168;-1787297590439529\
    6509283 -76 27025714777686016;31757131195127 -51 27025714775588864;3395378289930802552881 \
    -76 27025714771394560;-25071684364116057994909 -76 27025714769297408;629479846420943 -51 2\
    7025714767200256;-46468565626576967723583 -77 27025714712674304;-51877960977400285225965 -\
    77 27025714710577152;44419383415793 -51 27025714708480000;-18310804357015111872657 -76 270\
    25714704285696;-27877422178813982077035 -77 27025714702188544;2718287029775840685575 -75 2\
    7025714700091392;-18600263232380660143435 -77 27025714697994240;-3982101008357287328355 -7\
    6 27025714645565440;-6766882069112631609417 -75 27025714643468288;229388411351907 -51 2702\
    5714641371136;12006903193810368874447 -76 27025714637176832;-269795720111154936735 -73 270\
    25714635079680;-25477811625553826636449 -77 27025714632982528;54497197877168479258185 -77 \
    27025714630885376;26389475022680900004937 -77 27025714628788224;-1050300862903506552477 -7\
    5 27025714511347712;4014947459249162081743 -75 27025714509250560;-7853900034983 -47 270257\
    14507153408;-129127370186039 -51 27025714502959104;-84196748195499 -50 27025714500861952;-\
    10738864717084488171091 -77 27025714498764800;11382305115889482044153 -76 2702571449666764\
    8;18946338818008140991811 -77 27025714494570496;191405427417455 -51 27025714490376192;-114\
    0448155559715217033 -72 27025712896540672;-4598571275106498946347 -74 27025712766517248;-3\
    3888552162197001049599 -77 27025712764420096;-4313183553765473028915 -76 27025712762322944\
    \x3b1421141948090758567947 -76 27025712758128640;-36424585638693486960453 -77 270257126952\
    14080;-4796629127309314049391 -74 27025712691019776;43821852028049889323223 -76 2702571256\
    5190656;-1345926273991829834661 -73 27025712563093504;-541974859640544502809 -77 270257125\
    60996352;32256974227983631406385 -77 27025712556802048;31144800954648714794385 -77 2702571\
    2554704896;1787297083345482891819 -77 27025712552607744;11751288825612384939537 -76 270257\
    12550510592;-15687137779499370590961 -77 27025712493887488;1451414061483872189631 -72 2702\
    5712489693184;33420911913998833685355 -77 27025712487596032;-31638154715725166754543 -77 2\
    7025712483401728;934086857569415322669 -76 27025712481304576;-78966799934023 -51 270257104\
    17707008;-65368218961177 -51 27025710413512704;-2250316483635 -45 27025710409318400;-31986\
    31058181 -49 27025710405124096;43260056308445 -50 27025710403026944;-178632566864719 -51 2\
    7025710214283264;33053469732195 -48 27025710203797504;-3702224936983 -47 27025710201700352\
    \x3b-167511745673429 -51 27025710197506048;81082159536825 -50 27025710195408896;4822749076\
    3729 -51 27025650623709184;159346751474961 -51 27025650619514880;-31017773630305 -49 27025\
    650489491456;-150313894049309 -51 27025650487394304;-359664954283807 -51 27025650485297152\
    \x3b170460101335201 -50 27025650481102848;-95417793794189 -50 27025650288164864;7666486925\
    0867 -51 27025650286067712;-56201788746661 -50 27025650283970560;-24461010692203 -47 27025\
    650279776256;29558133874635 -50 27025650275581952;55034817557277 -51 27025650273484800;-15\
    9668612498833 -51 27025650216861696;291206364879631 -51 27025650212667392;75103183786797 -\
    51 27025650206375936;386628980638147 -51 27025650204278784;-6260101212693 -49 270256500868\
    38272;-30080863587127 -49 27025650084741120;-48989479882009 -51 27025650082643968;-9199953\
    2921683 -51 27025650078449664;388881973290347 -51 27025650074255360;-32288188408291 -49 27\
    025650072158208;-262153501284881 -51 27025650070061056;108817098235259 -51 270256500679639\
    04;24972497791045 -50 27025650065866752;-72315750969857396122485 -77 27025646462959616;334\
    99101486982712554155 -77 27025646395850752;-11867295339616137558501 -76 27025646393753600;\
    -60354637571393 -51 27025646326644736;41262534693917 -51 27025646324547584;125167260094799\
    79681849 -77 27025646194524160;26348703575170137185945 -77 27025646192427008;-339661215753\
    19 -49 27025646190329856;4176315207689 -47 27025646186135552;4086591622489995787623 -75 27\
    025646060306432;-10277906436931245635899 -77 27025646058209280;-195253980038951 -50 270256\
    46056112128;22092158655020442915451 -77 27025646051917824;176413484257067 -49 270256460477\
    23520;49911914495539976691969 -76 27025645993197568;1121491116287662136763 -75 27025645991\
    100416;-794618041278701 -51 27025645989003264;261679957738119162923 -72 27025645984808960;\
    24531055147446086351315 -76 27025645980614656;-963880501761958763763 -75 27025645978517504\
    \x3b5130092760003748516467 -77 27025645926088704;-976875293933211122703 -76 27025645923991\
    552;-20371217873207 -51 27025645921894400;-33613187609212344306639 -77 27025645917700096;-\
    12172861067937631508181 -77 27025645913505792;3652867918232815631217 -75 27025645911408640\
    \x3b3236684563243515584505 -74 27025645909311488;7604380270819889832639 -76 27025645791870\
    976;9828457279417933654977 -75 27025645789773824;-175766553787871 -51 27025645787676672;-4\
    764153450945 -51 27025645783482368;21004370625400311444313 -77 27025645779288064;684144173\
    8907014683035 -77 27025645777190912;14626348925585972146407 -76 27025645775093760;87889649\
    28305 -49 27025645770899456;614098558732130974523378601153 -103 27025644177063936"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-4915764\
    87622432551380501731089 -101 27025643845713920;2028386770469625037589248048281 -103 270256\
    43843616768;-9991942685797695961941584163 -102 27025643841519616;6743003097048172520215509\
    33129 -102 27025643837325312;-315338130438985070097929743131 -103 27025643833131008;-32330\
    791828852532497556919117 -101 27025643831033856;14183617972925353693799769165 -101 2702564\
    3774410752;-1027802085888891898200957320889 -103 27025643763924992;10886723686639675341699\
    8175549 -103 27025643761827840;319597885666557 -51 27025642033774592;-19521708022099 -48 2\
    7025641899556864;-359222083824191 -50 27025641897459712;269301627145737 -51 27025641895362\
    560;822125909704255 -51 27025641891168256;218817359676013 -50 27025641696133120;3909571764\
    41903 -51 27025641694035968;-34743965378101 -49 27025641689841664;14632517915235 -47 27025\
    641685647360;148738567445133 -51 27025641496903680;63299230633127 -49 27025641494806528;75\
    75297752989 -46 27025641492709376;-14696383065111 -49 27025641488515072;249070851002319 -5\
    1 27025641484320768;68568287358673 -51 27025641482223616;-15557999008531 -48 2702564147802\
    9312;23374445215449 -50 27025641475932160;-99365135012843 -51 27025444331061248;4964322829\
    111 -49 27025444328964096;-267047027773 -49 27025444324769792;4785855557275 -50 2702544432\
    2672640;-25277419947175 -50 27025444255563776;237477207137293 -51 27025444188454912;-88070\
    1706843 -44 27025444186357760;-230478725158669 -51 27025444056334336;55221328097615 -49 27\
    025444054237184;-95018366996627 -51 27025444052140032;-45724485743023 -50 2702544405004288\
    0;-91666967037151 -51 27025444047945728;-153832764685375 -51 27025444045848576;21630618578\
    25 -49 27025443926310912;10819856771807 -51 27025443920019456;-16257597984901 -51 27025443\
    917922304;3627054914459 -46 27025443915825152;77429893027187 -51 27025443911630848;5771866\
    921385 -50 27025443909533696;-691621088035 -48 27025443907436544;-5070565769939257414837 -\
    76 27025440237420544;518734399366684295169 -73 27025440235323392;-428327634337114197417 -7\
    1 27025440036093952;-442777884976434535701 -77 27025440033996800;-21967529036555 -49 27025\
    440029802496;384489686139 -51 27025440027705344;3101186714414581192239 -76 270254399668879\
    36;-15670176490471 -50 27025439960596480;-62371355331293 -50 27025439958499328;-1365887455\
    7628753052865 -77 27025439899779072;34902916134623867616295 -77 27025439893487616;97046479\
    24052728030381 -77 27025439891390464;-35096352530273242033303 -77 27025439767658496;343332\
    517995789358537 -73 27025439765561344;-12176985408570823426255 -77 27025439761367040;15901\
    475142643787047199 -77 27025439759269888;-4581924428615461461301 -76 27025439757172736;-47\
    05828781320195437875 -76 27025439755075584;-17730405759538376053501 -77 27025439752978432;\
    11490315506031089355723 -77 27025439750881280;11773030763184822669281 -77 2702543963134361\
    6;153026305423613 -51 27025439625052160;-85753684199885 -50 27025439622955008;119488542614\
    38244263179 -77 27025439620857856;4949758708708211015869 -77 27025439616663552;-8861851174\
    191 -49 27025439612469248;-2678862153427413394623 -75 27025437888610304;124550063452030046\
    8947 -75 27025437886513152;6286424565644070536871 -76 27025437882318848;445866970367629581\
    4707 -75 27025437880221696;-17774055563685180719505 -77 27025437813112832;8191166142766069\
    81335 -76 27025437746003968;1602102876923878831593 -76 27025437743906816;-8316009577422611\
    182005 -76 27025437613883392;-14507916477099165172251 -77 27025437611786240;10180264292702\
    54884791 -73 27025437609689088;509058667550073072159 -75 27025437607591936;544942223094545\
    3080887 -77 27025437605494784;3909938144529754198839 -77 27025437603397632;27872388964961 \
    -50 27025427218300928;-142039946421891 -51 27025427212009472;-96328861841545 -50 270254271\
    51192064;82876111096209 -50 27025427144900608;-4358050414265 -49 27025427077791744;-326043\
    0221543 -51 27025427075694592;25735341087785 -51 27025427073597440;35927582216889 -51 2702\
    5427010682880;32971824402151 -51 27025427008585728;15782492524131 -51 27025427006488576;-5\
    084773973359 -49 27025426876465152;23281331260999 -51 27025426872270848;-11733370376687 -5\
    0 27025426870173696"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

theorem checked : ReplayPlan000325.merge 665
    (certificateNumeral% "164370962984905679809134672732754235635272889540342387281727913368132\
    4367583479359328106727075705321458767970804685958843357858613468243990949874502174295750\
    5686421299671301507981092028399238870886538058956561864066276809120043230678461552223159\
    917969628979487117869818125578166720900038481237")
    ((EN.Certificate.ReplayResidualRows.BlockSource109Upper.rows.drop 262).take 261)
      ((EN.Certificate.ReplayResidualRows.BlockSource110.rows.drop 473).take 404) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0765Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0765Slice002



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-180039944264449 -51 2702542674853888\
    0;-142048120310711 -51 27025426746441728;64259602654523 -49 27025426742247424;770981390003\
    41 -50 27025426740150272;16392805282601 -50 27025426738053120;-17371398862157 -50 27025426\
    735955968;-15733266301869 -51 27025426731761664;-149528037966161 -51 27025426729664512;103\
    418932033413 -51 27025426727567360;-99980711829165 -50 27025423057551360;264957932879791 -\
    51 27025423055454208;-168641235935807 -50 27025422921236480;-19927417069119 -50 2702542285\
    6224768;58961412478251 -51 27025422854127616;-42738695552105 -51 27025422849933312;3767912\
    0983461 -51 27025422847836160;231847247068039 -51 27025422789115904;-195782139726585 -50 2\
    7025422787018752;4376229498591 -45 27025422782824448;-345420894216499 -51 2702542278072729\
    6;139734799942085 -50 27025422778630144;39594637270415 -49 27025422722007040;-256749211018\
    3 -46 27025422719909888;4773432029867 -51 27025422715715584;176435886022593 -51 2702542271\
    3618432;-43285434840483 -49 27025422711521280;-64047989937139 -51 27025422587789312;-79694\
    077793695 -51 27025422585692160;-49615026896469 -51 27025422581497856;98199685133835 -50 2\
    7025422579400704;-10606781574855 -48 27025422577303552;39612139097335 -50 2702542257520640\
    0;128444701898205 -50 27025422571012096;5324838845607 -50 27025422453571584;-3318145563942\
    9 -51 27025422451474432;9724890618967 -48 27025422447280128;13867691247179 -51 27025422445\
    182976;-650030110871 -45 27025422443085824;-82707370584741 -51 27025422440988672;-17166324\
    7906405 -50 27025422436794368;21698494636533 -51 27025422432600064;-69688670286377 -50 270\
    25375611584512;681654595335 -48 27025375605293056;31783398126491 -50 27025375603195904;118\
    56027200731 -48 27025375468978176;-160314780832945 -51 27025375206834176;-14947121876149 -\
    49 27025375200542720;-687832058721 -50 27025375196348416;-290876232140633 -51 270253751921\
    54112;-64221646822807 -50 27025375190056960;-130044455208313 -51 27025375187959808;6932676\
    537221425420521 -76 27025358498824192;5581573848578170958697 -76 27025358492532736;-995660\
    789174306307729 -76 27025358431715328;-79458630302755 -51 27025358429618176;29121977108280\
    9830967 -76 27025358425423872;101696022972097 -51 27025358423326720;143269786025645177481 \
    -73 27025358291206144;-10887588525704300456497 -77 27025358289108992;153979343236304999250\
    45 -77 27025358156988416;125077937769 -45 27025358154891264;585837498356835484885 -75 2702\
    5358150696960;-111068084713 -48 27025358146502656;-51386127291344761025841 -77 27025358029\
    062144;9783028244240034722015 -76 27025358026964992;5502163391403331305 -71 27025358022770\
    688;-4715403658943589219781 -77 27025358020673536;-18526820818338789067769 -77 27025358016\
    479232;339567973826798270335 -74 27025358012284928;-4144562384891579760997 -75 27025358010\
    187776;5435368506131843506795 -75 27025358008090624;-9253468126609 -49 27023794860195840;-\
    13152339582501 -51 27023794858098688;-60880752279839 -51 27023794856001536;-2901492300673\
    9 -50 27023794849710080;359150559533225 -52 27023794847612928;17230671745937 -51 270237947\
    25978112;-279385318944431 -50 27023794721783808;-57865472071895 -49 27023794719686656;-115\
    816477813095 -51 27023794717589504;90792664537607 -48 27023794713395200;271479836506299 -5\
    1 27023794711298048;36416337202263 -50 27023794709200896;-12199377046791 -51 2702379465886\
    9248;-17123852014631 -51 27023794646286336;33041123317521 -51 27023794642092032;-872867133\
    9679 -52 27023794639994880;23206413158949 -52 27023793115365376;306756862126577227687 -77 \
    27023792712712192;-344244709992354897071829846463 -103 27023792710615040;-2454369556469284\
    942958339343 -101 27023792708517888;433615318585443937008262696399 -103 27023792702226432;\
    1034729772540333285027334075299 -104 27023792700129280;2417773613544576243839 -77 27023792\
    578494464;-131002522764659041887264207641 -99 27023792574300160;-3856394410520597695218519\
    0835 -102 27023792572203008;-10965421430830031338527 -77 27023792570105856;885499423714012\
    773267901987079 -103 27023792565911552;623519601972062470352482198533 -103 270237925638144\
    00;2993903150419399307759 -76 27023792561717248;626999758400319 -52 27023657823895552;-289\
    963908987719 -51 27023657689677824;32354570837627 -51 27023657687580672;348509237636985 -5\
    1 27023657685483520;-77691515096451 -49 27023657555460096;-308246851059423 -51 27023657551\
    265792;899634931475181 -52 27023657547071488;-17444500486961 -49 27023657421242368;4144422\
    0565821 -49 27023657419145216;-122382401647943 -50 27023657417048064;-174570192391597 -50 \
    27023657412853760;20514016304017 -51 27023657410756608;613389134202103 -51 270236574086594\
    56;-19212238260653 -51 27023657354133504;-818120840762949 -51 27023657349939200;-501349939\
    177435 -51 27023657345744896;739102240734477 -51 27023657341550592;78613673640351 -51 2702\
    3657339453440;147658032624717 -51 27023657287024640;-237966691195113 -51 27023657282830336\
    \x3b-79120886374153 -51 27023657278636032;117589835110973 -51 27023657274441728;4643648673\
    91685 -51 27023657272344576;165816646811331 -50 27023657270247424;-149202221993595 -51 270\
    23657219915776;148828611453387 -51 27023657215721472;63202594192495 -51 27023657211527168;\
    211427107377847 -51 27023657207332864;-14884480678793 -51 27023657205235712;-1552079949069\
    43 -51 27023657203138560;215633848609057 -52 27023657201041408;-4538826083723040253269 -7\
    7 27023655542194176;-149815815414366540930324131199 -102 27023655540097024;-10835988752564\
    5301477884701327 -103 27023655537999872;14723760189855188675937 -77 27023655407976448;9689\
    2339372031964917441411691 -102 27023655403782144;-264729906477216393261 -77 27023655399587\
    840;24978770483308440364299 -77 27023655273758720;136840700202600773274424681527 -101 2702\
    3655271661568;1933950684088578381835261476483 -103 27023655269564416;-33218719313571850021\
    7586594183 -103 27023655265370112;1167323588323663992307307413971 -103 27023655263272960;1\
    20227933479099112698695511509 -102 27023655261175808;526297772928966936068032534173 -103 2\
    7023655202455552;181132673242384875306082397355 -101 27023655198261248;1549021572416543116\
    853396360811 -102 27023655194066944;15003817739031600725577 -77 27023655139540992;10900243\
    66394581599229248454851 -102 27023655135346688;6441246544730922058167 -77 2702365513115238\
    4;44604119885204918438839439511 -100 27023655126958080;362144265417590443992062376735 -10\
    1 27023655124860928;-1624292784714314321487 -76 27023655122763776;802797948436173 -51 2702\
    3653528928256;-17379774060253 -51 27023653126275072;319444545392453 -50 27023653124177920;\
    -83747964181931 -51 27023653122080768;594458430353865 -51 27023653115789312;23130475121659\
    1 -51 27023653113692160;-776397044135179 -51 27023653059166208;-454318548095869 -51 270236\
    53054971904;-208688098441271 -51 27023653050777600;-28228715879431 -50 27023653046583296;3\
    12100795847827 -51 27023653044486144;-109530565019943 -51 27023652924948480;4565397313635\
    5 -49 27023652912365568;-39573941291735 -50 27023652910268416;24337256257623 -49 270236529\
    06074112;-1759652396861266343178372675591 -103 27023650976694272;-147181540508000793424962\
    5673897 -103 27023650974597120;791909362381835256029999416161 -103 27023650968305664;11067\
    10055149090467961174645629 -103 27023650966208512;447624879965424073481344847253 -103 2702\
    3650907488256;-19749697643747603673603902349 -101 27023650903293952;-722279055398883863401\
    449241677 -103 27023650899099648;-57645578564911 -49 27023648831307776;-144606930197641 -5\
    0 27023648829210624;-366416701674401 -51 27023648827113472;56619980781833 -49 270236488208\
    22016;14435995791335 -46 27023648818724864;-10674505859337 -49 27023648697090048;-24442114\
    716009 -50 27023648692895744;-107828861700727 -50 27023648688701440;50806108126229 -50 270\
    23648684507136;30361019058313 -48 27023648680312832;-5837353575085 -49 27023648629981184;-\
    1063675432933 -45 27023648617398272;43155280017005 -50 27023648613203968;-21764969385979 -\
    51 27023648611106816;3687365436831847316847757365 -103 27023646683824128;-8166523164864947\
    6102930267613 -102 27023646681726976;-983011581524559316245096839895 -103 2702364667962982\
    4;-283200357209223926264093646345 -103 27023646673338368;-199943459689715017732227595005 -\
    102 27023646671241216;136130986577308613716497079863 -101 27023646549606400;93589668886315\
    7803471500682647 -102 27023646545412096;-42505901319954734184643032843 -101 27023646541217\
    792;412068318683008851395333828325 -103 27023646537023488;281624397132346191811374470937 -\
    102 27023646532829184;-46956061834321 -51 27023588968103936;38265267980451 -49 27023588966\
    006784;42866464934903 -50 27023588699668480;17383625413943 -49 27023588697571328;-21060275\
    5243545 -51 27023588691279872;637671508606839 -51 27023588689182720;105534139317641 -50 27\
    023588563353600;76883559768949 -49 27023588554964992;925838362205045 -52 27023588552867840\
    \x3b6477056924193 -49 27023588496244736;78063379060777 -51 27023588487856128;1533449741246\
    33 -51 27023588483661824;89641820426099 -52 27023588481564672;5872529205604377440288855063\
    1 -101 27023586820620288;3333314051333788725542438389017 -103 27023586818523136;-140870265\
    184269753956938521225 -99 27023586552184832;-1544164327255222036181584612755 -103 27023586\
    550087680;-1180265810767962378942087165105 -103 27023586543796224;845236277761655494805266\
    551411 -101 27023586541699072;519173935014020451746933138787 -103 27023586415869952;244639\
    363241444671256931688059 -103 27023586407481344;429488448436739413967836355037 -104 270235\
    86405384192;-35007189437461 -51 27023245372817408;-82888697806323 -51 27023245368623104;11\
    31750496173 -48 27023245238599680;-9931508885255 -51 27023245234405376;-29079666671835 -5\
    1 27023245232308224;68640917465 -48 27023245230211072;-113990379382837 -51 270232451714908\
    16;71183772138345 -51 27023245167296512;-726923547658869 -51 27023245163102208;-2748451539\
    7339 -51 27023245104381952;27562803010467 -50 27023245100187648;-29348649942333 -49 270232\
    45095993344;9941830382401 -50 27023245093896192;-106640952762269 -50 27023245091799040;378\
    11824466663 -50 27023244970164224;-51617543962091 -51 27023244965969920;-12495296080479 -4\
    7 27023244963872768;-117864241891523 -51 27023244961775616;158407139762991 -49 27023244959\
    678464;356100144165707 -51 27023244957581312;202981562147337 -51 27023244955484160;1371701\
    76858625 -51 27023244953387008;-4805444027867 -49 27023244903055360;-2618440895575 -48 270\
    23244898861056;-66458910569413 -50 27023244894666752;-31780679464389 -51 27023244892569600\
    \x3b-84456475514363 -51 27023244890472448;132145363538211 -51 27023244886278144;8319333446\
    109 -51 27023244884180992;3414379256831 -49 27023243359551488;-3118410487357208113443 -75 \
    27023243225333760;-12830662345885042447425 -77 27023243221139456;187699479581756584309 -7\
    5 27023243091116032;-5971701825177728337403 -76 27023243086921728;-1271627571399169977472\
    9 -76 27023243084824576;3229852547253464714349 -77 27023243082727424;280645868469461895582\
    5 -76 27023243024007168;1199535457579728921141 -76 27023243019812864;-1355794107462347425\
    7 -66 27023243015618560;-2852641440600890945681 -76 27023242956898304;-5613710012920354466\
    367 -77 27023242952704000;-1579021853960343771787 -74 27023242948509696;128017839040633042\
    8935 -75 27023242946412544;-22615053957573698966859 -77 27023242944315392;1062677021718177\
    2138447 -76 27023242822680576;20626278398344844769379 -76 27023242818486272;10880437009275\
    068737363 -75 27023242816389120;-3079677608713401157705 -75 27023242814291968;-34190226312\
    75566798909 -75 27023242812194816;1220457874320592530491 -77 27023242810097664;-1341305624\
    3771683386045 -77 27023242808000512;-2591852659466655732663 -77 27023242805903360;58161453\
    846351 -48 27023236917100544;-333524541677653 -51 27023236782882816;10394045052139 -51 270\
    23236778688512;-195656732548767 -50 27023236715773952;114983775282473 -51 2702323671157964\
    8;46512631043263 -51 27023236709482496;-57022175292063 -51 27023236648665088;-910510979557\
    03 -51 27023236644470784;-94850202332713 -50 27023236642373632;89251851236771 -51 27023236\
    640276480;-280467139684653 -51 27023236581556224;-25918084875217 -51 27023236577361920;-29\
    9275987294313 -50 27023236575264768;-1771174953473 -44 27023236573167616;-74901787072679 -\
    49 27023236514447360;31757131195127 -51 27023236510253056;-131058223687665 -51 27023236508\
    155904;-87221586616249 -50 27023236506058752;357192891845585 -51 27023236503961600;6294798\
    46420943 -51 27023236501864448;-147192011307741 -50 27023236380229632;-181830461262997 -5\
    1 27023236376035328;-39420814699639 -48 27023236373938176;329633319750955 -51 270232363718\
    41024;72725124194565 -49 27023236369743872;-761470051375749 -51 27023236367646720;27996593\
    9471985 -50 27023236363452416;-29473298738865 -49 27023236313120768;169287319249573 -51 27\
    023236308926464;-61932963855 -47 27023236306829312;-36669424934157 -50 27023236304732160;1\
    61548538696853 -51 27023236302635008;135009529378495 -51 27023236300537856;-11360547884688\
    5 -51 27023236296343552;76937967317039 -50 27023236294246400;-4598571275106498946347 -74 2\
    7023234635399168;-1140448155559715217033 -72 27023234631204864;-36424585638693486960453 -7\
    7 27023234564096000;-33888552162197001049599 -77 27023234501181440;-431318355376547302891\
    5 -76 27023234496987136;-4796629127309314049391 -74 27023234494889984;14211419480907585679\
    47 -76 27023234492792832;9377630298408761537967 -77 27023234434072576;-5419748596405445028\
    09 -77 27023234429878272;6895819698240341758617 -77 27023234427781120;45563471895742730537\
    79 -77 27023234425683968;13850313519204679176303 -76 27023234366963712;4382185202804988932\
    3223 -76 27023234362769408;3031122657051046629471 -74 27023234360672256;-30912450682278038\
    892543 -77 27023234358575104;1787297083345482891819 -77 27023234356477952;1175128882561238\
    4939537 -76 27023234354380800;5522275439337021405267 -75 27023234232745984;-15687137779499\
    370590961 -77 27023234228551680;33420911913998833685355 -77 27023234226454528;608903705253\
    3956111781 -75 27023234224357376;-1516462653849419074071 -77 27023234222260224;-3765211507\
    734468460059 -74 27023234220163072;934086857569415322669 -76 27023234215968768;-2050371278\
    475 -48 27023226179682304;6678409141265 -51 27023225844137984;207304935314135 -51 27023225\
    839943680;27217635718175 -49 27023225642811392;6006353370225 -47 27023225638617088;-685522\
    00380373 -51 27023225636519936;66338149113715 -50 27023225634422784;23409281767191 -50 270\
    23225632325632;-402401044565631 -51 27023225628131328;365572124446879 -51 2702322562603417\
    6;-58751947186555 -51 27023107933863936;159346751474961 -51 27023107929669632;-62324597907\
    511 -49 27023107795451904;25637321126657 -50 27023107791257600;68721297462183 -51 27023107\
    728343040;-237689709472955 -51 27023107724148736;-95417793794189 -50 27023107598319616;-10\
    6196109916375 -51 27023107594125312;-88078355301113 -51 27023107589931008;455030580580699 \
    -51 27023107587833856;-801414845315 -47 27023107585736704;55034817557277 -51 2702310758363\
    9552;-6272340981089 -47 27023107464101888;17097790658221 -49 27023107459907584;-4058525707\
    7747 -50 27023107455713280;59841686825667 -51 27023107453616128;4609102461257 -47 27023107\
    451518976;-25415275607309 -50 27023107449421824;-143018823270163 -50 27023107447324672;154\
    254125838657 -50 27023107445227520;-72315750969857396122485 -77 27023103773114368;12516726\
    009479979681849 -77 27023103638896640;33499101486982712554155 -77 27023103504678912;260338\
    99388400062946969 -77 27023103500484608;-11867295339616137558501 -76 27023103496290304;408\
    6591622489995787623 -75 27023103437570048;9880042599213319918203 -77 27023103433375744;507\
    292620425589884613 -77 27023103429181440;7604380270819889832639 -76 27023103370461184;8355\
    658914267460561857 -75 27023103362072576;17283505094892524991321 -77 27023103359975424;499\
    11914495539976691969 -76 27023103303352320;511901034906316368939 -72 27023103299158016;-42\
    05262543387348263493 -75 27023103294963712;552903759811018701267 -76 27023103292866560;899\
    9197409528258255259 -77 27023103290769408;-963880501761958763763 -75 27023103288672256;513\
    0092760003748516467 -77 27023103169134592;-3134215516740509731791 -77 27023103164940288;55\
    63809044950965126129 -76 27023103160745984;-877468421484807526101 -77 27023103158648832;51\
    85978075600173281511 -76 27023103156551680;-1851343884985852527759 -75 27023103154454528;-\
    118450310215989911559 -74 27023103150260224;41262534693917 -51 27023090888212480;-60354637\
    571393 -51 27023090753994752;-33966121575319 -49 27023090619777024;4690947931559 -51 27023\
    090615582720;4176315207689 -47 27023090611388416;-794618041278701 -51 27023090552668160;31\
    7499259690941 -51 27023090548473856;-7457169209963 -47 27023090544279552;-195253980038951 \
    -50 27023090418450432;-5022249676919 -46 27023090414256128;181974709865557 -51 27023090410\
    061824;5582848421213 -44 27023090407964672;176413484257067 -49 27023090403770368;-17576655\
    3787871 -51 27023090351341568;43892811690285 -50 27023090347147264;-4764153450945 -51 2702\
    3090342952960;-16076532532433 -50 27023090340855808;6930652131341 -48 27023090336661504;87\
    88964928305 -49 27023090334564352;-20371217873207 -51 27023090284232704;-24365947912947 -4\
    8 27023090280038400;-454172076172707 -51 27023090275844096;328076589299361 -51 27023090273\
    746944;-168314466572595 -51 27023090269552640;140672487765339 -50 27023090267455488;199981\
    622306079 -50 27023090265358336;614098558732130974523378601153 -103 27023086593245184"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-999\
    1942685797695961941584163 -102 27023086257700864;109905838145656966205061261993 -103 27023\
    086253506560;-491576487622432551380501731089 -101 27023086123483136;6743003097048172520215\
    50933129 -102 27023086119288832;119905058270248004461511674143 -99 27023086115094528;-3153\
    38130438985070097929743131 -103 27023086112997376;-32330791828852532497556919117 -101 2702\
    3086108803072;14183617972925353693799769165 -101 27023085989265408;-3424394840721508361242\
    87700985 -102 27023085978779648;-342923117744590225952381918919 -103 27023085974585344;108\
    867236866396753416998175549 -103 27023085970391040;-311749079263465 -51 27022961837867008;\
    429015289546313 -51 27022961831575552;876879340581 -50 27022961764466688;108370531539949 -\
    52 27022961762369536;30139800552933 -50 27022961630248960;29714756979179 -50 2702296162815\
    1808;143857078953273 -50 27022961626054656;-59439460329113 -50 27022961435213824;367736641\
    9297 -51 27022961428922368;-7820205903969 -51 27022961426825216;9338906971095 -50 27022961\
    422630912;-79532433307591 -50 27022961418436608;543792288336633 -52 27022961416339456;-253\
    70393591819 -48 27022695208058880;-31801703703005 -49 27022695205961728;226100133066563 -5\
    1 27022695199670272;548385812578183 -52 27022695197573120;10552340127751 -51 2702269513046\
    4256;45248542990777 -52 27022695128367104;-261168495996202583501983362741 -103 27022693060\
    575232;31424135898259663889716697841 -101 27022693058478080;76120509681850552696011587042\
    7 -103 27022693052186624;1274257954545559593719620187043 -104 27022693050089472;-791405433\
    02411 -50 27022145720680448;406701940171 -45 27022145718583296;-359184375354401 -50 270221\
    45651474432;64133039532867 -50 27022145452244992;-147875831735553 -51 27022145450147840;39\
    6150180227671 -50 27022145448050688;-44149971733553 -51 27022145443856384;274558269937253 \
    -50 27022145441759232;-36629811145833 -50 27022145383038976;2193858403413 -48 270221453809\
    41824;52219684418951 -49 27022145374650368;-1224836565453 -47 27022145372553216;-245454999\
    854674765513071619269 -100 27022143573196800;-418331220987848812939082345103 -103 27022143\
    571099648;10589845452570066585213552969 -103 27022143503990784;276498860374503049793105493\
    2187 -103 27022143304761344;420714742624076920907673403011 -103 27022143302664192;37503007\
    2328096925538776007849 -102 27022143300567040;484827968703851833447951697547 -103 27022143\
    296372736;238257079009883279423914241493 -102 27022143294275584;-272106930438043 -51 27022\
    128475799552;-135197136831947 -49 27022128274472960;44892343828389 -51 27022128272375808;-\
    83747964181931 -51 27022128270278656;-36292989623447 -49 27022128268181504;-20370403632820\
    1 -51 27022128263987200;231304751216591 -51 27022128261890048;-57745547610447 -50 27022128\
    201072640;-154600171757 -41 27022128194781184;-815945387903 -47 27022128192684032;-1974969\
    7643747603673603902349 -101 27022126328315904;447624879965424073481344847253 -103 27022126\
    126989312;-1759652396861266343178372675591 -103 27022126124892160;-14718154050800079342496\
    25673897 -103 27022126122795008;-722279055398883863401449241677 -103 27022126120697856;791\
    909362381835256029999416161 -103 27022126116503552;1106710055149090467961174645629 -103 27\
    022126114406400;-46956061834321 -51 27021870842773504;38265267980451 -49 27021870840676352\
    \x3b105534139317641 -50 27021870706458624;925838362205045 -52 27021870704361472;4286646493\
    4903 -50 27021870574338048;17383625413943 -49 27021870572240896;76883559768949 -49 2702187\
    0568046592;-210602755243545 -51 27021870565949440;637671508606839 -51 27021870563852288;64\
    77056924193 -49 27021870505132032;153344974124633 -51 27021870500937728;78063379060777 -5\
    1 27021870496743424;89641820426099 -52 27021870494646272;58725292056043774402888550631 -10\
    1 27021868695289856;3333314051333788725542438389017 -103 27021868693192704;519173935014020\
    451746933138787 -103 27021868558974976;429488448436739413967836355037 -104 270218685568778\
    24;-140870265184269753956938521225 -99 27021868426854400;-1544164327255222036181584612755 \
    -103 27021868424757248;244639363241444671256931688059 -103 27021868420562944;-118026581076\
    7962378942087165105 -103 27021868418465792;845236277761655494805266551411 -101 27021868416\
    368640;48468619941333 -51 22519095647797760;-153086919214251 -51 22519095647797312;2115519\
    8967935 -49 22519095647797249;-216520772964513 -51 22519095647797248;102294809877679 -50 2\
    2519095645700608;32706845969453 -51 22519095645700160;52985474879311 -49 22519095645700104"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v2
private theorem leftWindowLength0 :
    EN.Certificate.ReplayResidualRows.Block109UpperMerge06Part0000Slice000.rows.length = 512
    := by decide +kernel
private theorem leftWindowLength1 :
    EN.Certificate.ReplayResidualRows.Block109UpperMerge06Part0000Slice001.rows.length = 406
    := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource109Upper.rows.drop 523).take 198) =
      ((EN.Certificate.ReplayResidualRows.Block109UpperMerge06Part0000Slice001.rows).drop
        11).take 198 := by
  have h := PrefixCheckMain.one 11 198
    EN.Certificate.ReplayResidualRows.Merge00Part0765Slice002.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0765Slice002.leftWindowLength1 (by decide)
  exact PrefixCheckMain.finish h

private theorem rightWindowLength0 :
    EN.Certificate.ReplayResidualRows.Block110UpperMerge07Part0000Slice000.rows.length = 512
    := by decide +kernel
private theorem rightWindowLength1 :
    EN.Certificate.ReplayResidualRows.Block110UpperMerge07Part0000Slice001.rows.length = 512
    := by decide +kernel
private theorem rightWindowLength2 :
    EN.Certificate.ReplayResidualRows.Block110UpperMerge07Part0000Slice002.rows.length = 512
    := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource110.rows.drop 877).take 365) =
      ((EN.Certificate.ReplayResidualRows.Block110UpperMerge07Part0000Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Block110UpperMerge07Part0000Slice002.rows).drop
        365).take 365 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.two 365 365
    EN.Certificate.ReplayResidualRows.Merge00Part0765Slice002.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0765Slice002.rightWindowLength1
      EN.Certificate.ReplayResidualRows.Merge00Part0765Slice002.rightWindowLength2 (by decide))
    EN.Certificate.ReplayResidualRows.Block110UpperMerge07Part0000Slice003.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 563
    (certificateNumeral% "139519347815171793638337912658324978085615111513229966877916545908772\
    6121008719995737664541015407417077433055466881842966907490936727727573686744177123020857\
    7246605506792768970516088995213722034908929975161045370726641920772694794643661561412388\
    277010123404095203362055326872291388677168853299844437")
    ((EN.Certificate.ReplayResidualRows.BlockSource109Upper.rows.drop 523).take 198)
      ((EN.Certificate.ReplayResidualRows.BlockSource110.rows.drop 877).take 365) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0765Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0765Slice003



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "26598714643937 -51 22519095645700097;\
    12707835746999 -46 22519095645700096;-984420706221 -47 22519095641509888;-14713995861763 -\
    49 22519095641505856;-15532195757779 -48 22519095641505793;-42686136115105 -50 22519095641\
    505792;-14502072759849 -50 22519095639412736;-45273229903195 -51 22519095639408704;-320533\
    3135427 -47 22519095639408648;-114710285710387 -51 22519095639408641;-6996109897311 -47 22\
    519095639408640;2225793645471 -50 22519095515677184;-9859089366297 -49 22519095515676736;8\
    2249638000679 -51 22519095515676680;-74043375066735 -50 22519095515676673;-4451168151055 -\
    47 22519095515676672;19279302439009 -49 22519095505195008;13560890843287 -50 2251909550519\
    1424;-41166617154811 -51 22519095505190976;28187123620481 -50 22519095505190920;9255759750\
    9391 -51 22519095505190913;154745540257381 -51 22519095505190912;-1576298985807 -48 225190\
    95503097856;-391081421191 -51 22519095503093824;2637395316231 -51 22519095503093761;-35795\
    911437181 -51 22519095503093760;18559017729771 -51 22519095500997120;14022975566237 -51 22\
    519095500996609;6890226296055 -49 22519095500996608;-167917309874921 -51 22519061493583872\
    \x3b-257687331202605 -51 22519061493579777;-33582210427698534733491 -77 22519061493579776;\
    -28066950134231 -51 22519061489389568;27508960600121 -51 22519061489385984;-1041074155817\
    3 -51 22519061489385536;100338171315369 -51 22519061489385473;18249262844841819615469 -76 \
    22519061489385472;152645397513189 -51 22519061487292416;190825193020515 -51 22519061487288\
    328;-46893669281701 -50 22519061487288321;23556142364253023691923 -77 22519061487288320;-2\
    7574197932269 -48 22519061155942400;-17044621696547 -49 22519061155938816;98021244838823 -\
    51 22519061155938368;172167214429791 -51 22519061155938312;-459924531603561 -51 2251906115\
    5938305;-2987510734649366829103 -75 22519061155938304;35150194105639 -49 22519061151748096\
    \x3b103306075975205 -49 22519061151744512;-85703319618579 -51 22519061151744064;3487230913\
    52473 -51 22519061151744008;3628433572717 -48 22519061151744001;2001491287035490850037 -7\
    3 22519061151744000;94312801838753 -50 22519061145456640;132226160341651 -51 2251906114545\
    2552;-10215747142105 -51 22519061145452545;24398393805027 -49 22519061145452544;-319550637\
    47045 -51 22519061143359488;-42513413886261 -49 22519061143355456;-61299332469975 -51 2251\
    9061143355393;-66793063382679 -50 22519061143355392;-1751326395279 -49 22519061141262336;2\
    5711464862485 -50 22519061141258752;-132750724636265 -51 22519061141258304;-4113164184545 \
    -49 22519061141258241;-59233422451927 -51 22519061141258240;10601996305837 -51 22518545961\
    193472;-46547820196131 -51 22518545961189888;37902792102461 -51 22518545961189384;-1909842\
    8836463 -50 22518545961189377;-62775719146915 -51 22518545961189376;-1541420367867 -49 225\
    18545959092736;81631188024023 -51 22518545959092232;-1825827450203 -51 22518545959092225;9\
    0250405381005 -51 22518545959092224;4633940535469 -49 22518545952804864;-17752804300375 -4\
    9 22518545952801280;-197509124111 -49 22518545952800776;-12168529886359 -51 22518545952800\
    769;-170587615976599 -50 22518545952800768;-100096151847 -50 22518545826975744;65880153402\
    557 -51 22518545826972160;29380575757277 -50 22518545826971712;-12308602466507 -50 2251854\
    5826971649;130315721371693 -51 22518545826971648;15648159037123 -50 22518545824878592;-181\
    298487520145 -51 22518545824875008;-13179376008413 -50 22518545824874560;-168521148026489 \
    -51 22518545824874504;-102199222249109 -50 22518545824874497;-125876232677211 -51 22518545\
    824874496;-20431193602621 -48 22518545822777856;-64096121434039 -51 22518545822777352;-201\
    583508274449 -51 22518545822777345;-300025436563769 -51 22518545822777344;-11952722343512\
    1 -51 22518545820680704;-15062095818821 -49 22518545820680256;-105772666339075 -51 2251854\
    5820680193;-24186335143167 -48 22518545820680192;95829516747299 -50 22518545818587136;5160\
    3144031171 -50 22518545818583552;137585477910997 -51 22518545818583104;103347398997357 -5\
    1 22518545818583048;190189758001385 -51 22518545818583041;259762174296561 -50 225185458185\
    83040;16266889018211 -49 22518545816489984;44207492456145 -50 22518545816486400;3319646129\
    1919 -51 22518545816485896;191305770462735 -51 22518545816485889;129418194432179 -50 22518\
    545816485888;33626608415147 -51 22518545814392832;7787149247529 -49 22518545814389248;4758\
    608320225 -50 22518545814388800;16462966236659 -48 22518545814388737;94315580044655 -50 22\
    518545814388736;11283283995229 -51 22518545759863296;6998592932609 -51 22518545759862792;7\
    773823609339 -51 22518545759862785;106121660015 -45 22518545759862784;6688086669781 -50 22\
    518545751478272;-38063630460037 -51 22518545751474688;18365853659019 -51 22518545751474184\
    \x3b-20033160282655 -50 22518545751474177;-138069313026955 -51 22518545751474176;782425906\
    8525 -50 22518545747283968;21402681210621 -50 22518545747280384;27165642800883 -50 2251854\
    5747279936;2630777125245 -48 22518545747279880;-29375160421691 -51 22518545747279873;14018\
    1120944069 -51 22518545747279872;7386143288343 -50 22518545745183232;27234391174311 -51 22\
    518545745182728;3678821489087 -49 22518545745182721;33467184016549 -51 22518545745182720;-\
    2805402222677 -49 22518544082141696;-6221163158559 -50 22518544082141192;543877763971 -51 \
    22518544082141184;17879225113895 -49 22518543813709824;-105295934982485 -51 22518543813706\
    240;255463045699171 -51 22518543813705736;190709668330259 -51 22518543813705729;-480997793\
    7873222948109 -75 22518543813705728;-46958053038155 -51 22518543811609088;81333666816245 -\
    51 22518543811608584;58890086651431 -51 22518543811608577;-16928875882421440830759 -77 225\
    18543811608576;-77392355362549 -51 22518543805321216;-84625824842271 -51 22518543805317632\
    \x3b50333571884967 -50 22518543805317128;117398499254821 -51 22518543805317121;24882850670\
    11635557889 -76 22518543805317120;7698512689161 -51 22518543679492096;16474935547421 -51 2\
    2518543679488512;-24247750942975 -49 22518543679488064;4252487111413 -50 22518543679488008\
    \x3b-72710549001233 -50 22518543679488001;-3165980572571172841289 -75 22518543679488000;-1\
    1622308527575 -50 22518543677394944;-22177937579429 -48 22518543677391360;-25806877672354\
    7 -51 22518543677390912;-31533868944213 -48 22518543677390856;-59373669900467 -49 22518543\
    677390849;-1432587118697198786173 -74 22518543677390848;92393130370273 -51 225185436752942\
    08;-65218279595955 -50 22518543675293704;-82538128933249 -50 22518543675293697;68020900974\
    24050883087 -77 22518543675293696;-25010768089793 -49 22518543673197056;-142117886054739 -\
    51 22518543673196608;-75675702151385 -51 22518543673196552;99758156507627 -51 225185436731\
    96545;-21334126591752415694523 -77 22518543673196544;324324644323707 -51 22518543671103488\
    \x3b-193985468044275 -51 22518543671099904;-62525878026837 -51 22518543671099456;196443696\
    728913 -51 22518543671099400;25585643980837 -49 22518543671099393;30281961285109840532289 \
    -76 22518543671099392;177863496090439 -51 22518543669006336;-56379678998295 -50 2251854366\
    9002752;64771579951961 -51 22518543669002248;-8812508040495 -51 22518543669002241;30899304\
    08288864215591 -76 22518543669002240;6896365412085 -49 22518543666909184;-10827884140857 -\
    50 22518543666905600;-8270559481829 -50 22518543666905152;58940550356715 -50 2251854366690\
    5096;101732409238313 -51 22518543666905089;35686307960904301478765 -77 22518543666905088;-\
    135243329546345 -51 22518477443043328;-53131462961075 -49 22518477443039296;-2106471294426\
    1 -49 22518477443039233;-10776996932499 -48 22518477443039232;154207942944957 -50 22518477\
    440946176;158070427605945 -51 22518477440942592;83884328669793 -50 22518477440942144;11622\
    9792109379 -50 22518477440942081;478869200697205 -50 22518477440942080;-182836934509081 -5\
    0 22518477306728448;155750693004043 -51 22518477306724864;148904608696285 -51 225184773067\
    24416;-208551397617249 -51 22518477306724360;2606537285973 -49 22518477306724353;-11931731\
    92016575 -51 22518477306724352;89138428361855 -50 22518477302534144;109315241289855 -50 22\
    518477302530112;34708478952273 -49 22518477302530049;597733096901571 -51 22518477302530048\
    \x3b35869421913301 -50 22518477174607872;-168163948549101 -50 22518477174604288;2151247989\
    9207 -50 22518477174603840;186429795450279 -51 22518477174603784;-38102345178475 -50 22518\
    477174603776;47701399454427 -51 22518477172510720;-65083592575525 -51 22518477172507136;-2\
    79671150229821 -51 22518477172506688;89330631004191 -51 22518477172506632;-29441587301969 \
    -50 22518477172506625;-77047794118561 -50 22518477172506624;-370003765435315 -51 225184771\
    68316416;-14624138374981 -48 22518477168312832;-145990956269203 -51 22518477168312384;-112\
    851557002765 -50 22518477168312328;-304624291869255 -51 22518477168312321;-40598433219695\
    9 -51 22518477168312320;42659691514863 -49 22518477166219264;119297495950499 -51 225184771\
    66215232;56351050594913 -50 22518477166215169;6100388474207 -48 22518477166215168;35545905\
    624985 -50 22518477164122112;71925103340241 -51 22518477164118528;38675534387577 -50 22518\
    477164118080;98683310027025 -51 22518477164118024;129152657320487 -51 22518477164118016;-3\
    71472827885163 -51 22518477040390144;-271120312482667 -51 22518477040386560;-6252123788331\
    5 -48 22518477040386112;-209085245867315 -51 22518477040386056;-2919578347903 -50 22518477\
    040386049;-294175855473095 -51 22518477040386048;129913401928301 -51 22518477038292992;699\
    70315054733 -49 22518477038289408;-23124537652239 -50 22518477038288960;63882635448947 -5\
    0 22518477038288904;237339487720903 -51 22518477038288897;337585684452201 -51 225184770382\
    88896;38120001140913 -50 22518477034098688;158636912349873 -50 22518477034095104;627034221\
    47281 -49 22518477034094656;-376546918528187 -51 22518477034094600;-48731556422903 -51 225\
    18477034094593;137053255430705 -51 22518477034094592;130101220821721 -51 22518477032001536\
    \x3b119771575122687 -51 22518477031997952;-68832283682299 -50 22518477031997504;5638097456\
    5545 -49 22518477031997448;8448071386695 -51 22518477031997441;173886858611111 -50 2251847\
    7031997440;146348118298831 -51 22518477029904384;29310143298531 -48 22518477029900800;1064\
    3791666495 -51 22518477029900352;22739971300133 -50 22518477029900296;-5257805581165 -51 2\
    2518477029900289;-78732005320635 -51 22518477029900288;-15335487916523 -49 225184770278072\
    32;-23810933149387 -49 22518477027803200;-143307664008261 -50 22518477027803137;-502073404\
    531063 -51 22518477027803136;135324146427409 -51 22518477025710080;96389742266173 -50 2251\
    8477025706496;189381625481463 -51 22518477025706048;228013970037111 -51 22518477025705992;\
    32617439417419 -51 22518477025705985;720853533084771 -51 22518477025705984;21102910481424\
    3 -50 22518473215181312;-20556327279309 -51 22518473215180808;18619843983630996750543 -76 \
    22518473215180800;65935360746487 -49 22518472946749440;295846020674635 -51 225184729467458\
    56;66451922017911 -51 22518472946745408;73450678962335 -51 22518472946745352;-301073704098\
    67606648671 -76 22518472946745344;176781964173589 -51 22518472879640576;-517142421600541 -\
    50 22518472879636992;-139654240163821 -51 22518472879636544;-39713695704323 -49 2251847287\
    9636488;-115791234814911608234403 -77 22518472879636480;3837377109769 -51 2251847287754342\
    4;66695664101167 -49 22518472877539840;-232232559715707 -51 22518472877539392;150635210550\
    673 -51 22518472877539336;-35048168078228369237079 -77 22518472877539328;86624775465257 -4\
    9 22518472873345536;128184262433793 -51 22518472873345032;3787847611005995087703 -75 22518\
    472873345024;249062638037701 -51 22518472871251968;319892486111585 -51 22518472871248384;-\
    85899154474035 -50 22518472871247936;191325937487063 -51 22518472871247880;-10146338522649\
    446854857 -75 22518472871247872;47157264241161 -51 22518472869154816;191755216990233 -51 2\
    2518472869151232;12636073125699 -47 22518472869150784;101409317899287 -51 2251847286915072\
    8;33862491792264374046045 -77 22518472869150720;322857339005099 -51 22518472745419264;7063\
    34604374805 -51 22518472745418760;-21522031361064146541501 -77 22518472745418752;496277906\
    63825 -48 22518472737034240;57467853145145 -49 22518472737030656;-71207082557425 -51 22518\
    472737030208;-43641899515905 -50 22518472737030152;5313295797139439797419 -76 225184727370\
    30144;11279280601589 -49 22518472734937088;106690023103391 -51 22518472734933504;-31104974\
    9549531 -51 22518472734933056;-154226023893471 -51 22518472734933000;-15636913517445903580\
    143 -77 22518472734932992;132234015689 -49 22518472730739200;12637647977933 -51 2251847273\
    0738696;2457756125622868636035 -77 22518472730738688;-211967271647331 -50 2251840006652313\
    6;-186802885315379 -51 22518400066519104;-39340573502441 -50 22518400066519048;-6383846328\
    32269 -51 22518400066519040;417991629653021 -51 22518400062328832;196223247583481 -51 2251\
    8400062325248;229179390784425 -51 22518400062324800;142548221298501 -51 22518400062324744;\
    395616452665383 -50 22518400062324736;-108001198309465 -51 22518399995219968;-111156582508\
    643 -51 22518399995216384;-69809497726267 -50 22518399995215936;-11499424254039 -47 225183\
    99995215880;-67815334300745 -49 22518399995215872;15153472033471 -50 22518399993122816;-35\
    35605573613 -49 22518399993118784;-43027979538111 -51 22518399993118728;61858680121341 -5\
    1 22518399993118720;-206650316451499 -51 22518399928111104;70908170310645 -50 225183999281\
    07520;-182459726891105 -51 22518399928107072;14109510012057 -50 22518399928107016;-1565076\
    1485603 -47 22518399928107008;-20303879031643 -51 22518399926013952;6808876728277 -48 2251\
    8399926009920;-17047651634869 -51 22518399926009864;200542514902243 -51 22518399926009856;\
    -161746104892923 -50 22518399730978816;-31172004435599 -48 22518399730975232;-151396329901\
    045 -50 22518399730974784;-215982998551415 -50 22518399730974728;115695114394237 -51 22518\
    399730974720;30508113838911 -50 22518399726784512;348858595256567 -51 22518399726780928;-5\
    889527928397 -50 22518399726780480;387663091331375 -51 22518399726780424;-572890470518645 \
    -51 22518399726780416;14959480850769 -48 22518399724687360;113059333948937 -51 22518399724\
    683776;90455002677075 -50 22518399724683328;-17615332545191 -51 22518399724683272;25517071\
    5106327 -51 22518399724683264;26072329946973 -49 22518399722590208;123711346366481 -51 225\
    18399722586624;-73147228738557 -51 22518399722586176;-116818659363187 -50 2251839972258612\
    0;-82111813164167 -51 22518399722586112;36664494790655 -51 22518399718395904;-695314455243\
    81 -51 22518399718391872;-343511149265249 -51 22518399718391816;-523244492553311 -51 22518\
    399718391808;-4346714295875 -48 22518399716298752;-11311630316497 -50 22518399716295168;66\
    879851148761 -50 22518399716294720;103614886466421 -50 22518399716294664;484684886600031 -\
    51 22518399716294656;-499673761494243 -51 22518270944870912;-98429471667287 -49 2251827094\
    4870408;-218474222823629 -51 22518270944870401;-292191563628115 -51 22518270944870400;6667\
    4773229523 -50 22518270942773760;46440550493499 -50 22518270942773312;-307511809677733 -5\
    1 22518270942773249;-9138769475033 -46 22518270942773248;60032472602719 -50 22518270938583\
    040;3443464804867 -50 22518270938579456;6380079831643 -51 22518270938578952;9330095042391\
    1 -50 22518270938578945;-141027568078099 -50 22518270938578944;93394978791035 -51 22518270\
    936485888;49150131543281 -49 22518270936482304;24944430733501 -49 22518270936481856;730765\
    08511483 -49 22518270936481793;348992378553459 -50 22518270936481792;-52911475793769 -51 2\
    2518270869377024;9632564478863 -51 22518270869373440;29887329001849 -51 22518270869372992;\
    11389135759433 -51 22518270869372929;-1470109818473 -49 22518270869372928;-8372845344757 -\
    50 22518270867276288;-4426815216337 -49 22518270867275777;-24837480675851 -50 225182708672\
    75776;7795154214731497114665 -77 22518268797387264;-10905217090881866642277 -77 2251826879\
    7386760;-1451595006669061037547 -77 22518268797386753;-1710080436866398852223178494685 -10\
    3 22518268797386752;11244611751143422856979 -76 22518268795290112;13036691314982949702135 \
    -77 22518268795289664;1016428714670469783399 -76 22518268795289601;-2147400440864739901689\
    80916357 -102 22518268795289600;1023188101922906352207 -73 22518268791099392;-107916055795\
    47191460597 -77 22518268791095808;2042703866640958093845 -75 22518268791095304;14449815985\
    30525757577 -77 22518268791095297;-194380989173138127298352953941 -102 22518268791095296;1\
    861552735525854788133 -75 22518268789002240;-4853304315783438675207 -77 22518268788998656;\
    3850859320806904311813 -76 22518268788998208;1079289952576643300919 -76 22518268788998145;\
    -348317653930092920455403604831 -101 22518268788998144;-54815539801 -42 22518133707247616;\
    -125025024403315 -51 22518133707244032;-80297338174107 -50 22518133707243528;-212735574183\
    727 -50 22518133707243520;106647262813921 -51 22518133705150464;-5560598524747 -51 2251813\
    3705146880;28224419814053 -50 22518133705146432;-54831925461893 -51 22518133705146376;2588\
    17037271009 -51 22518133705146368;-55851197789031 -50 22518133638041600;-76697548120451 -4\
    9 22518133638038016;-2713297706033 -45 22518133638037568;-166397761291981 -49 225181336380\
    37512;-606871657249585 -51 22518133638037504;-32916882929949 -49 22518133505921024;-478656\
    806187527 -51 22518133505917440;18208348871043 -51 22518133505916992;-96797992226645 -49 2\
    2518133505916936;-74802615763447 -50 22518133505916928;188376397980875 -51 225181335038238\
    72;190736507089565 -51 22518133503820288;27651732272889 -49 22518133503819840"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-13918129764\
    0547 -50 22518133503819784;-148413602145553 -50 22518133503819776;341338802730893 -51 2251\
    8133501726720;24718418972019 -50 22518133501723136;65709927531913 -50 22518133501722688;12\
    3972783021995 -49 22518133501722632;201919177355687 -50 22518133501722624;-51500108487825 \
    -51 22518133499629568;-138584363239621 -51 22518133499625984;38578292796777 -51 2251813349\
    9625480;-970218521186833 -51 22518133499625472;52541940454429 -51 22518133497532416;261065\
    36229213 -47 22518133497528832;106187788659085 -51 22518133497528384;154248518222215 -50 2\
    2518133497528328;316158486453331 -49 22518133497528320;-25830836378779 -50 225181334367150\
    08;-64199613264397 -51 22518133436711424;-20271066091243 -51 22518133436710976;-2364255018\
    88745 -51 22518133436710920;-104816323067221 -50 22518133436710912;24551844471293 -51 2251\
    8133434617856;4034257354963 -49 22518133434614272;-3618412731969 -51 22518133434613768;271\
    86962771991 -51 22518133434613760;44464057417401 -51 22518133430423552;-30304542855629 -5\
    0 22518133430419968;165961317141903 -51 22518133430419520;-124651244639389 -51 22518133430\
    419464;6866454914063 -50 22518133430419456;1833933728947 -50 22518133428326400;-9698574972\
    153 -50 22518133428322816;-8372153711045 -51 22518133428322312;26593956977101 -51 22518133\
    428322304;43752888702843410509419 -77 22518131559763968;-7198328556897682431591 -76 225181\
    31559760384;11969850318541019320689 -77 22518131559759880;721244129305422802261727827737 -\
    103 22518131559759872;-4044543847271446122513 -77 22518131557666816;-590407719513698726012\
    1 -77 22518131557663232;-11771707268273791679295 -77 22518131557662784;-341369341981550298\
    65715 -77 22518131557662728;-1601107818607311049051215204915 -102 22518131557662720;191314\
    7697121104729285 -77 22518131490557952;-7438427754318165807657 -77 22518131490554368;-2580\
    16178307264121563 -74 22518131490553920;4307580972784315098873 -77 22518131490553864;-1901\
    5505628993789328192817583 -98 22518131490553856;229206282284882534265 -76 2251813135843737\
    6;-36084461366052944032485 -77 22518131358433792;8092926555599682853731 -75 22518131358433\
    344;15008183801351273391393 -77 22518131358433288;-293792941418722651620316034433 -101 225\
    18131358433280;1722023232309730793643 -76 22518131356340224;6811089565099122257571 -76 225\
    18131356336640;-19455766027122094034889 -77 22518131356336192;1903515285312264782967 -74 2\
    2518131356336136;5766377756520427777097358137055 -103 22518131356336128;183373103365563210\
    1263 -74 22518131354243072;2532947096576919962121 -77 22518131354239488;162818356081899500\
    3187 -75 22518131354239040;-70284783711703714335 -76 22518131354238984;-175091280431757240\
    335857870707 -101 22518131354238976;1974728754708041877663 -74 22518131352145920;-49047361\
    74043669565991 -76 22518131352142336;9524362354251274845855 -75 22518131352141832;-1290809\
    31102669746757617580429 -99 22518131352141824;515452573002952006641 -74 22518131350048768;\
    3954851868089491610571 -75 22518131350045184"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v2

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource109Upper.rows.drop 721).take 168) =
      ((EN.Certificate.ReplayResidualRows.Block109UpperMerge06Part0000Slice001.rows).drop
        209).take 168 := by
  have h := PrefixCheckMain.one 209 168
    EN.Certificate.ReplayResidualRows.Merge00Part0765Slice002.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0765Slice002.leftWindowLength1 (by decide)
  exact PrefixCheckMain.finish h

private theorem rightWindowLength3 :
    EN.Certificate.ReplayResidualRows.Block110UpperMerge07Part0000Slice003.rows.length = 170
    := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource110.rows.drop 1242).take 395) =
      ((EN.Certificate.ReplayResidualRows.Block110UpperMerge07Part0000Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Block110UpperMerge07Part0000Slice003.rows).drop
        218).take 395 := by
  have h := PrefixCheckMain.two 218 395 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0765Slice002.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0765Slice002.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0765Slice002.rightWindowLength2
      EN.Certificate.ReplayResidualRows.Merge00Part0765Slice003.rightWindowLength3 (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 563
    (certificateNumeral% "507568438093749952101738666035165960104011441861048809955956546173427\
    4113344166485518052596152059587891861966892190660156734470478051743106110785912024781683\
    0205866885519659678656358622537976246332062138407753555563525875147337749189333253946383\
    280849170622023009488818253204785074623829")
    ((EN.Certificate.ReplayResidualRows.BlockSource109Upper.rows.drop 721).take 168)
      ((EN.Certificate.ReplayResidualRows.BlockSource110.rows.drop 1242).take 395) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0765Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0765Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-19421476788415609958745 -77 22518131\
    350044736;-14316211723372075998435 -77 22518131350044680;-2657671402544786475787369139487 \
    -103 22518131350044672;-146722904021093 -51 18014465156973120;-340430368883345 -51 1801446\
    5156972672;-88073888816437 -51 18014465156972616;-967574990187551 -51 18014465156972609;-8\
    14421244055147 -51 18014465156972608;-75822545945063 -50 18014465156972553;-1954145777817\
    1 -48 18014465156972546;-328122387813777 -51 18014465156972545;-33908298463111 -50 1801446\
    5156972544;-20123596534867 -51 18014465154875968;-451102182645 -48 18014465154875520;10827\
    6889036167 -51 18014465154875464;-271087093759369 -51 18014465154875457;63874527131875 -4\
    9 18014465154875456;38780248189711 -50 18014465154875408;-111337531819891 -51 180144651548\
    75401;198368486004609 -50 18014465154875400;-83184873196899 -50 18014465154875394;-5550851\
    03377217 -51 18014465154875393;-76110946711075 -51 18014465154875392;-9300075422529 -50 18\
    014465152779264;-5841064705621 -49 18014465152778816;141857959372325 -50 18014465152778753\
    \x3b133960418010077 -51 18014465152778752;-20075182705473 -50 18014465152778368;-710966401\
    2851 -49 18014465152778305;-96644776483283 -49 18014465152778304;11720574629821 -48 180144\
    65152778249;151281524206233 -51 18014465152778242;202298115687111 -51 18014465152778241;-6\
    75609824811043 -51 18014465152778240;584485615615957 -52 18014465150682112;11725821648197 \
    -48 18014465150681664;6132580017845 -45 18014465150681608;4990449012645 -47 18014465150681\
    601;14586145933975 -47 18014465150681600;556864418301529 -52 18014465150681216;73698237374\
    323 -50 18014465150681160;75522928016221 -50 18014465150681153;63810929757183 -48 18014465\
    150681152;598873912840045 -52 18014465150681104;-843808528199 -49 18014465150681097;111590\
    579086951 -49 18014465150681096;705430374366179 -52 18014465150681090;323606369762359 -51 \
    18014465150681089;527383484998593 -50 18014465150681088;16974800416057 -50 180144650835732\
    48;31822858289 -43 18014465083572800;84353309236753 -50 18014465083572744;-12150239352782\
    7 -51 18014465083572737;46381276209939 -50 18014465083572736;-29704369004181 -50 180144650\
    83572352;3917072256127 -46 18014465083572296;-45139609788751 -49 18014465083572289;-204500\
    82381993 -51 18014465083572288;128626870800737 -51 18014465083572240;-131382401412393 -51 \
    18014465083572233;141823275753057 -50 18014465083572232;-17589413440271 -51 18014465083572\
    226;-413133392133559 -51 18014465083572225;-32821828085839 -49 18014465083572224;920063472\
    443 -48 18014465081475648;86657760346319 -52 18014465081475200;13493301698611 -50 18014465\
    081475137;44513669250013 -51 18014465081475136;-22663321611199 -51 18014465081475081;11423\
    3392727009 -52 18014465081475074;4498140763513 -49 18014465081475073;34215745937607 -50 18\
    014465081475072;209575646513945 -51 18014463009488968;-121856453880577 -51 180144630094889\
    61;2997804550457 -51 18014463009488905;-164201195303067 -50 18014463009488898;994018359553\
    2814820277 -76 18014463009488897;182918821261841692539416638461 -102 18014463009488896;868\
    57065471509 -51 18014463005295616;291345862414789 -51 18014463005295168;-29267193292835 -5\
    1 18014463005295105;-18380313597992306788065 -77 18014463005295104;-9501194901381 -49 1801\
    4463005294720;-20705594764495 -49 18014463005294657;-38891629292792053896807 -77 180144630\
    05294656;-125710798837405 -49 18014463005294601;-149615246120503 -51 18014463005294594;-44\
    57190486815840767623 -75 18014463005294593;-474492174127152813365272714539 -103 1801446300\
    5294592;251958593358891 -51 18014463003197960;-193017865101609 -51 18014463003197512;14181\
    9688836433 -51 18014463003197505;899413411110667 -52 18014463003197456;-24700504995631 -5\
    0 18014463003197449;-16422720765522030401043 -77 18014463003197448;536644136687095 -51 180\
    14463003197442;2749384439828019021915 -75 18014463003197441;413890218231293362555233952983\
    9 -104 18014463003197440"
theorem prefixPageLength : rows.length = 98 := by decide +kernel

-- Residual merge page-window format v2

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource109Upper.rows.drop 889).take 29) =
      ((EN.Certificate.ReplayResidualRows.Block109UpperMerge06Part0000Slice001.rows).drop
        377).take 29 := by
  have h := PrefixCheckMain.one 377 29
    EN.Certificate.ReplayResidualRows.Merge00Part0765Slice002.leftWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0765Slice002.leftWindowLength1 (by decide)
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.BlockSource110.rows.drop 1637).take 69) =
      ((EN.Certificate.ReplayResidualRows.Block110UpperMerge07Part0000Slice003.rows).drop
        101).take 69 := by
  have h := PrefixCheckMain.one 101 69 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0765Slice002.rightWindowLength0
    EN.Certificate.ReplayResidualRows.Merge00Part0765Slice002.rightWindowLength1)
    EN.Certificate.ReplayResidualRows.Merge00Part0765Slice002.rightWindowLength2)
    EN.Certificate.ReplayResidualRows.Merge00Part0765Slice003.rightWindowLength3 (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 98 7433581732843541047178572757549453835326784
    ((EN.Certificate.ReplayResidualRows.BlockSource109Upper.rows.drop 889).take 29)
      ((EN.Certificate.ReplayResidualRows.BlockSource110.rows.drop 1637).take 69) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge00Part0765Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0765



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource109Upper.source ++
    EN.Certificate.ReplayResidualRows.BlockSource110.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(262, 473,
    (certificateNumeral% "268993102206018045389856801658992317568974252362096747083408963692805\
    9194525481440132300624440842636468783895802754708682200874698221259772297094075388424594\
    0118592319732821589797749751812539699049886171410181589280218116205837211143410122916517\
    348002824947832929415424784540967061032765252684835542357")
    ), (261, 404,
    (certificateNumeral% "164370962984905679809134672732754235635272889540342387281727913368132\
    4367583479359328106727075705321458767970804685958843357858613468243990949874502174295750\
    5686421299671301507981092028399238870886538058956561864066276809120043230678461552223159\
    917969628979487117869818125578166720900038481237")
    ), (198, 365,
    (certificateNumeral% "139519347815171793638337912658324978085615111513229966877916545908772\
    6121008719995737664541015407417077433055466881842966907490936727727573686744177123020857\
    7246605506792768970516088995213722034908929975161045370726641920772694794643661561412388\
    277010123404095203362055326872291388677168853299844437")
    ), (168, 395,
    (certificateNumeral% "507568438093749952101738666035165960104011441861048809955956546173427\
    4113344166485518052596152059587891861966892190660156734470478051743106110785912024781683\
    0205866885519659678656358622537976246332062138407753555563525875147337749189333253946383\
    280849170622023009488818253204785074623829")
    ), (29, 69, 7433581732843541047178572757549453835326784)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0765Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0765Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0765Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0765Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0765Slice004.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.BlockSource109Upper.rows
    EN.Certificate.ReplayResidualRows.BlockSource110.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.BlockSource109Upper.rows.drop 918 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  have rightEnd : EN.Certificate.ReplayResidualRows.BlockSource110.rows.drop 1706 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, Nat.reduceAdd,
    EN.Certificate.ReplayResidualRows.Merge00Part0765Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0765Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0765Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0765Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0765Slice004.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource109Upper.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource110.checked).trans
    (ReplayPlan000325.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.BlockSource109Upper.rows
      EN.Certificate.ReplayResidualRows.BlockSource110.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource109Upper.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource110.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.BlockSource109Upper.rows
      EN.Certificate.ReplayResidualRows.BlockSource110.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0765
end
