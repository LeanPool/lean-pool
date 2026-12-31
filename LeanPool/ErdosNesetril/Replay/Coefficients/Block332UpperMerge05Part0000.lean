/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.PrefixCheck326337
public import LeanPool.ErdosNesetril.Replay.ReplayPlan326337
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Replay.Coefficients.Block332UpperMerge04Part0000

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Block332UpperMerge05Part0000Slice000 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge01Part0015Slice000.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge01Part0015Slice000.prefixPageLength

theorem checked : ReplayPlan326337.merge 512 0
    [] (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.take 512) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice001.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice001.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 512).take 512) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice001.rows.drop 0).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.one 0 512
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice001.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice002.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice012.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 512).take 512)
      = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice002.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice002.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 1024).take 512) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice002.rows.drop 0).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.one 0 512 (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice002.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice012.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 1024).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice003.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice003.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 1536).take 512) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice003.rows.drop 0).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.one 0 512 (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice003.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice012.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 1536).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice004.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice004.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 2048).take 512) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice004.rows.drop 0).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.one 0 512
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice004.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice012.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 2048).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice005.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice005.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 2560).take 512) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice005.rows.drop 0).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.one 0 512 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice005.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice012.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 2560).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice006.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice006.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 3072).take 512) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice006.rows.drop 0).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.one 0 512 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice006.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice012.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 3072).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice007.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice007.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 3584).take 512) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice007.rows.drop 0).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.one 0 512
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice007.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice012.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 3584).take
      512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice008



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2169361244971 -50 16775333;7657544881\
    17 -47 16775244;1092371866359 -51 16775243;344531991051 -49 16775242;-15989928984575 -50 1\
    6775240;3103928765809 -48 16775239;6539851857801 -51 16775237;-25564092200293 -51 16775235\
    \x3b842619475631 -47 16775234;-21084309200065 -50 16775211;9434187038957 -51 16775210;1139\
    3327797169 -51 16775207;-8813338004333 -50 16775206;17389083995645 -50 16775205;1815234893\
    0283 -51 16775202;14410676196729 -51 16775201;-7400854732355 -51 16711020;-7186513150129 -\
    51 16711019;-4769717231103 -51 16710987;2459511552767 -50 16710892;-10106664663815 -51 167\
    10891;-13179519925427 -51 16710827;-6942963295969 -51 16710826;-12714891393991 -51 1671082\
    3;7627576481879 -50 16710821;-7685490021789 -49 16710732;4129002406999 -51 16710731;490547\
    205203 -50 16710730;-20563885343275 -51 16710728;15662079999861 -51 16710727;147958429837 \
    -51 16710725;-4066755068677 -50 16710723;8811454189609 -51 16710722;13873552779845 -51 167\
    10699;533921798051 -49 16710698;-2830449022591 -49 16710695;345790467479 -47 16710693;3440\
    54746747 -45 16710690;729060180521 -50 16710689;5480830760013 -50 16710667;1964158308429 -\
    50 16710661;23470656075377 -51 16710658;7913531172109 -51 16710657;42484987711281 -51 1670\
    9996;15308347120335 -50 16709995;-1459548674623 -51 16709963;6813662767475 -50 16709868;-1\
    870302979693 -50 16709867;-98742997907423 -51 16709803;-35587071142435 -51 16709802;-48017\
    067554225 -51 16709799;2346108224443 -47 16709797;10160584804717 -51 16709708;-37876805085\
    037 -51 16709707;-2838330490319 -47 16709706;-20257975719897 -50 16709704;20877168223847 -\
    51 16709703;7965189299991 -51 16709701;-36238814230909 -51 16709699;10401594243417 -49 167\
    09698;29040435381513 -51 16709675;2378050777265 -49 16709674;8376659800775 -51 16709671;-3\
    748464423277 -51 16709669;-2690546738675 -51 16709666;1137334836265 -50 16709665;-58914587\
    08137 -51 16252237;1701955903699 -47 16252234;75273492040277 -51 16252141;2527608975349 -4\
    7 16252140;33756009769417 -51 16252139;67579020304805 -51 16252138;41455529270119 -51 1625\
    2136;34313586110507 -51 16252135;7920733195291 -50 16252106;-16047577096521 -50 16252103;-\
    306066260343 -51 16252102;-9475216240187 -51 16252045;2776134619411 -48 16252043;-21811375\
    593747 -51 16252042;-29237992888869 -50 16252039;20306370128655 -51 16252038;1804637981982\
    9 -51 16252037;-10020564436911 -50 16252036;-9699813763295 -51 16251978;7717375513575 -51 \
    16251976;-7099258473827 -50 16251975;-1353997332201 -49 16251974;-1118753630655 -48 162519\
    72;220934433315 -46 16251971;-34605404989875 -51 16251970;15233085292513 -50 16251917;9566\
    816399285 -49 16251915;22299799576797 -51 16251914;-1383398796675 -47 16251911;58785436120\
    15 -51 16251910;49653615358655 -51 16251909;31767006496197 -51 16251908;26902881129671 -5\
    1 16251906;-15516036263465 -51 16251905;3847983241123 -50 16251904;-8798548518235 -51 1625\
    0285;-2784174817987 -49 16250221;-34300997855519 -51 16250220;9091717541673 -51 16250219;-\
    3169295249223 -50 16250189;-48863707617167 -51 16250187;-5372409586673 -50 16250186;129612\
    31242831 -50 16250093;2474487971183 -51 16250092;-13750573506287 -50 16250091;-27254985942\
    275 -50 16250090;-43327890086735 -51 16250088;-34442170521373 -51 16250087;-2297624821827\
    5 -51 16250061;-10872840097333 -51 16250059;39547153882447 -51 16250058;-655821190381 -48 \
    16250055;-3464352294355 -51 16250054;-2363461052805 -47 16250029;-13833958155139 -49 16250\
    027;7877175277097 -50 16250026;6815313010061 -50 16250023;7908087846655 -51 16250022;68996\
    41091337 -50 16250021;-18344921710877 -51 16249997;-28149088264325 -51 16249995;1857475395\
    241 -49 16249994;-788008044921 -48 16249991;-4939761903711 -50 16249990;17312621699683 -5\
    1 16249989;3694933566277 -48 16249988;19851562501627 -50 16249933;11789049877381 -51 16249\
    932;13034821370093 -51 16249931;17784982377089 -51 16249930;-14992098102275 -49 16249928;9\
    506674275225 -50 16249927;-34319816660363 -51 16249926;-16712756841473 -51 16249925;293132\
    81716687 -50 16249924;-3232672379789 -51 16249923;18354929161981 -50 16249922;133434162930\
    91 -50 16249869;-17510598062873 -51 16249867;-2437445809989 -50 16249866;-18249489124703 -\
    51 16249863;-8827858820461 -50 16249862;-5546971640179 -51 16249861;2423799188521 -47 1624\
    9860;50369913883717 -51 16249858;6482802470335 -50 16249856;547065152019 -45 16249165;-517\
    9571032319 -49 16249162;67289825723737 -51 16249069;1896697776797 -49 16249068;53409815456\
    83 -50 16249067;-42120636058089 -51 16249066;-33452652677023 -51 16249064;28713801966461 -\
    51 16249063;-3938899677807 -51 16249034;-15064861952939 -50 16249031;-913661420011 -49 162\
    49030;2346287763457 -50 16248973;-14865051880135 -51 16248971;-3295806510671 -50 16248970;\
    -8226785689973 -50 16248967;1022908307207 -49 16248966;-41379371797 -49 16248906;-57823060\
    24085 -50 16248904;18875281908553 -51 16248903;11875077169443 -51 16248902;-1596143683894\
    7 -51 16243853;-378816178299 -47 16243850;-5534020302153 -48 16243848;8404881575693 -51 16\
    243845;17398670247607 -51 16243844;-4257009011157 -49 16243786;-23961407989721 -51 1624378\
    4;-19528224579337 -51 16243783;3442786245021 -48 16243780;5154442247759 -50 16243778;-2456\
    7932891221 -51 16243724;2193294121357 -51 16243723;39646929840245 -51 16243717;58987096242\
    33 -49 16243716;-21823482228109 -51 16243714;-8936336604029 -51 16243713;-717156336103 -4\
    7 16243712;-18437628693869 -51 16186701;-1001100172929 -50 16186698;-44169673090379 -51 16\
    186605;19113253894017 -51 16186604;5386062588133 -50 16186603;-10734228208237 -49 16186602\
    \x3b15346354143131 -51 16186600;-5421311129097 -51 16186599;29091384850115 -51 16186509;-1\
    1547434297605 -50 16186507;55182481624427 -51 16186506;356295886445 -47 16186503;-46908438\
    217919 -51 16186501;-47220260890229 -51 16186500;-18192388745709 -51 16186442;-19053796067\
    961 -51 16186440;1007718820641 -48 16186439;-4678444419189 -51 16186436;-15453203831835 -5\
    1 16186435;26116810183685 -51 16186434;608335562903 -51 16186381;-4969517087119 -51 161863\
    79;5947646887495 -50 16186378;31161516671623 -51 16186375;30082277641905 -51 16186373;6495\
    10127113 -48 16186372;15281820666941 -51 16186370;839370980965 -46 16186369;1761812787713\
    3 -51 16186368;-46633131280495 -51 16184653;-20092545345363 -51 16184651;-21459361291009 -\
    51 16184650;2468939506893 -48 16184557;28006409796915 -51 16184556;14060673179451 -51 1618\
    4555;-4712486458117 -50 16184554;15241363878307 -50 16184552;34689181255569 -51 16184551;-\
    17751939735435 -51 16184493;-1500300314077 -50 16184491;-8450473378645 -50 16184490;-50306\
    73413851 -51 16184487;14180266316371 -51 16184485;-64290636710433 -51 16184461;-1060895283\
    36327 -51 16184459;48936325417455 -51 16184458;-86612527694535 -50 16184455;3622035541581 \
    -49 16184453;28920226919647 -50 16184452;-78525588640163 -51 16184397;-19505073080549 -51 \
    16184396;-28420531352057 -51 16184395;16212862157245 -51 16184394;11388588753603 -51 16184\
    392;-5402593828989 -51 16184391;-13223746944031 -51 16184389;-1820785773849 -49 16184388;-\
    13017410879263 -50 16184387;36687521713569 -51 16184386;3852148080785 -51 16184333;3103065\
    850159 -51 16184331;-4998159049239 -50 16184330;10591044606383 -49 16184327;731683743491 -\
    47 16184325;-65904138039 -47 16184324;11544580395067 -51 16184322;-2153136646879 -49 16184\
    320;-656817575325 -48 16178509;964823518419 -48 16178506;-42433093153771 -51 16178445;1708\
    478797987 -49 16178444;-6400626864429 -50 16178442;1216399858167 -48 16178440;210866232083\
    5 -50 16178413;674366755615 -51 16178412;9427685569653 -51 16178411;-6299843242109 -51 161\
    78410;-976909561985 -46 16178408;6317264641543 -51 16178407;-1638311233949 -46 16178317;-3\
    1894968176735 -51 16178316;-3207858616927 -51 16178315;-2904035159241 -49 16178314;4649420\
    43075 -51 16178312;-8133634066055 -49 16178311;-1905212114869 -49 16178309;-1452201341397\
    3 -51 16178308;-4173901657525 -48 16178250;838645469147 -45 16178248;6762373198637 -50 161\
    78247;-19877777804037 -51 16178244;-10747112798133 -50 16178242;-305656822737 -50 16178189\
    \x3b10594683153021 -49 16178188;-13229155505783 -51 16178187;-1661036196823 -48 16178186;-\
    6263521003505 -49 16178184;-493384935307 -47 16178183;-15299923869943 -50 16178181;-230356\
    27977313 -51 16178180;-12252788487769 -50 16178178;-6718206825793 -51 16178177;-2325783024\
    6739 -51 16178176;23787579635871 -51 16176301;-29908743205363 -51 16176300;10742549813651 \
    -50 16176299;13689183176409 -50 16176298;225652843601 -51 16176293;-536337405561 -47 16176\
    269;-19679888822033 -51 16176268;-3762182687883 -51 16176267;15363100581655 -51 16176266;-\
    2687047650451 -50 16176264;-17074733658709 -50 16176261;5954571159075 -50 16176260;-154319\
    15028441 -51 16176205;-2078900605765 -51 16176204;-43398473655339 -51 16176203;31370316504\
    473 -51 16176202;3586226818475 -49 16176200;-49500196278671 -51 16176199;38174800341991 -5\
    1 16176197;10693411575077 -51 16176196;-13455294324611 -50 16176194;99930905681 -45 161761\
    40;990674544821 -49 16176139;-1031243585627 -50 16176133;-3828121691143 -51 16176132;12311\
    170508075 -49 16176130;-6830012633983 -51 16176128;-13695306173893 -51 15727852;-138590956\
    55473 -51 15727851;-15101993869585 -51 15727848;-24141130101525 -51 15727847;874740888637 \
    -48 15727815;10987956667935 -48 15727783;-5206435100955 -51 15727782;-16822640543927 -51 1\
    5727781;64826111516919 -51 15727688;-7394407717395 -51 15727687;-2601010704489 -50 1572768\
    6;21282824815655 -51 15727685;431762853487 -47 15727683;10846551706241 -51 15727682;284209\
    26995303 -51 15727627;-59195976439 -47 15727623;1356672670417 -51 15727622;-1029442200817\
    3 -51 15727621;6638609591857 -50 15727618;2750561492869 -51 15727617;7273364340673 -51 157\
    27616;2820570809829 -49 15725804;146918171947 -48 15725803;-12317533730837 -51 15725800;-1\
    054597066995 -47 15725799;-1667345578509 -50 15725767;7558637097947 -50 15725739;-14920306\
    0117 -44 15725735;843518760801 -50 15725734;-167959194975 -47 15725733;705664250859 -46 15\
    725644;255653533673 -49 15725643;36275506710193 -51 15725640;9816399090503 -51 15725639;14\
    03643775263 -50 15725638;-38716609659447 -51 15725637;11340306037265 -51 15725635;-8108061\
    564717 -50 15725634;860924787539 -51 15725579;-21429312693665 -51 15725575;-1455010217427 \
    -50 15725574;23487059909793 -51 15725573;1805213505529 -49 15725570;-2068991138535 -50 157\
    25568;3166109041367 -49 15711533;-1724401461175 -51 15711529;7974872452023 -51 15711469;-1\
    2592983940137 -51 15711468;6666890430711 -50 15711467;12319222066403 -50 15711465;94034378\
    20263 -51 15711464;-3010131743351 -51 15711463;-3016312617161 -50 15711433;2342890146575 -\
    50 15711431;1016403206239 -50 15711401;1210111484575 -51 15711399;-6840382342271 -50 15711\
    398;284256385837 -49 15711397;41802998882491 -51 15711305;2335969587287 -48 15711304;31750\
    142003991 -51 15711303;3269901404493 -50 15711302;11632618962875 -51 15711301;472482772325\
    1 -48 15711299;-12969036595887 -51 15711298;14629172959235 -51 15711245;13676956873713 -5\
    0 15711243;13144209112131 -50 15711241;-8945673577817 -51 15711239;-5976656314171 -51 1571\
    1238;3707261259493 -48 15711237;-28846186706013 -51 15711234;-2298286743893 -51 15711233;3\
    578333541183 -51 15711232;1077337186287 -48 15709485;-745364755007 -50 15709483;-933294315\
    0067 -50 15709481;3462504470463 -49 15709421;855577848429 -51 15709420;2750270169397 -49 1\
    5709419;-3805711644125 -49 15709417;-1026793236591 -51 15709416;-6415483180677 -50 1570941\
    5;8355788786851 -51 15709385;3375047343687 -48 15709383;-5196983627929 -51 15709357;298910\
    44597965 -51 15709355;-4013389917441 -49 15709353;9994579522221 -51 15709351;891852710665\
    7 -51 15709350;-7705081890125 -51 15709349;-7972946929579 -50 15709261;18329167490775 -50 \
    15709260;-561317899075 -48 15709259;-52208364735675 -51 15709257;-43068016786181 -51 15709\
    256;-51829390723973 -51 15709255;663854929995 -49 15709254;9805628829289 -49 15709253;-161\
    17597480719 -50 15709251;-5717836352729 -51 15709250;-1043115396135 -51 15709197;-32720065\
    57775 -50 15709195;19157676135897 -51 15709193;21505581739247 -51 15709191;-5830785617295 \
    -51 15709190;996434191153 -51 15709189;-2088850264365 -49 15709186;-335076207153 -48 15709\
    184;5026041923589 -51 15662316;-28599190258847 -51 15662315;2211535031057 -48 15662312;-25\
    4072140063 -46 15662311;26895134371051 -51 15662247;38293739355 -43 15662245;-186255418397\
    45 -50 15662152;3127830379777 -47 15662151;-3150698528977 -50 15662149;1465458072243 -49 1\
    5662147;-18166325017329 -51 15662146;-10050029496463 -50 15662091;6142458950983 -51 156620\
    87;-586537265019 -51 15662085;-26615533078903 -50 15662082;4957753572139 -51 15662081;8145\
    79033063 -50 15662080;-2459772962505 -47 15660268;6187430136523 -51 15660267;736050257978\
    5 -51 15660264;-1239205933153 -49 15660263;-53315306371713 -51 15660203;33254480059 -49 15\
    660199;-64308166122153 -51 15660197;8289290858657 -50 15660108;-40840871072531 -51 1566010\
    7;14425655956757 -51 15660104;-146799059467 -48 15660103;-3175910116009 -47 15660101;24038\
    306226007 -51 15660099;-33451171097 -51 15660098;408357290323 -51 15660043;480101182579 -5\
    0 15660039;-2854662433417 -50 15660037;9323581826561 -51 15660034;255993103005 -46 1566003\
    2;5226872135697 -50 15645997;-8798548518235 -51 15645993;-1724420191131 -49 15645933;-5721\
    659151071 -51 15645932;6143218626657 -51 15645931;-4879133198859 -48 15645929;-56500445714\
    95 -51 15645928;7083912664021 -49 15645927;3491553777081 -51 15645865;59282317322937 -51 1\
    5645863;-13257110615409 -51 15645861;-4298481551183 -50 15645769;41951749799537 -51 156457\
    68;11566437694847 -50 15645767;8839307288903 -50 15645765;-614682356933 -45 15645763;-7155\
    746549807 -51 15645762;-1448482028373 -50 15645709;-22548762054719 -51 15645707;-106253722\
    6627 -48 15645705;12390924628305 -50 15645703;8984246937429 -49 15645701;-655870256517 -5\
    1 15645698;6574141456753 -51 15645697;153432161235 -50 15645696;2346287763457 -50 15643949\
    \x3b-11208897685891 -50 15643947;-5179571032319 -49 15643945;-14865051880135 -51 15643885;\
    -37142694234569 -51 15643884;-15786829592305 -51 15643883;16304058767705 -51 15643881;-895\
    1844264869 -51 15643880;17328777377099 -50 15643879;-3295806510671 -50 15643821;-499169945\
    31731 -51 15643819;-8790105036849 -49 15643817;-44399444954355 -50 15643815;2460735444956\
    5 -51 15643813;-8226785689973 -50 15643725;-9137477475625 -49 15643724;-16673372239773 -5\
    1 15643723;4082271091697 -48 15643721;-3200696099161 -51 15643720;-12365209697611 -49 1564\
    3719;-8676148193325 -51 15643717;-3360092178701 -49 15643715;9327432610017 -50 15643714"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 4096).take 291) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice008.rows.drop 0).take
        291 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.one 0 291 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice008.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice012.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 569
    (certificateNumeral% "756335911294445324095534062739689804808210506283226219927402657610098\
    0244795545964634710630812906515360264353220685091128997363599838467364941899962681927593\
    6026384467877114399454786004447722363158240119789560361459031927162849816512129286284312\
    6806558478485312440700670414509397")
    (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.rows.take 278)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 4096).take 291)
      = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice009



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1022908307207 -49 15643661;1230725195\
    2261 -50 15643659;-3534890727065 -48 15643657;4301255035277 -50 15643655;4006612494461 -4\
    9 15643653;-11283913529387 -50 15643650;-4085271212075 -51 15643648;-3393949942909 -50 838\
    7948;2731802595051 -50 8387947;3835333807057 -48 8387723;11565898787415 -51 8387722;614714\
    5499809 -50 8387721;-12639836836457 -51 8387717;-2455866263389 -48 8387716;11175693032181 \
    -50 8387660;-38508333342385 -51 8387659;1377301766261 -48 8387657;-12757894533405 -51 8387\
    656;1824849609183 -48 8387655;-16478505159969 -49 8387652;13470687474223 -51 8387651;81307\
    45578309 -51 8387650;-6988246395805 -50 8387627;19166042335673 -50 8387625;3759084244471 -\
    50 8387623;-86743665305 -50 8387622;19083555793731 -50 8387620;-5522529793361 -51 8387618;\
    -197945219471 -50 8387617;15369943134193 -51 8387595;-17161888977611 -51 8387588;157424308\
    09545 -51 8387586;3650665790389 -51 8387585;49971333555 -45 8386924;1168141919181 -51 8386\
    923;8154754024523 -49 8386699;3562425636635 -51 8386698;-5116922918825 -50 8386697;9791858\
    745163 -51 8386693;10943007223155 -50 8386692;-33193366558277 -51 8386636;6656400110283 -5\
    0 8386635;15567687552197 -49 8386633;-43545751581741 -51 8386632;30166318634839 -50 838663\
    1;11672279683487 -49 8386628;-71757270350377 -51 8386627;15278383013141 -50 8386626;525035\
    2784459 -51 8386603;2394054978291 -50 8386601;1199662509927 -49 8386599;3437909687779 -51 \
    8386598;-27590578681781 -51 8386596;19566260132447 -51 8386594;-2351861809223 -49 8386593;\
    10915903627403 -51 8322412;8683341719987 -50 8322411;-9243460093097 -51 8322347;1176176564\
    8395 -51 8322284;-9913264452549 -51 8322283;20691667697865 -51 8322187;243681201617 -51 83\
    22186;4622241756587 -51 8322185;2743782944231 -47 8322183;-3303847326999 -50 8322181;20757\
    59699191 -49 8322180;-664250170425 -47 8322124;3280975376859 -48 8322123;16916531197293 -5\
    1 8322121;-18402626587469 -50 8322120;38160315305467 -51 8322119;52293430140429 -51 832211\
    6;7360994990737 -51 8322115;-5649626834453 -49 8322114;5104067100755 -50 8322091;-12756163\
    62465 -49 8322089;-1101494540015 -49 8322087;-26226987967343 -51 8322084;-3524908002095 -5\
    0 8322082;1019440186955 -50 8322081;5662673468619 -50 8322059;6578192091129 -49 8322052;-4\
    350368248633 -50 8322050;155725260973 -51 8322049;-1439910133259 -46 8321388;329482031154\
    3 -51 8321387;-6599737417475 -50 8321323;-40926850624203 -51 8321260;-8753230486711 -51 83\
    21259;10540145120711 -49 8321163;2684305577879 -51 8321162;5461144720653 -51 8321161;-4648\
    4948354369 -51 8321159;-6552510374065 -51 8321157;-1866596264551 -51 8321156;-32541520821\
    1 -51 8321100;-2498037191651 -51 8321099;-9980607325581 -51 8321097;-22423283667437 -50 83\
    21096;35186187240997 -50 8321095;5018744490149 -51 8321092;-14942276773855 -49 8321091;280\
    02424788621 -49 8321090;-228771452017 -50 8321067;-1501420986127 -49 8321065;-559019493426\
    9 -50 8321063;33379349276013 -51 8321060;6961892795031 -50 8321058;-1610891879933 -51 8321\
    057;6606974356387 -50 8125836;-24157338828413 -51 8125804;3232937768433 -50 8125803;-20640\
    99640699 -47 8125740;60992852573039 -51 8125739;-34565685884295 -51 8125738;9975746299599 \
    -50 8125737;-17395786674189 -50 8125676;24562022550281 -51 8125675;11694496245027 -50 8125\
    673;7429712223143 -51 8125671;-4992114715177 -51 8125644;1682881588023 -51 8125643;-127072\
    89260129 -50 8125641;20495873504663 -51 8125639;6606612884817 -50 8125580;31379063637671 -\
    51 8125579;1601512401149 -48 8125578;-2176944632745 -50 8125577;1871725302655 -51 8125575;\
    16440698401955 -50 8125574;-17693896444535 -51 8125573;20813614821141 -51 8125572;53879752\
    764757 -51 8125548;-18836742478695 -50 8125547;-5880128759103 -50 8125545;-5600150726097 -\
    48 8125543;18455726480917 -50 8125542;-27464694273139 -50 8125540;117110594487 -50 8125539\
    \x3b-26545704111123 -51 8125516;-14062406562445 -51 8125515;-24620772049141 -51 8125513;24\
    711755046655 -50 8125511;-4992788697979 -51 8125510;15639031267141 -49 8125508;39194285913\
    681 -51 8125507;-76029171257699 -51 8125506;323770585249 -48 8125484;9071828427729 -50 812\
    5483;39468526917137 -51 8125481;1822573463951 -50 8125479;3064973780725 -51 8125478;756657\
    6723261 -49 8125476;2324277951477 -50 8125475;-22017801901933 -50 8125474;-1045891813933 -\
    50 8125473;-7615850928119 -50 8125452;8169281257283 -50 8125451;28262223916787 -51 8125449\
    \x3b-4663992180915 -50 8125447;10137657250049 -51 8125446;9249630686483 -50 8125444;-11050\
    773645209 -50 8125443;-24875820533107 -51 8125442;-7503826965589 -51 8125441;893261903793 \
    -48 8125440;1847002513559 -49 8124812;11142549546003 -50 8124780;-928780564961 -49 8124779\
    \x3b8453805594279 -51 8124716;-15377877353009 -51 8124715;-3501256440873 -51 8124652;-3763\
    857483177 -50 8124651;16646410754329 -51 8124620;-13397567344085 -51 8124619;186102030531\
    1 -48 8124556;-5035916480575 -51 8124555;-7905627796199 -51 8124554;-15757022009 -47 81245\
    53;251971171753 -51 8124551;-608927881269 -47 8124550;4983463145271 -50 8124549;-109657047\
    777 -47 8124548;-28643305292189 -50 8124524;-14306068925411 -51 8124523;-240749122167 -46 \
    8124521;-13708295421861 -49 8124519;-6742627015769 -50 8124518;1839786176101 -51 8124516;2\
    09339004387 -44 8124515;64745271996639 -51 8124492;16436253147597 -51 8124491;908747846572\
    5 -51 8124489;22955682929025 -51 8124487;13477781006573 -51 8124486;8813350828425 -50 8124\
    484;-36871777470119 -51 8124483;-1965240481899 -51 8124482;1242704030657 -49 8124460;21744\
    623865995 -51 8124459;5099900111585 -50 8124457;5632341409229 -51 8124455;1610923101245 -4\
    9 8124454;6303514867539 -51 8124452;-248103943475 -50 8124451;8659703918287 -51 8124450;86\
    72218500549 -51 8124449;127761587061 -46 8123692;12643411525323 -51 8123691;6083266122313 \
    -51 8123690;38298095972423 -51 8123689;14186860430373 -50 8123628;-2561091177079 -50 81236\
    27;-55014476706449 -51 8123625;-2517068406387 -48 8123623;-7585747932869 -50 8123593;19450\
    44305211 -50 8123591;-12967215239631 -51 8123532;-10335705971657 -50 8123531;317843986510\
    9 -49 8123530;6733784470897 -50 8123529;-1834700661485 -49 8123527;11054266482261 -51 8123\
    526;29716704173539 -51 8123525;4834973208521 -51 8123524;-23914814938803 -51 8123500;-5613\
    743622151 -49 8123499;-10850339769145 -51 8123497;-2290289166593 -49 8123495;101176468933\
    3 -47 8123494;9483327998825 -50 8123492;16930294812707 -51 8123491;-19125911617773 -51 812\
    3468;-3139526866163 -50 8123467;-43336208704809 -51 8123465;6829003121627 -51 8123463;-417\
    54768825439 -51 8123462;-8610049078633 -50 8123460;5781149053879 -50 8123459;1161397335693\
    3 -50 8123458;-14107740085919 -51 8123404;1199045280719 -50 8123403;11088784608061 -51 812\
    3401;-123881549895 -48 8123399;-4322993639875 -51 8123398;33315221986039 -51 8123396;14124\
    33857263 -49 8123395;1140137262599 -49 8123394;-3816086417461 -50 8123392;-439448312977 -4\
    6 8121484;-34916272966645 -51 8121483;5243484871181 -51 8121482;-2264485832121 -48 8121481\
    \x3b-7089856632359 -49 8121477;-11671237983497 -51 8121476;-25356833511979 -51 8121452;-32\
    102915867297 -51 8121451;-9327016511539 -49 8121449;-1734481416191 -48 8121447;-1192111721\
    7613 -51 8121444;45544184365 -45 8121443;8962936780227 -51 8121385;1496345884927 -49 81213\
    83;-3408603795177 -50 8121380;13394963552745 -51 8121379;1571964878713 -50 8121355;1623887\
    2180429 -51 8121348;1842703892067 -48 8121347;256186831843 -51 8121345;-764035398541 -49 8\
    121344;5480573830075 -51 8060300;9315403048817 -50 8060268;3545840694603 -51 8060267;-1048\
    7694957311 -49 8060204;2295711649273 -50 8060203;-1688855854305 -51 8060202;4300453870831 \
    -51 8060201;-11352560862633 -50 8060140;667140727899 -46 8060139;-14253637175541 -50 80601\
    37;220650252629 -48 8060135;15644110593021 -50 8060044;-60831538261711 -51 8060043;-109724\
    75897837 -51 8060042;-13015154682605 -50 8060041;-6593660630373 -48 8060039;2873118496520\
    7 -51 8060037;15774903676643 -51 8060036;8143328438211 -51 8060012;24045518995511 -51 8060\
    011;11359940351611 -51 8060009;-3622306608317 -50 8060007;5590894360047 -51 8060004;-78310\
    216816235 -51 8060003;-512752061637 -47 8059980;-15656570724491 -51 8059979;2444488852304\
    5 -51 8059977;-415697198955 -51 8059975;36330712091177 -51 8059972;-16926055704581 -51 805\
    9971;36488646664911 -51 8059970;-35023457235 -45 8059948;4552777578695 -51 8059947;-380533\
    94583907 -51 8059945;13450622352849 -50 8059943;-8715366346059 -50 8059940;-379824714135 -\
    50 8059939;-25477727397929 -51 8059938;109140849281 -48 8059937;-14963117887913 -50 805991\
    6;650087350263 -48 8059915;14894464396959 -49 8059913;6628383307957 -51 8059911;3329190843\
    969 -51 8059908;-16828457961533 -49 8059907;15685023989633 -50 8059906;144105551731 -48 80\
    59905;4993738763167 -49 8059904;11156105270211 -51 8059276;-972348725441 -50 8059244;-1710\
    6975937749 -51 8059243;-15326814886591 -50 8059180;15431884939909 -51 8059179;-65027162750\
    7 -47 8059116;-10104807745561 -50 8059115;-786738220049 -49 8059020;19338382225197 -50 805\
    9019;-2787505253687 -48 8059018;19912962533071 -51 8059017;24188267517661 -51 8059015;-206\
    41377890929 -51 8059013;-2831278324831 -48 8059012;-10439727822907 -51 8058988;-7837572364\
    395 -50 8058987;67474950660055 -51 8058985;36108867396079 -50 8058983;-11955305562491 -49 \
    8058980;2228740434919 -49 8058979;-6743713496291 -49 8058956;-1691371186283 -49 8058955;-7\
    1904175707459 -51 8058953;-36476017916365 -50 8058951;4839952788025 -48 8058948;-215354527\
    16445 -49 8058947;14002670688047 -50 8058946;2519261058997 -49 8058924;-7875587928071 -51 \
    8058923;9285665003463 -51 8058921;1376134811167 -50 8058919;5390590999493 -50 8058916;-294\
    46457817659 -51 8058915;-2994531087839 -50 8058914;7025684877917 -51 8058913;-234437968187\
    17 -51 8058156;-2856730541699 -50 8058155;9699305361727 -51 8058154;-13899707510855 -51 80\
    58153;3978775930999 -50 8058092;17801279138837 -51 8058091;-2140023231609 -47 8058089;4072\
    487014899 -51 8058087;-18420924341109 -50 8057996;18010277731091 -51 8057995;5688016786694\
    9 -51 8057994;-85574266690279 -51 8057993;-18380224626843 -51 8057991;-11946389265469 -51 \
    8057989;38854841293879 -51 8057988;-43155937213553 -51 8057964;-29036230391051 -50 8057963\
    \x3b-1802903518229 -48 8057961;-46256289719449 -51 8057959;35981729854403 -51 8057956;2098\
    8024259145 -50 8057955;-54844577769691 -51 8057932;-1540553111747 -46 8057931;361364869011\
    1 -50 8057929;2029638203503 -47 8057927;-19342504645375 -51 8057924;-4197023868981 -49 805\
    7923;-4918855260099 -51 8057922;-11846066499833 -51 8057868;-659199243827 -48 8057867;1321\
    0513526169 -50 8057865;-4173875569349 -50 8057863;31193896579619 -51 8057860;-375344712101\
    1 -49 8057859;3094977971847 -51 8057858;-433126699527 -47 8057856;2251093515029 -51 805610\
    8;8041385698693 -51 8056107;-14498093389107 -50 8056106;-2074651073493 -49 8056105;-729970\
    8531913 -51 8056044;1073833205423 -47 8056043;-322230351973 -48 8056041;6846396792249 -51 \
    8056039;-434264046689 -49 8055948;41743864571525 -51 8055947;-14283353010639 -51 8055946;3\
    07438408233 -45 8055945;13495734415655 -49 8055943;-5445746268109 -51 8055941;126950677436\
    9 -47 8055940;-3128662293959 -49 8055916;6020872307537 -49 8055915;-7291120039431 -51 8055\
    913;-11366809945257 -51 8055911;5503731995001 -51 8055908;12974551147705 -51 8055907;14806\
    644255021 -51 8055849;-9063638312397 -51 8055847;190887489127 -50 8055844;-7378047237193 -\
    50 8055843;1930321888301 -49 8055820;-1668423985271 -49 8055819;-3582863340879 -50 8055817\
    \x3b7879550313593 -50 8055815;5532948186963 -51 8055812;-812832211377 -51 8055811;22388201\
    15833 -48 8055809;9020451854495 -51 8055808;-8020896107803 -50 8053900;4529248487483 -48 8\
    053899;-506701264499 -51 8053898;-11029224465685 -51 8053897;-52245042015653 -51 8053893;1\
    0418469554145 -49 8053892;5384325521673 -51 8053868;16177124113403 -51 8053867;54723999755\
    01 -50 8053865;-9488347234791 -51 8053863;11676313158585 -51 8053860;-187341656597 -45 805\
    3859;173709584881 -50 8053771;13126123847043 -51 8053764;1359953765131 -50 8053763;1999345\
    05879 -51 8053760;-8100722856085 -51 7994667;-154595261093 -50 7994666;-6234459596033 -50 \
    7994665;5488221186001 -51 7994569;4247624823211 -51 7994444;-2397078806553 -47 7994443;220\
    3071355673 -46 7994441;38744906354665 -51 7994438;-15486808626779 -51 7994436;273530996734\
    3 -49 7994435;-7975048307341 -49 7994434;22913380051107 -51 7994379;-361744654417 -51 7994\
    377;-1141617236749 -51 7994374;40745465003059 -51 7994372;5252365507667 -51 7994370;369338\
    3546479 -51 7994369;94568860123 -49 7994368;28820802068113 -51 7992619;17356602676165 -51 \
    7992618;-6407123062997 -49 7992617;-2921664361427 -51 7992521;-27533658284637 -51 7992459;\
    49891082324509 -51 7992458;-15126685538869 -51 7992457;4653120166889 -51 7992454;-22812271\
    74007 -51 7992453;12668420282219 -51 7992452;-165015461927 -48 7992396;-4176892007273 -50 \
    7992395;-9433513639355 -50 7992393;-15206140924269 -50 7992390;-1988044716885 -49 7992388;\
    -4246948716579 -49 7992387;-4781917581795 -51 7992386;7883089700047 -51 7992331;-362560510\
    8797 -50 7992329;-1092808391005 -49 7992326;-596984205047 -51 7992324;-3839484424951 -48 7\
    992322;1264769882327 -50 7992320;1369373231769 -48 7929131;5419385811527 -50 7929130;-2282\
    6517126185 -51 7929129;18427041510797 -50 7928908;47831783896347 -51 7928907;175598642530\
    5 -48 7928905;-11819982065053 -51 7928900;2210170646033 -49 7928899;-10839599642731 -51 79\
    28898;-4959398622285 -50 7928843;-6041031147149 -51 7928841;50039086102061 -51 7928836;135\
    19692757199 -50 7928834;3341214454895 -51 7928833;-4015993039335 -51 7928832;1946842270919\
    9 -51 7927083;-5389385614251 -50 7927082;2504895861447 -51 7927081;-931335887505 -51 79269\
    23;11591060900597 -51 7926922;1550546650657 -49 7926921;-99208970043613 -51 7926917;188658\
    8573087 -45 7926916;-13876106957079 -50 7926860;-4277293877501 -49 7926859;27648427656797 \
    -51 7926857;-27701474308921 -50 7926852;-1883188550467 -47 7926851;-9848277568785 -51 7926\
    850;324176119273 -48 7926795;-14610545490219 -51 7926793;6807333400537 -49 7926788;2335363\
    672779 -49 7926786"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 4387).take 168) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice008.rows.drop
        291).take 168 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.one 291 168 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice008.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice012.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 585
    (certificateNumeral% "529926175505308649864072782495967840226196071450989717740232260974794\
    4178601329681834716406923166364778509504956274630781142315968666491683699145950463727338\
    38940283532571621844204787387838940226791634781435617488673972371198696226816")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.rows.drop 278).take 417)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 4387).take 168)
      = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice010



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1411309618931 -50 7926784;-844296132\
    421 -46 7339372;13046179449539 -50 7339371;-11810961221193 -50 7339307;9980571030755 -51 7\
    339305;41008749670793 -51 7339244;-33836345926189 -51 7339243;-4240512369045 -49 7339241;-\
    12966831021731 -50 7339240;-29215532370349 -51 7339239;-3253369423743 -51 7339211;76462954\
    84351 -51 7339209;-11269750259333 -51 7339207;77529343469625 -51 7339179;45436962877379 -5\
    1 7339177;-1195548657199 -46 7339175;12777636007477 -51 7339174;-643616626895 -46 7339173;\
    42060722008267 -51 7339147;38874617055213 -51 7339145;3406687019343 -51 7339143;2201545800\
    301 -50 7339142;-73912372487753 -51 7339141;-36626462292907 -51 7339140;1413823274305 -50 \
    7339084;21313269293411 -51 7339083;4964635537491 -49 7339081;37035992279767 -50 7339080;-5\
    912253542911 -49 7339079;2415848661483 -51 7339078;-5107592991919 -51 7339077;-26566543516\
    823 -50 7339076;3076231482331 -49 7339075;22687176227863 -51 7339074;-12089721023997 -51 7\
    339051;-8332914755047 -51 7339049;16138698671389 -51 7339047;2120965380417 -50 7339046;773\
    0057477649 -51 7339045;518593582595 -49 7339044;12340950461 -42 7339042;-2789085646463 -4\
    9 7339041;2765368059827 -48 7339019;-3084445061819 -50 7339017;-6112989186897 -50 7339015;\
    6197135660067 -51 7339014;5578817887617 -50 7339013;-31488377525323 -51 7339012;4719160266\
    5271 -51 7339010;13550404449623 -51 7339009;1290160024093 -49 7339008;2592699848145 -49 73\
    38348;-521449035061 -47 7338347;-5882001280717 -50 7338283;-10057445338575 -50 7338220;-30\
    64275221907 -51 7338219;-9807797182289 -51 7338187;38187502582719 -51 7338155;356242563663\
    5 -51 7338153;-1514954246731 -48 7338151;-786488469319 -48 7338150;6983141886179 -51 73381\
    49;15287889293175 -50 7338123;-5116922918825 -50 7338121;6201594682457 -51 7338119;6049720\
    639111 -50 7338118;2438504672965 -51 7338117;10943007223155 -50 7338116;-2437928812823 -4\
    7 7338060;13141252569293 -50 7338059;30535370438623 -51 7338057;-24198277859683 -50 733805\
    6;14795655915281 -49 7338055;-1347233427875 -51 7338054;-8641051491581 -51 7338053;2423962\
    1364331 -50 7338052;-20090917774245 -49 7338051;5060576413375 -48 7338050;3288664983905 -4\
    9 7338027;-1625681612737 -51 7338025;-12261616662379 -51 7338023;3839672708997 -51 7338022\
    \x3b-16077648051443 -51 7338021;-16066438671903 -51 7338020;24277386427769 -51 7338018;-39\
    92767198875 -49 7338017;-7555810737479 -51 7337259;-484020174879 -50 7337257;1501395053727\
    5 -51 7337196;8038000855253 -50 7337195;-885210483 -44 7337193;-591566760415 -49 7337192;-\
    26521367091813 -51 7337191;1041516517959 -49 7337161;96657093641 -45 7337159;-64725531271 \
    -44 7337131;-11110125502553 -50 7337129;-1667136288855 -50 7337127;-25319662834683 -51 733\
    7126;-10837829644161 -50 7337125;24264564653263 -51 7337099;-25539075191773 -51 7337097;14\
    419153783333 -49 7337095;12196397608547 -51 7337094;-10299770745229 -51 7337093;2027757107\
    7833 -51 7337092;-6748156608777 -51 7337036;-7759555856367 -51 7337035;-38462731738007 -5\
    1 7337033;15965772525271 -50 7337032;-9270533941097 -51 7337031;-1046690787945 -50 7337030\
    \x3b-1413625124631 -47 7337029;-29383705291029 -51 7337028;-39721010028677 -51 7337027;274\
    4555436103 -48 7337026;13135606583627 -51 7336971;3346881244647 -49 7336969;-265476832288\
    7 -49 7336967;-16737367687105 -51 7336966;-3280594425903 -51 7336965;-4085052549287 -49 73\
    36964;12853461409893 -51 7336962;8967569766167 -51 7336960;-5565606544857 -51 7331116;-594\
    971187751 -46 7331115;-15611811303573 -51 7331113;-11774512445303 -50 7331084;297439352013\
    57 -51 7331083;-1911477407697 -50 7331081;17232494401725 -51 7331080;-757508485089 -47 733\
    1052;20105066176413 -51 7331051;-31413657873225 -51 7331049;-13122580940001 -51 7331048;-4\
    718664690021 -51 7331047;13982153606939 -51 7331017;3462528014877 -50 7331016;675067203276\
    7 -51 7331015;-759337843843 -51 7330988;15572420866385 -51 7330987;-2778294621183 -51 7330\
    985;-35989542162539 -51 7330984;-680135911685 -46 7330983;-44747548196865 -51 7330982;1303\
    869859313 -47 7330981;487213300003 -49 7330956;-8659464028973 -51 7330955;372808882387 -4\
    6 7330953;-2831561835287 -51 7330952;-4700908816019 -48 7330951;-10009844365817 -51 733095\
    0;8003309753143 -51 7330949;-1064179481815 -48 7330948;193136476379 -51 7330892;-638224041\
    3935 -51 7330891;-3304585936363 -47 7330889;-23724210006345 -51 7330888;-13592277098025 -5\
    0 7330887;23744872194947 -51 7330886;8887531473355 -50 7330885;-2778066684093 -50 7330884;\
    1976159051763 -48 7330882;99420271303 -51 7330859;9448629051501 -51 7330857;-2715280080674\
    3 -51 7330856;-9373566404037 -51 7330855;-11882509322105 -51 7330854;3427834221189 -50 733\
    0853;166070777959 -49 7330852;-12503716707637 -51 7330850;-10719912079907 -51 7330849;-430\
    433004025 -49 7330828;-2995061557575 -51 7330827;26285873958625 -51 7330825;1634171096665 \
    -46 7330824;-1084135464807 -51 7330823;8505787729 -47 7330822;-3159492731845 -50 7330821;2\
    575521114655 -48 7330820;-8621321035343 -51 7330818;-1452294567525 -50 7330817;-1467571784\
    381 -50 7330816;-1645498633499 -48 7329068;2979139709557 -48 7329067;1092865333011 -48 732\
    9065;-14870572205379 -50 7329036;-10833241032219 -51 7329035;2764350810145 -51 7329033;-60\
    27514604153 -50 7329032;8843672975439 -51 7329004;5528174441675 -51 7329003;3837778793681 \
    -51 7329001;-425986096233 -50 7329000;-3654061411743 -49 7328999;-12358823091915 -50 73289\
    69;-1245195941649 -50 7328968;14007289368759 -50 7328967;-25123181328423 -51 7328940;70645\
    58777511 -50 7328939;-9668255246777 -50 7328937;-4541939407603 -51 7328936;1810269600481 -\
    48 7328935;12340324868171 -50 7328934;25590303148943 -51 7328933;-656817575325 -48 7328908\
    \x3b26936607235525 -51 7328907;-848365655981 -48 7328905;217258493943 -50 7328904;-7254809\
    905747 -50 7328903;19152937168147 -51 7328902;34533124195011 -51 7328901;12245867205459 -5\
    1 7328900;3079947397889 -51 7328844;-12115118994795 -51 7328843;4385197409795 -49 7328841;\
    -607013956897 -47 7328840;-6080054022983 -51 7328839;-6072747715131 -50 7328838;-759656360\
    7343 -50 7328837;-1575929440895 -48 7328836;20223334903765 -51 7328834;7469758937113 -51 7\
    328780;1438487438151 -51 7328779;40232416007047 -51 7328777;2465993639159 -48 7328776;-133\
    74962557073 -51 7328775;7264085326573 -50 7328774;2051546091783 -48 7328773;5041875867061 \
    -51 7328772;4795487360171 -50 7328770;-7824976643133 -50 7328768;11375332117289 -51 732685\
    9;1412551059705 -50 7326857;11162853954277 -51 7326855;99018494403 -50 7326854;12726611808\
    91 -48 7326853;1419209528493 -48 7326852;-11339720765861 -51 7326763;-2807331082189 -51 73\
    26761;-15338669085699 -51 7326759;-27102627683667 -51 7326758;-6512239469763 -51 7326757;-\
    2227361106483 -49 7326756;47093768617913 -52 7326753;11144895022617 -51 7326731;5174792986\
    7 -51 7326729;2111382759161 -51 7326727;-5802760844049 -51 7326726;3471968676119 -51 73267\
    25;-1427503964639 -50 7326724;3214474869103 -51 7326721;30998648516139 -52 7326720;1449981\
    5677 -44 7322795;751441848313 -50 7322793;284256385837 -49 7322789;-12227181016721 -50 732\
    2700;20335753053679 -51 7322699;16623976566609 -50 7322697;-3559922123727 -51 7322696;-102\
    4512944901 -51 7322695;-3222377478077 -51 7322693;20822826549721 -51 7322691;-102621917555\
    53 -49 7322690;275129237129 -51 7322665;5446891864427 -49 7322663;-11123886381813 -51 7322\
    661;-7294468557601 -51 7322658;-2763137045271 -50 7322635;9420333471927 -50 7322629;154698\
    55372747 -50 7322626;16324306595 -51 7322625;1942199900763 -50 7322624;-487332121203 -48 7\
    273836;-5062053786631 -51 7273835;1096979315209 -50 7273771;908398064465 -46 7273769;21087\
    759344165 -50 7273708;-44316232131537 -51 7273707;1678037094011 -47 7273705;600276713559 -\
    47 7273704;18510152968425 -51 7273703;-79097648266601 -51 7273643;-19949411593747 -50 7273\
    641;4470746102589 -50 7273639;59383859651 -42 7273637;-59961161119 -43 7273611;-2080583039\
    6371 -51 7273609;39617903736549 -51 7273607;-4444646955727 -49 7273605;8365137457131 -51 7\
    273604;-23574233858485 -50 7273548;2929341655509 -47 7273547;-17659124113733 -50 7273545;-\
    2031205061243 -46 7273544;25815983032855 -50 7273543;62383647859475 -51 7273541;5434712625\
    5985 -51 7273540;-1966639589977 -51 7273539;-47753700129503 -51 7273538;-13301737865839 -5\
    1 7273515;-15600644632439 -51 7273513;-5401599210025 -50 7273511;-55411886295401 -51 72735\
    09;-24833759083613 -50 7273508;-8025968751799 -50 7273506;5343261583349 -50 7273505;210578\
    62729283 -51 7273483;1592688346813 -50 7273481;14154913008649 -50 7273479;10164156284609 -\
    51 7273477;-34385022648779 -51 7273476;-39296210916891 -51 7273474;-5077511348033 -49 7273\
    473;26263689027967 -51 7273472;-27029908920097 -50 7272812;17921881151591 -51 7272811;-659\
    9737417475 -50 7272747;-52997047337623 -51 7272684;-12159198216221 -51 7272683;-1497043071\
    2501 -50 7272619;2684305577879 -51 7272617;24871215486643 -51 7272615;34727543301 -41 7272\
    613;3386574468441 -49 7272587;5461144720653 -51 7272585;-21951361138127 -51 7272583;206258\
    9773633 -51 7272581;-1866596264551 -51 7272580;-26956644967987 -51 7272524;-2720016483962\
    9 -50 7272523;-9980607325581 -51 7272521;-23526910986177 -49 7272520;111170085831029 -51 7\
    272519;48130444735 -50 7272517;9944048437027 -49 7272516;-84566862111455 -51 7272515;18855\
    3486742349 -51 7272514;9625746296183 -51 7272491;-1501420986127 -49 7272489;-1182718650233\
    7 -51 7272487;-3858759651777 -51 7272485;11499110946085 -51 7272484;-11613345520769 -51 72\
    72482;-2623149731 -46 7272481;-88590437688927 -51 7271723;20757786278375 -51 7271721;23938\
    041121447 -51 7271660;32541557008093 -51 7271659;2628449097707 -49 7271657;-266254714547 -\
    45 7271656;6441847174721 -50 7271655;-65909466281397 -51 7271595;-206812944136439 -51 7271\
    593;-13232370394525 -51 7271591;6180070339575 -51 7271589;33425409935887 -51 7271563;-1734\
    7064371091 -50 7271561;-8358868985717 -50 7271559;57429295125517 -51 7271557;2058423288269\
    3 -51 7271556;-6284518051275 -51 7271500;-2094417484523 -46 7271499;-4765578315655 -48 727\
    1497;15674819907169 -51 7271496;-67979327009089 -51 7271495;-23825636311507 -51 7271493;-1\
    4190654755683 -51 7271492;7532336643531 -49 7271491;33116789198525 -51 7271490;-2585828517\
    027 -51 7271435;41930169867163 -51 7271433;1562323260391 -50 7271431;-1572857791969 -46 72\
    71429;-502078073359 -45 7271428;23463502718689 -51 7271426;28843970076813 -51 7271424;6432\
    16256051 -50 7265644;-99259722509 -50 7265643;-26105366422095 -51 7265580;-37080280366017 \
    -51 7265579;3985992358827 -50 7265577;1708478797987 -49 7265548;-8979549692447 -51 7265547\
    \x3b-29297918464611 -50 7265545;1216399858167 -48 7265544;-4334525144593 -50 7265516;76759\
    30020015 -51 7265515;-11338277607763 -49 7265513;-64900704507965 -51 7265512;-219226681366\
    43 -50 7265511;-11418671684383 -50 7265452;64106277592171 -51 7265451;12026490402737 -49 7\
    265449;1963357424987 -51 7265448;28848325599305 -50 7265447;-15485641947761 -49 7265445;23\
    916258121995 -51 7265420;-64723628099 -47 7265419;-46457978081189 -51 7265417;-36913286305\
    561 -51 7265416;14094491452997 -51 7265415;-50081101563695 -51 7265413;-3308203124893 -50 \
    7265412;34336606105683 -51 7265356;51688455877605 -51 7265355;-7436860541059 -50 7265353;6\
    938373220339 -49 7265352;303893668815 -51 7265351;4890427274065 -50 7265349;-3235563780357\
    1 -51 7265348;-684470531381 -50 7265346;23160787542783 -51 7265324;1685002913947 -49 72653\
    23;-5912128593463 -50 7265321;2116591223691 -51 7265320;57441774472325 -51 7265319;-133695\
    801851 -45 7265317;7189127481213 -51 7265316;4860388376697 -51 7265314;7617095713327 -51 7\
    265313;-525495800259 -48 7265292;-4864961955551 -50 7265291;-7492781516017 -50 7265289;-48\
    051344965509 -51 7265288;8915828198591 -51 7265287;-3381165855381 -48 7265285;980595625810\
    3 -51 7265284;-14429372309441 -50 7265282;-3686376429539 -48 7265281;-7182292826231 -50 72\
    65280;23787579635871 -51 7263532;19376311997683 -50 7263531;2110209322773 -50 7263529;-536\
    337405561 -47 7263500;11947202937957 -49 7263499;-52509090094925 -51 7263497;595457115907\
    5 -50 7263496;-15431915028441 -51 7263468;-9592342460113 -51 7263467;9972958394199 -50 726\
    3465;9898415759961 -51 7263464;-28199068325625 -51 7263463;-19679888822033 -51 7263404;679\
    814816919 -48 7263403;25991628019031 -49 7263401;2207287908095 -51 7263400;6093079469585 -\
    48 7263399;-2383111436433 -50 7263397;-29908743205363 -51 7263372;24793083095845 -51 72633\
    71;6691347664471 -49 7263369;2897419320673 -50 7263368;6299557520609 -48 7263367;-15493933\
    095423 -51 7263365;1169141999989 -50 7263364;-2078900605765 -51 7263308;-24104398233249 -5\
    1 7263307;26280097060213 -50 7263305;35475875691711 -51 7263304;-46020673769919 -51 726330\
    3;-15215649314875 -50 7263301;-15626012267309 -51 7263300;-9257860220359 -51 7263298;99930\
    905681 -45 7263244;-5213582509949 -51 7263243;-8071675497565 -49 7263241;16409814643309 -5\
    1 7263240;39168795190841 -51 7263239;-17173323827733 -51 7263237;28118407579449 -51 726323\
    6;21175487638309 -51 7263234;-27395283156211 -51 7263232;-18169219667299 -51 7257452;69085\
    78095123 -51 7257451;-483232129195 -49 7257387;-7705081890125 -51 7257385;59165160527 -43 \
    7257324;7692023471323 -51 7257323;1891086803657 -51 7257321;-673104297245 -50 7257320;1195\
    9783769763 -51 7257319;18746005244129 -50 7257259;7711807590053 -50 7257257;2912408725415 \
    -50 7257255;-24323961388673 -51 7257253;3563670511343 -49 7257164;35528933039929 -51 72571\
    63;219094218557 -47 7257161;-14472536716581 -51 7257160;-3049523939991 -50 7257159;3714217\
    3978587 -51 7257157;-26965462929037 -51 7257155;-1856765351901 -47 7257154;2564182027327 -\
    51 7257131;-9205627122301 -51 7257129;7396801377193 -51 7257127;12184459583453 -50 7257125\
    \x3b-287590169063 -48 7257122;-210180308563 -51 7257121;9284850064257 -50 7257099;20683045\
    387441 -51 7257097;22910283712759 -50 7257095;2740701941909 -49 7257093;2593167123459 -48 \
    7257090;19406043916177 -51 7257089;-596637848785 -49 7257088;-72169272416325 -51 7255211;-\
    17543147469153 -49 7255209;24607354449565 -51 7255205;-62127992088899 -51 7255116;-5133548\
    3740631 -51 7255115"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.rows.drop 695).take 392) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice002.rows).drop
        183).take 392 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.two 183 392
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice002.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice007.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 4555).take 283) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice008.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice009.rows).drop
        459).take 283 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.two 459 283 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice008.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice009.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice012.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 675
    (certificateNumeral% "117034632080092915648303813388518170901145852524683272923793755980207\
    2104740078515988902625380606961950591145923873881038806029045191815296601905590832515562\
    0820324700198712137866109440548503573737403645922216903547660979226605772314187320011074\
    9853364511338603270022890008866418756347275452009137064733056")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.rows.drop 695).take 392)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 4555).take 283)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-123430546898871 -51 7255113;-1078748\
    7206349 -51 7255112;-30071400940905 -50 7255111;49748546632469 -51 7255109;5530219848675 -\
    50 7255107;24598618007771 -51 7255106;12739426735079 -51 7255051;-8313776160869 -51 725504\
    5;8082203458829 -50 7255042;-430625532031 -51 7255040;-29891738244151 -51 7077164;15345039\
    915917 -51 7077161;186819410709 -48 7077100;14676113588103 -51 7077099;-2922075249015 -50 \
    7077097;12058132968807 -51 7077095;-4459734668529 -50 7077065;-2772712141807 -51 7077063;-\
    4430644698415 -50 7077062;2855472375973 -48 7077033;26155423396349 -51 7077031;-1752794119\
    815 -51 7077030;-15347572048583 -51 7077029;1300729687695 -47 7076972;740704722659 -49 707\
    6971;-7636580154619 -51 7076969;-22614580698689 -51 7076967;22737326945441 -51 7076966;-16\
    10059453087 -51 7076965;-44227077832299 -51 7076964;51163895660311 -51 7076963;-9448555980\
    223 -51 7076937;69287038040111 -51 7076935;-3515817498143 -51 7076934;34589786778993 -51 7\
    076933;27372029434601 -50 7076931;-20016040400483 -50 7076930;-21620255984237 -51 7076876;\
    -513470269893 -46 7076875;2004282560603 -50 7076873;43869210431927 -51 7076871;48383151456\
    77 -49 7076870;-16475582293849 -51 7076869;38308567278451 -51 7076868;2795217566251 -50 70\
    76867;-42921510764295 -51 7076866;221811363185 -47 7076865;-14775598595101 -51 7076864;845\
    3805594279 -51 7075116;-85883631859 -46 7075115;3533017868919 -50 7075113;-15377877353009 \
    -51 7075052;-4587171555439 -50 7075051;-3605314530077 -50 7075049;30745858207957 -51 70750\
    47;6820747135805 -51 7075017;-13051785347673 -51 7075015;-7905627796199 -51 7074988;248777\
    58485789 -51 7074987;-27944734435295 -51 7074985;-15509988667129 -50 7074983;879584461158\
    5 -49 7074982;30176934824883 -51 7074981;-240749122167 -46 7074956;-19666659902841 -50 707\
    4955;-28179434114429 -50 7074953;13220394188279 -51 7074951;-3611672193385 -51 7074950;418\
    03932755293 -51 7074949;42673976424971 -50 7074948;-15757022009 -47 7074924;2590011079762\
    5 -51 7074923;18445200824699 -51 7074921;4388852980795 -49 7074919;5437455632883 -49 70749\
    18;35060351118891 -51 7074917;3891135136101 -51 7074916;-109657047777 -47 7074915;90874784\
    65725 -51 7074892;-14950880725305 -50 7074891;311736299419 -43 7074889;-3572694455871 -48 \
    7074887;-3484574712109 -51 7074886;-47495683947387 -51 7074885;-184179733059611 -51 707488\
    4;474182767591 -47 7074883;42709445467735 -51 7074882;5099900111585 -50 7074828;-204223428\
    3221 -50 7074827;599863227275 -49 7074825;33487426845003 -51 7074823;-3120517086271 -51 70\
    74822;-18030325685585 -51 7074821;-1848093051679 -51 7074820;10185800316137 -50 7074819;25\
    83621414687 -51 7074818;229881856987 -47 7074816;-355065844729 -49 7073068;432462794821 -5\
    0 7073065;-6522871628361 -51 7073004;8290623953139 -50 7073001;7099835483373 -51 7072969;-\
    189789171855 -45 7072967;-2564599009661 -51 7072966;-1189673552059 -50 7072937;12655917781\
    267 -51 7072935;130055601557 -46 7072934;-4577578450595 -50 7072933;-7710726537795 -51 707\
    2876;-161159824865 -48 7072875;134555111957 -51 7072873;-3038220675575 -51 7072871;4685660\
    312507 -49 7072870;3155852755175 -50 7072869;-232463331361 -47 7072868;3359901145295 -50 7\
    072867;6858581704725 -50 7072780;5356471691451 -49 7072779;-581065014715 -48 7072777;-2518\
    57648441 -49 7072775;-20120118351121 -51 7072774;5301861500451 -48 7072773;-1289613236780\
    9 -51 7072772;1099122045905 -50 7072771;-82255976289 -48 7072769;-3148910311155 -51 707276\
    8;-714360617487 -48 7060876;1408196318259 -50 7060844;-332751977145 -48 7060780;-127071365\
    6529 -51 7060779;2161388878525 -51 7060716;-78282671437 -48 7060713;7672816811769 -51 7060\
    684;-3331517098481 -50 7060683;625905096281 -50 7060681;-2801156709283 -50 7060679;-109317\
    97262585 -51 7060678;-3895959125979 -51 7060652;-7230593417221 -51 7060651;-848456372667 -\
    51 7060649;3851041054219 -51 7060647;563012224623 -48 7060646;-2580639527551 -50 7060645;4\
    822396379573 -50 7060588;-1069758192483 -51 7060587;-7294569347883 -51 7060585;20808638788\
    47 -49 7060583;-923992523139 -51 7060582;-314021162095 -51 7060581;4935297563203 -51 70605\
    79;7963417487659 -51 7060556;395848018965 -47 7060553;2981377573349 -49 7060550;-877500002\
    5191 -51 7060549;-5205893187263 -51 7060547;-13670368127883 -51 7060524;4047626788541 -51 \
    7060523;3188544529233 -50 7060521;-575987890451 -50 7060519;6415116628303 -50 7060518;9029\
    849872501 -51 7060517;2506269229217 -49 7060515;-3893504517471 -51 7060514;5800431047331 -\
    50 7060513;-4661892185025 -51 7060492;-697105889973 -48 7060491;-6791004402937 -51 7060489\
    \x3b-4403125533933 -51 7060487;-12770773995741 -51 7060486;577323820545 -51 7060485;243098\
    195125 -48 7060483;2967991169767 -49 7060482;1092710488511 -49 7060481;-8781408263291 -50 \
    7060480;167371223685 -46 7058796;-4805953157339 -51 7058795;-4008315967149 -49 7058732;149\
    10605783889 -51 7058731;-29419605940457 -51 7058729;-3980325336803 -51 7058668;58109080080\
    01 -50 7058667;-2646609506935 -51 7058665;-989063034947 -50 7058663;7076475411553 -51 7058\
    636;2769429689629 -51 7058635;-14666085278643 -51 7058633;25228975496909 -51 7058631;-8854\
    45295431 -49 7058630;-16984131266955 -51 7058604;3897316146935 -50 7058603;-8352595427435 \
    -51 7058601;8995633604705 -50 7058599;5963178153531 -51 7058598;22241112679911 -51 7058539\
    \x3b-43215964678839 -51 7058537;-5402308426171 -50 7058535;-5665765809957 -50 7058534;-924\
    9561086641 -51 7058533;2401733864519 -51 7058508;4024537336703 -51 7058507;2210194493233 -\
    48 7058505;-1249886443397 -48 7058503;-352725038969 -51 7058502;-3527286173049 -51 7058501\
    \x3b315701053997 -46 7058499;-8291288695193 -51 7058498;-18062888340775 -51 7058444;122951\
    95434385 -51 7058443;-38252725644301 -51 7058441;1468931668075 -50 7058439;-3298768198445\
    7 -51 7058438;-3639920723589 -50 7058437;-4896403146955 -50 7058435;15838308152629 -51 705\
    8434;-2689098311875 -51 7058432;10783547701377 -51 7056748;3349441863923 -50 7056747;54821\
    5910853 -50 7056556;-21221469272963 -51 7056555;-3635218693075 -50 7056553;127239195175 -5\
    0 7056549;3595383658791 -51 7056492;-609895380139 -49 7056491;7432193921837 -50 7056489;70\
    61314414307 -51 7056487;19344359700613 -51 7056485;-3430244880679 -51 7056483;290268876893\
    7 -49 7056428;-18155177102849 -51 7056427;12820507054675 -51 7056425;12064944063805 -51 70\
    56423;-522523229149 -49 7056422;24236540872573 -51 7056421;2566300391289 -48 7056419;47776\
    65332231 -51 7056417;-11908575895489 -50 7056395;-4100491807123 -49 7056389;-853058547543 \
    -46 7056387;-2814246429277 -48 7056385;26300870158357 -51 7056384;2139010599147 -51 701162\
    8;6303709361 -51 7011625;-30009804363963 -51 7011564;13592806419769 -50 7011563;2444810924\
    65 -48 7011561;4187458798023 -49 7011559;40108902713057 -51 7011497;-62043245569035 -51 70\
    11495;-1914336149669 -48 7011493;-36817136404641 -51 7011436;8241303187883 -50 7011435;-62\
    20094261371 -50 7011433;-8816193544701 -50 7011431;8574234808055 -50 7011429;-284604980458\
    71 -50 7011428;31748966461729 -51 7011427;-2695749162455 -50 7011401;15116154508099 -50 70\
    11399;-5451657977089 -50 7011397;11937601609769 -51 7011395;559987922453 -45 7011394;-3313\
    2850219385 -51 7011340;-15814990634197 -51 7011339;-41244627074483 -51 7011337;-1837813852\
    9513 -51 7011335;2312503244207 -48 7011333;9010746205877 -49 7011332;-19292587875587 -51 7\
    011331;5478180141325 -50 7011330;-40143928689461 -51 7011329;-4522513221747 -51 7011328;-1\
    5326814886591 -50 7009580;-2288644379989 -50 7009579;-10518687649205 -51 7009577;154318849\
    39909 -51 7009516;-12869056943307 -51 7009515;-11507557522475 -51 7009513;-29137447292965 \
    -51 7009511;-2787505253687 -48 7009452;5945084327053 -51 7009451;22350075223135 -50 700944\
    9;57903975642279 -51 7009447;12468650532159 -51 7009445;67474950660055 -51 7009420;6033732\
    8948259 -50 7009419;-27891495960023 -51 7009417;21379157707739 -51 7009415;2750069710595 -\
    48 7009413;16246894913761 -51 7009412;19912962533071 -51 7009388;7919474747649 -49 7009387\
    \x3b11736503166313 -50 7009385;20392320789913 -50 7009383;-10528151307487 -49 7009381;-188\
    66844961003 -50 7009380;-2831278324831 -48 7009379;-71904175707459 -51 7009356;-6398967841\
    6139 -50 7009355;-3616767689949 -51 7009353;6521629050547 -51 7009351;-55633681442603 -51 \
    7009349;-195007712568605 -51 7009348;1757231941501 -49 7009347;94485780252539 -51 7009346;\
    9285665003463 -51 7009292;-4438423369289 -51 7009291;-7011820591099 -50 7009289;-837512621\
    8597 -51 7009287;16097366662963 -51 7009285;-15481064022153 -50 7009284;-4782872462751 -5\
    1 7009283;8459557434853 -51 7009282;7042809463221 -51 7009280;12931963923963 -50 6995308;8\
    239966290883 -49 6995307;653539847093 -48 6995244;-20431750047025 -51 6995243;49849572261\
    1 -48 6995180;7890553132937 -50 6995179;-8048943066567 -50 6995177;15443517247417 -51 6995\
    175;-16800521318351 -50 6995116;-77591529211005 -51 6995115;-3515999344707 -51 6995113;-77\
    906936634379 -51 6995111;13826477495893 -51 6995109;-6238056313729 -51 6995051;-9869928567\
    93 -51 6995049;890147176527 -47 6995047;-11047130211699 -50 6995045;-17772241419045 -51 69\
    95020;-14851520941329 -51 6995019;-5305790812377 -49 6995017;-2891041300333 -48 6995015;-1\
    1151686880233 -50 6995013;-3992296215061 -51 6995011;8858649320597 -50 6995010;41132683482\
    03 -50 6994988;-5247834605111 -51 6994987;1231080176627 -48 6994985;-11773421042697 -51 69\
    94983;-856293595423 -49 6994981;239151037847 -50 6994979;-27383701708287 -50 6994978;-2206\
    16877661 -46 6994977;9770127260633 -51 6994956;-35640922792363 -51 6994955;-6834498784947 \
    -49 6994953;-65104201303295 -51 6994951;-6742214189519 -50 6994949;-25303330981827 -51 699\
    4947;245437481233 -48 6994946;12533137814917 -50 6994945;-1731630380783 -49 6994944;-19781\
    942952665 -51 6987052;1904864965213 -51 6986988;24690670753549 -51 6986987;6262357062951 -\
    51 6986985;2537640358503 -50 6986983;494186218229 -50 6986921;-46289846121591 -51 6986919;\
    6309861777153 -49 6986917;-5425067056009 -51 6986825;-26114996652117 -51 6986823;-36330308\
    468303 -51 6986821;2120988432633 -50 6986818;33677760398185 -51 6986764;-8326662035111 -5\
    1 6986763;8632295768163 -49 6986761;-2911222088355 -48 6986759;54891394081777 -50 6986757;\
    -20345544404223 -51 6986754;2154989760701 -51 6986753;4701144022111 -50 6986752;2082029403\
    8073 -51 6814956;-13085379727305 -51 6814955;-10114788175827 -50 6814952;1289297106811 -4\
    7 6814951;858344142187 -51 6814919;-18883271563145 -51 6814855;-26629564196615 -51 6814854\
    \x3b-4481447187969 -51 6814853;-234992741575 -50 6814852;1005926562395 -46 6814792;-327245\
    0212139 -51 6814791;-2512903147829 -49 6814790;-11540469732021 -51 6814788;-1552768450987 \
    -51 6814787;544148032277 -51 6814786;-200686136003 -48 6814731;-2224941798317 -51 6814727;\
    1103854522861 -49 6814726;-1567371319589 -51 6814724;-5142286728973 -50 6814722;-356526284\
    25 -51 6814721;-5380226073455 -50 6814720;-14163521526109 -51 6812908;6768041914527 -51 68\
    12907;1793158511265 -49 6812904;-9511326480157 -51 6812903;-3032925529381 -51 6812871;-941\
    3354765389 -49 6812811;24380262509543 -51 6812807;-606258045649 -51 6812806;-367667703609\
    9 -50 6812805;6983141886179 -51 6812804;-4850804137625 -51 6812748;-575006804277 -50 68127\
    47;-2941215899483 -49 6812744;1568693890793 -50 6812743;-936936737461 -47 6812742;-6850927\
    496867 -51 6812740;-8606400746603 -51 6812739;4963922640359 -50 6812738;-1708256165293 -5\
    0 6812683;1129435498253 -51 6812679;200881510609 -50 6812678;-4553508041565 -51 6812676;23\
    55563147661 -50 6812674;-410226347413 -47 6812672;72338150075 -49 6749420;2288204538353 -5\
    0 6749416;-21372698743667 -51 6749415;-13479944490261 -50 6749319;-7147057712125 -50 67493\
    17;-27559498732155 -51 6749316;-28561483382419 -51 6749195;1014712541717 -50 6749191;24026\
    561734047 -50 6749188;843705172753 -49 6749186;-16322091399631 -51 6749185;-8029813200587 \
    -51 6749184;-3017549178355 -49 6741228;-3991346787953 -50 6741227;-1702983864755 -50 67412\
    24;914191302503 -47 6741223;49404802702885 -51 6741128;-29277572017041 -50 6741127;4307550\
    073849 -50 6741125;34727543301 -41 6741124;-646796633799 -51 6741064;10083289200217 -51 67\
    41063;-25738997981705 -51 6741060;1526951088541 -51 6741058;-24630538304917 -50 6741004;-8\
    32225929993 -46 6741003;40797711349035 -51 6741000;-51902292487607 -51 6740999;34853710147\
    429 -51 6740996;-25537131110831 -51 6740994;-24797755016035 -51 6740993;76543787587865 -5\
    1 6740992;-7391939800171 -49 4062475;-27369391879543 -51 4062473;-9004203321161 -51 406247\
    2;2101164111075 -50 4062408;-3627658772835 -50 4062315;6015960907397 -49 4062313;594562518\
    4441 -51 4062312;24148495761025 -51 4062310;12199117919707 -50 4062308;-1533669576779 -50 \
    4062307;15650902624781 -51 4062283;2321375679635 -49 4062280;1998517944917 -50 4062278;439\
    5646614279 -51 4062275;1299020297417 -49 4062274;-973199122579 -51 4062248;-2505308095999\
    9 -51 4062243;1054039435125 -50 4062242;-1314117328579 -49 4062219;7818581874799 -50 40622\
    16;664503992663 -49 4062214;-24742647892663 -51 4062211;-16164197507215 -50 4062210;-18357\
    479515 -43 4062209;-1739576721819 -51 4062208;1150248479503 -47 4060267;28009575685877 -5\
    1 4060265;791489484737 -48 4060264;7129595092527 -51 4060260;10706359935741 -50 4060259;85\
    75230986945 -50 4060235;-5844961513487 -51 4060232;17214297098621 -51 4060230;-25135687874\
    311 -50 4060227;-8290451227567 -51 4060226;-3832509024785 -49 4060171;23417637828453 -51 4\
    060163;-734083366811 -49 4060162;-6187101578863 -51 4060160;-31746220680317 -51 3996939;-1\
    0006426247925 -51 3996937;6302654216689 -51 3996936;-8077431162187 -51 3996779;-1668461705\
    4833 -51 3996777;-10400293390103 -49 3996776;7360783010455 -49 3996772;1869375300221 -51 3\
    996771;1363254072241 -51 3996715;-6960938949285 -49 3996712;24047873553203 -51 3996707;-63\
    15847087319 -49 3996706;-11956294306747 -51 3996705;-6204246953949 -50 3996683;37022983229\
    025 -51 3996680;-6024204325749 -50 3996675;-37677913273133 -51 3996673;3814947536577 -51 3\
    996672;9935821594009 -51 3992843;-778458368279 -49 3992841;3779826890077 -50 3992840"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.rows.drop 1087).take 247) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice002.rows.drop 63).take
        247 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.one 63 247
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice002.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice007.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 4838).take 326) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice009.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice010.rows).drop
        230).take 326 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.two 230 326
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice009.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice010.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice012.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 573
    (certificateNumeral% "493532210127737978346818125553926644314095121252974229541148212894735\
    8720689563712432578474882592688983950469565909778429828371338332534307289050302036273371\
    79664065468057661935343825759781057575976400170429650623863759831040")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.rows.drop 1087).take 247)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 4838).take 326)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-40822185921415 -51 3992683;208231549\
    5503 -47 3992681;-68673319932989 -51 3992680;-7067284859799 -49 3992676;6168643744377 -49 \
    3992675;-14452371645555 -51 3992619;-35133785801089 -51 3992616;9976912303771 -50 3992611;\
    5418331567521 -49 3992609;-3093005735779 -50 3992587;14745850968099 -51 3992584;2086701880\
    467 -49 3992579;-17707786698697 -51 3992577;1978594533807 -50 3992576;3648885734557 -51 31\
    44971;-5865269330049 -51 3144969;148260932943399 -52 3144968;11040224631651 -51 3144907;-2\
    9678857605673 -51 3144904;10243632602707 -51 3144903;-634300283603 -48 3144902;-4723578684\
    399 -49 3144875;-11741857318149 -49 3144872;-5502829231441 -51 3144870;118251709737431 -5\
    2 3144869;-7609136659675 -50 3144811;-1848089346983 -51 3144809;14683579018351 -51 3144808\
    \x3b4585739841335 -48 3144806;17229267053009 -51 3144805;-5235257894437 -51 3144804;749004\
    41746763 -52 3144803;3202379624451 -49 3144747;31402202881807 -51 3144744;-9195472019767 -\
    51 3144743;374758961839 -49 3144742;-27093390957361 -51 3144741;-12103970307063 -49 314473\
    9;4517877709907 -48 3144738;791432727759 -49 3144737;1183483228309 -49 3144715;19243748750\
    535 -51 3144712;73762500877 -47 3144710;11749758561563 -51 3144709;-19440017282613 -51 314\
    4707;9253566518451 -49 3144705;25783963174353 -52 3144704;-279476397731 -45 3140875;536321\
    5085713 -51 3140873;-8732109064013 -51 3140872;-25356833511979 -51 3140843;41743536317709 \
    -51 3140840;45544184365 -45 3140839;7450328167465 -50 3140811;31477141190809 -50 3140808;9\
    669570454813 -50 3140807;-9647814019893 -51 3140806;-55505058065879 -51 3140779;-120865928\
    8591 -51 3140776;-7675711220619 -51 3140775;7803658001673 -48 3140774;-61755829650347 -51 \
    3140773;-39981120949647 -51 3140715;35197266760219 -51 3140713;-26003963978111 -50 3140712\
    \x3b-9718154002841 -51 3140711;66681518699763 -51 3140710;-18257581777807 -50 3140709;-617\
    0974957369 -51 3140708;205155115513 -48 3140707;-8782169991059 -51 3140651;-3962877090921\
    3 -51 3140648;-7660523854691 -50 3140647;-1192933314475 -47 3140646;17426241222309 -51 314\
    0645;-22738839756983 -49 3140643;19086283309129 -50 3140641;7709305776757 -50 3140619;2666\
    18518287 -50 3140616;7902424081043 -51 3140615;-6973340961765 -51 3140614;-11968332514859 \
    -50 3140613;14297377816923 -51 3140611;-13111403153405 -51 3140609;-311206444711 -51 31406\
    08;-434264046689 -49 3138827;-3773087685257 -51 3138825;124520659797833 -52 3138824;-31286\
    62293959 -49 3138763;3294356681525 -47 3138760;52169564051081 -51 3138759;12974551147705 -\
    51 3138758;-7299708531913 -51 3138731;1491388169779 -48 3138728;-1427933724533 -46 3138726\
    \x3b15413310418385 -50 3138725;2251093515029 -51 3138667;-6791455513733 -49 3138665;462404\
    0773947 -49 3138664;-19235520614899 -51 3138662;-71754617039 -47 3138661;-29586038586387 -\
    51 3138660;57746125102899 -52 3138659;1930321888301 -49 3138571;-8270118866593 -51 3138568\
    \x3b-1835007413637 -51 3138566;492630286039 -47 3138565;-1319688799089 -48 3138563;2265573\
    9424151 -52 3138560;5712293055729 -49 3128491;10231473454697 -51 3128489;1303869859313 -4\
    7 3128485;-6940591953517 -50 3128427;-2936870996193 -50 3128425;-667332802773 -51 3128424;\
    -3676701018589 -50 3128421;-11635699748597 -50 3128419;-78127145341 -50 3128363;-458235473\
    38441 -51 3128361;-78539208335325 -51 3128360;5988027778289 -51 3128359;6222750436447 -51 \
    3128358;-15025945413021 -50 3128357;-732665115117 -46 3128355;4652441662841 -50 3128354;78\
    1723228565 -51 3128353;82711303035 -50 3128331;9604828090433 -50 3128325;37368831959311 -5\
    1 3128323;-6849708360239 -51 3128321;-4132974892247 -51 3128320;254638375251 -45 3013995;4\
    373769450507 -49 3013899;42777010941563 -52 3013897;-22967699023091 -51 3013896;-260783976\
    30353 -51 3013835;33822421547629 -51 3013832;4742415458665 -48 3013830;-11112595598011 -4\
    9 3013803;-6774050414925 -51 3013800;-79277933353535 -51 3013798;4291462872173 -50 3013797\
    \x3b20140702354601 -50 3013739;110091682379305 -51 3013737;-42934159796689 -50 3013736;256\
    31857677505 -51 3013734;-18993473698897 -51 3013733;-14327566047087 -51 3013732;3541233670\
    4839 -51 3013731;-6130632639343 -51 3013707;2045498408417 -46 3013704;2911046128329 -48 30\
    13702;-1760571101701 -47 3013701;-58017751762355 -51 3013699;22022280748031 -51 3013698;-1\
    2880243024295 -51 3013675;-31462389735827 -51 3013672;-1146193814967 -47 3013670;436498069\
    05693 -51 3013669;426783911027 -48 3013667;101374232563547 -51 3013666;27656717682205 -51 \
    3013665;22712187527993 -51 3013643;11667978104635 -51 3013640;22453885247931 -51 3013638;-\
    13549210090009 -51 3013637;1784038979563 -47 3013635;14739092215247 -51 3013634;-268597335\
    96953 -51 3013633;40369294269875 -52 3013632;18431093883403 -50 3011851;-10695851298807 -5\
    1 3011849;14029894815559 -51 3011848;1073833205423 -47 3011787;17337917300129 -50 3011784;\
    6846396792249 -51 3011782;5690841383683 -49 3011755;-16680858496447 -49 3011752;-132877916\
    08889 -50 3011750;1795000697471 -50 3011749;1776275785861 -48 3011691;16351900894765 -49 3\
    011689;-19124753045597 -50 3011688;4807869275335 -47 3011686;7328470143839 -50 3011685;-33\
    053556103099 -51 3011684;14057287386549 -49 3011683;-4176892007273 -50 3011659;46303716584\
    49 -51 3011656;16998781983307 -51 3011654;-20670610383713 -51 3011653;-2963819727627 -49 3\
    011651;-4781917581795 -51 3011650;1209393758963 -51 3011595;-20561728348441 -51 3011592;-9\
    915203545487 -51 3011590;-13522653318605 -51 3011589;-11730508149015 -51 3011587;-90889867\
    01789 -51 3011586;6738737907273 -51 3011584;-3162003645925 -48 3009803;-1997405234995 -51 \
    3009801;20757786278375 -51 3009800;13177063435785 -50 3009739;-5944801342485 -50 3009736;8\
    920259041027 -50 3009734;-3148539977421 -49 3009707;-40020618981815 -49 3009704;-150239641\
    30985 -49 3009702;2202757389429 -46 3009701;5281155083649 -50 3009643;32068031026675 -51 3\
    009641;-17347064371091 -50 3009640;-36724587560421 -50 3009638;1747849165817 -48 3009637;-\
    10662114197671 -49 3009636;20584232882693 -51 3009635;-26180488432205 -51 3009579;-1221205\
    6452095 -51 3009576;-66804934533353 -51 3009574;35217713671809 -50 3009573;17274421191559 \
    -50 3009571;16575120184811 -50 3009569;-1497092903675 -50 3009547;7197554752091 -49 300954\
    4;15304395014423 -51 3009542;-22311062238087 -50 3009541;-3979576398427 -50 3009539;-50169\
    61502997 -50 3009537;20652190780653 -51 3009536;-8020896107803 -50 3007755;-4411774736357\
    5 -51 3007753;30015784836595 -51 3007752;5384325521673 -51 3007691;324570511981 -49 300768\
    8;-187341656597 -45 3007686;16177124113403 -51 3007659;4492833859491 -51 3007656;-94883472\
    34791 -51 3007654;4529248487483 -48 3007595;-506701264499 -51 3007593;-11029224465685 -51 \
    3007592;6451966091511 -51 3007590;10378031110661 -51 3007589;-4063647326039 -50 3007588;11\
    658093379985 -51 3007587;173709584881 -50 3007499;5851412560079 -51 3007496;570190331165 -\
    48 3007494;-920807559529 -50 3007493;1818677821741 -49 3007491;199934505879 -51 3007488;12\
    637806477733 -51 2997611;-1011922876157 -51 2997547;25590303148943 -51 2997545;86455921327\
    37 -51 2997515;3047523145971 -50 2997513;12499263775761 -51 2997512;27428779829055 -51 299\
    7451;-61132190366567 -51 2997449;-25809291796251 -50 2997448;-7684100142669 -50 2997446;76\
    96647007917 -51 2997419;41052095471113 -51 2997417;3530631531927 -47 2997416;4760888709042\
    5 -51 2997414;-25203461862563 -51 2997413;1327337590817 -47 2997355;-1687270486479 -47 299\
    7353;-30560088253427 -51 2997352;17190908704039 -50 2997350;-54764437043009 -51 2997349;45\
    93500619969 -51 2997347;-17143485152625 -51 2997323;-14545834562559 -51 2997321;7066435657\
    469 -51 2997320;4315447565135 -48 2997318;6375436221611 -49 2997317;-375171309525 -47 2997\
    315;-13944502332077 -51 2997314;33325865139345 -51 2997291;1332011681683 -48 2997289;20792\
    600593093 -51 2997288;-5254379363011 -51 2997286;1471196627197 -48 2997285;-2414911906679 \
    -49 2997283;29848779457759 -51 2997282;14676614677325 -51 2997281;12183948789937 -50 29972\
    59;-17683182924247 -51 2997257;-100032181821 -49 2997256;-1404460868461 -47 2997254;489985\
    0971099 -50 2997253;46787884609993 -51 2997251;10477347650301 -51 2997250;1844977307171 -4\
    8 2997249;-8986855079497 -50 2997248;56989512975063 -51 2993323;7581383208997 -51 2993321;\
    -2383111436433 -50 2993317;42060607463909 -51 2993259;94398250135815 -51 2993257;-30648784\
    7467 -50 2993256;-16926777936465 -50 2993253;6333049801923 -51 2993251;9701732961977 -51 2\
    993195;69875604174491 -51 2993193;71586337780825 -51 2993192;217470156797 -47 2993190;-156\
    13147222433 -50 2993189;-16927447910451 -50 2993187;-5273169948381 -50 2993185;-9176280689\
    233 -51 2993163;3064612506719 -51 2993157;-2105807239557 -51 2993155;5549800398425 -50 299\
    3153;-5141317630557 -49 2993152;1369373231769 -48 2948363;-9710594096673 -51 2948361;44453\
    244417219 -52 2948360;12827967056513 -51 2948267;11856974354185 -51 2948264;1003069117568\
    9 -49 2948261;-2107692575797 -50 2948203;1708793856847 -48 2948201;10451699071325 -50 2948\
    200;-40137709997637 -51 2948197;-11330886903601 -49 2948196;130528333943661 -51 2948195;26\
    011256627993 -51 2948139;-3923414089969 -49 2948136;2679960667043 -48 2948133;-93212705860\
    9 -47 2948131;108504445237069 -52 2948130;-605528831891 -48 2948129;-3861650264371 -51 294\
    8107;-1287819522425 -51 2948104;11920187138201 -50 2948101;22683396461531 -51 2948099;1580\
    7787545149 -51 2948097;3158501356777 -52 2948096;19468422709199 -51 2944267;-538938561425\
    1 -50 2944265;2504895861447 -51 2944264;-13876106957079 -50 2944171;561566545807 -48 29441\
    68;-931335887505 -51 2944107;11591060900597 -51 2944105;1550546650657 -49 2944104;-3267382\
    560297 -48 2944101;-99208970043613 -51 2944100;1886588573087 -45 2944099;-4277293877501 -4\
    9 2944043;23155895290341 -51 2944040;-1883188550467 -47 2944037;-14631944067733 -50 294403\
    5;-9848277568785 -51 2944033;324176119273 -48 2944011;-14610545490219 -51 2944008;60037104\
    0265 -49 2944005;6807333400537 -49 2944003;867496316257 -48 2944001;-1411309618931 -50 294\
    4000;10093028813753 -51 2620683;878355165015 -50 2620680;2008056598935 -50 2620619;9949211\
    59477 -50 2620616;2189656168499 -51 2620615;5592257431941 -51 2620614;2160443147771 -50 26\
    20555;41627959426053 -51 2620552;-18683642533169 -51 2620550;8417703561035 -50 2620549;-16\
    042049707703 -51 2620548;-2767745204949 -50 2620523;-17187136338115 -51 2620520;-322153977\
    4797 -50 2620518;4054188922133 -51 2620516;11058423822119 -51 2620515;11025123679455 -50 2\
    620459;24266723248269 -51 2620456;-5166634481919 -51 2620455;185431070105 -50 2620454;7955\
    63527525 -51 2620452;-575772260059 -49 2620451;18819729955709 -51 2620450;288579579149 -4\
    7 2620449;-1656055895387 -51 2620427;37656870039 -50 2620424;11163684786449 -51 2620422;17\
    234496498923 -50 2620420;26231924980035 -51 2620419;-22899113694275 -51 2620417;-906918647\
    93 -45 2620416;752980221385 -51 2616587;-160987158199 -50 2616584;-2456415904631 -49 26165\
    52;-411657036131 -49 2616523;-921741504755 -46 2616520;86445499103 -49 2616519;34460980467\
    801 -51 2616518;50525898111661 -51 2616459;-6096924013271 -49 2616456;2083626471193 -46 26\
    16455;-8428648930503 -51 2616454;25093424828349 -51 2616453;30176934824883 -51 2616452;774\
    9930940881 -50 2616427;14495974305 -45 2616424;9873581838153 -51 2616423;13763231556845 -5\
    0 2616422;43855281715293 -51 2616420;29276280144203 -50 2616419;-52857444379635 -51 261636\
    3;15059220654625 -51 2616360;-8481177859341 -50 2616359;-45017808794565 -51 2616358;-57535\
    461322781 -51 2616356;-36826988897373 -49 2616355;22337342974817 -50 2616353;-971680997567\
    1 -51 2616331;-321420401691 -48 2616328;-9564209491251 -51 2616327;183481296547 -45 261632\
    6;-1981119960425 -50 2616324;-1351885164729 -51 2616323;-379755156475 -47 2616321;-4994108\
    788757 -51 2616320;52457512579511 -52 2608491;-3396105013679 -48 2608395;77614008133463 -5\
    2 2608392;-1965225040425 -49 2608363;16519560510361 -50 2608360;39172263513187 -52 2608359\
    \x3b94403404539 -47 2608331;119432085621 -48 2608328;-1364888281539 -49 2608327;3533390649\
    9577 -52 2608326;6218746363407 -51 2608267;6827804017973 -51 2608264;-2909771526831 -50 26\
    08263;236374517355 -46 2608262;32772386812683 -52 2608261;10579777165533 -51 2608171;-7140\
    088581691 -51 2608168;-7815183238645 -51 2608167;-3590774791137 -51 2608166;3644405438169 \
    -51 2608164;31277077571389 -52 2608161;-7340599803347 -50 2608139;14585469491835 -51 26081\
    36;-1932465691067 -50 2608135;-12701687654691 -51 2608134;5280221469 -48 2608132;159337048\
    5991 -51 2608129;33740114097601 -51 2608128;-5887968573755 -49 2489611;-2737135060357 -50 \
    2489608;-19001144427923 -51 2489544;-12090967394935 -51 2489542;6521188547569 -49 2489480;\
    12710774400507 -51 2489478;-9389363309147 -51 2489477;-6796726086239 -49 2489476;-23133726\
    819729 -51 2489419;-4324866717699 -51 2489416;1536971373597 -47 2489414;-2562845934563 -4\
    9 2489412;17264964215197 -51 2489411;2715243342601 -48 2489410;-2387104089983 -48 2489355;\
    -2490641677545 -50 2489352;-7319044056783 -51 2489350;105381686641 -49 2489348;48887546252\
    877 -51 2489347;-11979501116309 -50 2489346;-18705351736225 -50 2489345;12946204263349 -5\
    0 2489344;-2709349114927 -48 2481515;2913528640067 -50 2481419;-9562860071593 -51 2481355;\
    7340558547815 -51 2481352;-751904459701 -47 2481350;17830027414773 -49 2481291;33586789499\
    97 -49 2481288;60011852771711 -51 2481286;-21471227339019 -51 2481285;12468650532159 -51 2\
    481284;-4362942034279 -49 2481227;6057115388045 -48 2481224;37054302436529 -51 2481222;160\
    44045006359 -50 2481220;7331933174085 -51 2481218;-12050342709093 -50 2481195;-71906929916\
    23 -51 2481192;-249769145263 -50 2481190;266656100613 -50 2481188;-1515670226647 -51 24811\
    86;2140573163 -48 2481185;23358086295215 -51 2481163;-13756830249887 -49 2481160;132871137\
    95679 -51 2481158;-87324375980799 -51 2481156;-108865901702825 -51 2481154;14448619610531 \
    -51 2481153;66480438876445 -51 2481152;409831412535 -46 1047751;128299790881889 -52 104775\
    0;-31029008653239 -50 1047718;124857921804557 -52 1047717;12011846555315 -50 1047591;-2974\
    186759311 -49 1047590"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.rows.drop 1334).take 387) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice003.rows).drop
        310).take 387 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.two 310 387 (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice003.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice007.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 5164).take 227) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice010.rows.drop 44).take
        227 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.one 44 227
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice010.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice012.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 614
    (certificateNumeral% "115407701308356523681552877002626725355550286155036069834084730132012\
    9151019065312723566309140760060986421771355102575741274033255284952614332953666832781751\
    3445251999612099756326730915945404525123648098401014450351575513224150117703861894737233\
    128825057486045315928868345173")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.rows.drop 1334).take 387)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 5164).take 227)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice013



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "3132949679481 -47 1047589;-5119527174\
    373 -51 1047586;108859506118353 -52 1047585;33031218649325 -51 1047558;-4894672776145 -50 \
    1047557;2151016206149 -50 1047553;30009411662955 -52 1047552;16603420232597 -50 1031337;-4\
    2767517481625 -51 1031333;66664888924727 -51 1031209;33173671163687 -51 1031207;-835296610\
    7481 -51 1031206;10517130208449 -50 1031205;38487429605719 -50 1031202;-14729160884487 -5\
    1 1031201;613695593921 -47 1031173;-35239349845279 -51 1031169;-1295077111723 -48 1031168;\
    1529152075143 -48 523463;-39567517893905 -51 523462;37800261074389 -51 523398;-17966252951\
    907 -51 523397;-39201462986723 -51 523396;6801001542673 -48 523303;-21775888297917 -51 523\
    302;2722920409237 -51 523300;-17614268244247 -50 523298;7931947670953 -48 523297;-11473029\
    636377 -51 523270;-2729732255397 -51 523268;2795325131903 -48 523265;-2603920462173 -50 52\
    3264;15413310418385 -50 515336;39027267904845 -51 515272;-28642305783145 -51 515271;153660\
    107825937 -52 515270;-4427950313335 -51 515208;-34988539939559 -50 515206;31621421504035 -\
    50 515205;1795000697471 -50 515204;30220955934083 -51 515112;1317026105129 -50 515111;-243\
    02715583449 -51 515110;57578040175855 -51 515108;-56835293645 -42 515106;171017901545979 -\
    52 515105;-13420986032029 -51 515080;-16702301841801 -51 515078;-5414250374855 -50 515076;\
    -6234147749381 -49 515073;13033232000399 -52 515072;-20549365719727 -51 261319;90106278669\
    589 -52 261318;-8021405789763 -50 261222;139086581535753 -52 261220;10030691175689 -49 261\
    219;-10355765110305 -51 261159;-114641140713 -48 261158;-13104705938569 -50 261155;-172765\
    21475227 -49 261154;2133182858301 -45 261153;1188302906181 -49 261126;-1938696785233 -49 2\
    61123;-1566304187789 -49 261121;11190487435447 -52 261120;2883077842967 -50 27025994288205\
    824;22268127608961 -51 27025994288202240;-17310960204689 -51 27025994288201736;-8065809691\
    413 -50 27025994288201728;-381013670123 -46 27025994286108672;-8205350351199 -50 270259942\
    86105088;12646507701999 -51 27025994286104640;-1950305617331 -51 27025994286104584;-140695\
    43094843 -51 27025994286104576;-2975235335715 -48 27025993950593024;9527753954145 -51 2702\
    5993950564352;45600500408107 -51 27025993950560768;-14103693122949 -50 27025993950560320;-\
    1801667895915 -50 27025993950560264;-26996728925823 -51 27025993950560256;494635602099 -4\
    7 27025993948467200;4055694372239 -50 27025993948463616;-1261856227 -51 27025993948463112;\
    523717610121 -49 27025993948463104;653423189585 -51 27025993940107264;-1464812842807 -50 2\
    7025993940075008;6146870743383 -50 27025993940074504;-12117453868707 -51 27025993940074496\
    \x3b34377402088687 -51 27025993818472448;-6097512888207 -50 27025993818443776;190052431815\
    11 -51 27025993818440192;-308043207907 -50 27025993818439744;7491968407519 -50 27025993818\
    439688;-54879757441087 -51 27025993818439680;5335045027169 -51 27025993816375296;558058723\
    5577 -50 27025993816346624;-15437177513809 -51 27025993816343040;5855758414361 -49 2702599\
    3816342592;7076095630505 -50 27025993816342536;1973318032587 -49 27025993816342528;-353610\
    4399699 -51 27025993814278144;-411096587043 -51 27025993814249472;11554518221863 -51 27025\
    993814245888;36488373276151 -51 27025993814245440;-3675251961541 -50 27025993814245384;181\
    63874204071 -51 27025993814245376;-22891366046035 -51 27025993812152320;-643528535305 -51 \
    27025993812148736;-678467700325 -48 27025993812148232;-7707313144489 -51 27025993812148224\
    \x3b-6004444303739 -51 27025993810055168;-3953156903051 -51 27025993810051584;363987550294\
    1 -51 27025993810051136;1956046482225 -50 27025993810051080;27879300766515 -51 27025993810\
    051072;-4828944108655 -50 27025993805889536;867403859823 -47 27025993805857280;65770548131\
    9 -49 27025993805856832;2672081293019 -51 27025993805856776;5950533373153 -49 270259938058\
    56768;1994397722655 -51 27025993803792384;16601579276535 -51 27025993803760128;-7855643486\
    825 -51 27025993803759624;14833698198443 -51 27025993803759616;-6582620670423 -51 27025993\
    801695232;420829634121 -51 27025993801662976;677639836759 -50 27025993801662528;-462757167\
    3793 -50 27025993801662472;-5893177783803 -50 27025993801662464;-180370235707 -51 27025993\
    749266432;8638196730529 -50 27025993749237760;-719711502069 -46 27025993749234176;18221045\
    296833 -51 27025993749233728;4059604453731 -50 27025993749233672;31422931266885 -51 270259\
    93749233664;-7935187337963 -51 27025993747169280;-1092883585337 -49 27025993747140608;2869\
    730975131 -50 27025993747137024;-1567234134281 -48 27025993747136520;-66563594413 -50 2702\
    5993747136512;-5113803201145 -51 27025993742974976;16822274432025 -51 27025993742946304;57\
    59800145783 -49 27025993742942720;-846389494283 -50 27025993742942272;-5771329124561 -50 2\
    7025993742942216;-12515253807263 -50 27025993742942208;-89236230163 -45 27025993740849152;\
    -4168491725683 -51 27025993740845568;-9898935312611 -51 27025993740845064;-351314127337 -5\
    1 27025993740845056;660994194969 -49 27025993738780672;-6681402763749 -51 2702599373874841\
    6;4577665218811 -51 27025993738747912;7775338631371 -50 27025993738747904;944305474765 -4\
    7 27025993734586368;8472314960391 -51 27025993734554112;-5114281884779 -50 270259937345536\
    64;15803893347529 -51 27025993734553608;-45154909534757 -51 27025993734553600;-67098925531\
    97 -50 27025993732489216;-1076573889325 -48 27025993732456960;-1684707848429 -50 270259937\
    32456456;3785192818283 -51 27025993732456448;1438393059115 -51 27025993682128896;633653730\
    4949 -51 27025993682125312;14819897077 -48 27025993682124864;-31406155183 -47 270259936821\
    24808;-20394372400841 -51 27025993682124800;-3567429535113 -49 27025993671671808;159153283\
    7613 -51 27025993671639552;1584639940557 -51 27025993671639048;6751765416525 -49 270259936\
    71639040;-21310252868005 -51 27025993667477504;310506113173 -48 27025993667445248;-1120218\
    093267 -50 27025993667444800;-5583096906411 -51 27025993667444744;8103474804693 -51 270259\
    93667444736;-65308843887 -50 27025993665380352;9941192351689 -51 27025993665348096;3829156\
    03551 -51 27025993665347592;-4399481358267 -49 27025993665347584;2578856804263 -49 2702599\
    2140722176;-1119630490769 -49 27025992140718592;7538528782321 -51 27025992140718088;438619\
    1859325 -50 27025992140718080;-13536566281243 -51 27025992138625024;-4300326394341 -51 270\
    25992138621440;-2813153513137 -51 27025992138620992;-4687334673447 -50 27025992138620936;-\
    5803584191237 -49 27025992138620928;7505127841 -48 27025991803109376;633294341119 -48 2702\
    5991803080704;12631501099955 -51 27025991803077120;-7110185085421 -51 27025991803076672;83\
    44364168863 -51 27025991803076616;46494476286947 -51 27025991803076608;-1149404336747 -47 \
    27025991800983552;2912752272189 -51 27025991800979968;10157592821529 -51 27025991800979464\
    \x3b-35344305761923 -51 27025991800979456;1184815734671 -50 27025991792623616;-30132612431\
    57 -50 27025991792591360;-869255158681 -48 27025991792590856;26238498859523 -51 2702599179\
    2590848;3618544626971 -49 27025991670988800;6980280915841 -51 27025991670960128;-239612519\
    2969 -49 27025991670956544;1154659315541 -48 27025991670956096;138342457991 -44 2702599167\
    0956040;-27291687091665 -51 27025991670956032;-22363640843617 -51 27025991668891648;571741\
    5584205 -51 27025991668862976;4672330575275 -51 27025991668859392;13021926741509 -50 27025\
    991668858944;-8913629405999 -51 27025991668858888;1101799404599 -46 27025991668858880;2358\
    831489075 -49 27025991666794496;7156923740215 -51 27025991666765824;-1629592830467 -49 270\
    25991666762240;-18351850165229 -51 27025991666761792;4664396907703 -49 27025991666761736;8\
    021252734207 -50 27025991666761728;1924123239925 -51 27025991664668672;-5394167226723 -51 \
    27025991664665088;-14161155557033 -51 27025991664664584;-99259917712963 -51 27025991664664\
    576;9594435906017 -50 27025991662571520;305307358329 -48 27025991662567936;-5547696118335 \
    -51 27025991662567488;18263407545591 -51 27025991662567432;41539827532819 -51 270259916625\
    67424;-13812905825987 -51 27025991658405888;-5401107465495 -51 27025991658373632;-36746502\
    61583 -50 27025991658373184;3094366144895 -50 27025991658373128;-47189988990811 -51 270259\
    91658373120;5118498193759 -50 27025991656308736;1672368624449 -51 27025991656276480;207555\
    17777325 -51 27025991656275976;-73857195468461 -51 27025991656275968;2788870455115 -49 270\
    25991654211584;-13083888972133 -51 27025991654179328;-2296938471223 -49 27025991654178880;\
    68963239955 -51 27025991654178824;31888494865517 -50 27025991654178816;2099969419373 -48 2\
    7025991601782784;5887522328501 -49 27025991601754112;2304568470527 -49 27025991601750528;-\
    2685069178889 -51 27025991601750080;-8429632301585 -51 27025991601750024;-24590576191409 -\
    51 27025991601750016;-1291945097255 -48 27025991599685632;3248573506925 -51 27025991599656\
    960;621526458269 -50 27025991599653376;-15964913167657 -51 27025991599652872;3639316929253\
    1 -50 27025991599652864;-4996087577147 -50 27025991595491328;-16231646089803 -51 270259915\
    95462656;4039053641371 -51 27025991595459072;-1422372088985 -48 27025991595458624;-2563595\
    07035 -44 27025991595458568;-24528768605349 -50 27025991595458560;-4070143390055 -50 27025\
    991593365504;9475360725239 -50 27025991593361920;68369983205 -51 27025991593361416;-164827\
    41263449 -51 27025991593361408;521698564283 -51 27025991591297024;461583563051 -50 2702599\
    1591264768;444760608517 -48 27025991591264264;-102059743319 -45 27025991591264256;-6882010\
    26023 -51 27025991587102720;-7152109305479 -51 27025991587070464;-1867639902117 -50 270259\
    91587070016;691811839727 -49 27025991587069960;43055690463535 -51 27025991587069952;-97709\
    76391591 -51 27025991585005568;-5589133561551 -50 27025991584973312;-179944118147 -51 2702\
    5991584972808;-14740496608837 -51 27025991584972800;-4322096067251 -50 27025925568757760;8\
    28904381737 -49 27025925568725504;904442547489 -47 27025925568725000;5600298861711 -49 270\
    25925568724992;468846069051 -48 27025925566660608;-12392751305257 -51 27025925566628352;-3\
    345481025703 -49 27025925566627904;-637046994347 -51 27025925566627848;714604003635 -48 27\
    025925566627840;12766019726385 -51 27025925499551744;-546982707829 -48 27025925499519488;9\
    35562400251 -48 27025925499519040;20558226799351 -51 27025925499518984;2005919379359 -49 2\
    7025925499518976;4057033171079 -51 27025925367431168;2394405766741 -49 27025925367398912;-\
    12646376249151 -51 27025925367398464;12258682143199 -51 27025925367398408;4717638396123 -5\
    1 27025925367398400;-1017558638979 -48 27025925365334016;-3984773699415 -49 27025925365301\
    760;3026816664231 -49 27025925365301312;2661990410391 -51 27025925365301256;2093678678557\
    9 -51 27025925365301248;7133489430669 -51 27025925231116288;-31557926701899 -51 2702592523\
    1084032;-30831270399087 -51 27025925231083584;48407379335 -50 27025925231083528;3356841120\
    5911 -51 27025925231083520;2666152628945 -51 27025925229019136;13811579155667 -51 27025925\
    228986880;-11666041275863 -51 27025925228986376;1432995704549 -49 27025925228986368;109309\
    13000083 -51 27025925224824832;-111982966087 -51 27025925224792576;7667170682347 -51 27025\
    925224792128;-12553759669837 -51 27025925224792072;13351702181949 -51 27025925224792064;12\
    45779885995 -48 27025925220630528;-7274241493647 -50 27025925220598272;1633514766225 -50 2\
    7025925220597768;15495897629025 -51 27025925220597760;-221868936397 -48 27025925098995712;\
    5698385405683 -51 27025925098963456;-8940898978343 -51 27025925098963008;-1403522099163 -5\
    1 27025925098962952;-23950301032551 -51 27025925098962944;21032721051 -44 2702592509689856\
    0;13312529016911 -51 27025925096866304;2627743206083 -49 27025925096865856;13380935494259 \
    -51 27025925096865800;-24445346141251 -51 27025925096865792;-10130654445463 -51 2702592509\
    4801408;736692641079 -50 27025925094769152;-15373898442123 -51 27025925094768704;-48266787\
    44931 -50 27025925094768648;-20727931777249 -51 27025925094768640;6838587770017 -51 270259\
    25092704256;3704812529967 -51 27025925092672000;-152230404651 -50 27025925092671552;488034\
    31551 -47 27025925092671496;-45075959719499 -50 27025925092671488;226240241423 -45 2702592\
    5090607104;3133194425357 -51 27025925090574848;4715936351751 -50 27025925090574400;-210586\
    6539923 -51 27025925090574344;3194986929203 -48 27025925090574336;-1882220265317 -51 27025\
    925086412800;-3327663803475 -51 27025925086380544;-3754320104093 -50 27025925086380096;275\
    80737395137 -51 27025925086380040;22510661913821 -51 27025925086380032;-6744779414469 -51 \
    27025925084315648;-9999709162419 -51 27025925084283392;16440603073135 -51 2702592508428288\
    8;320828154855 -46 27025925084282880;1191209890907 -50 27025925082218496;22159703778017 -5\
    1 27025925082186240;-2019285993379 -51 27025925082185792;221630918815 -49 2702592508218573\
    6;-16158996546791 -51 27025925082185728;-21898743139 -46 27025925029789696;12877014917117 \
    -51 27025925029757440;1776150160675 -48 27025925029756992;-26803715940637 -51 270259250297\
    56936;-6705792796075 -48 27025925029756928;-154012204589 -50 27025925027692544;92551705332\
    83 -51 27025925027660288;3856931876633 -50 27025925027659784;13159310195607 -51 2702592502\
    7659776;-1860853800705 -51 27025925023498240;-594129048469 -47 27025925023465984;-79786639\
    97979 -51 27025925023465536;-13880680457331 -51 27025925023465480;-7335666667701 -50 27025\
    925023465472;848457526525 -47 27025925019303936;-11899415282843 -51 27025925019271680;1383\
    0815027085 -51 27025925019271176;-18940856422065 -51 27025925019271168;-2930654439651 -50 \
    27025925015109632;-9870456081237 -51 27025925015077376;18237953604837 -51 2702592501507692\
    8;45641300669 -47 27025925015076872;45059684690735 -51 27025925015076864;-2696953335541 -4\
    9 27025925013012480;-12430983195281 -51 27025925012980224;1529607085945 -49 27025925012979\
    720;4801090053039 -51 27025925012979712;22445643047107 -51 27025924962680832;561538772202\
    5 -50 27025924962648576;-2666625987043 -51 27025924962648128;-6034308536529 -51 2702592496\
    2648072;-9233048286829 -50 27025924962648064;-951066064661 -48 27025924952195072;-99444831\
    47569 -51 27025924952162816;-2053470894389 -49 27025924952162312;4548415171755 -49 2702592\
    4952162304;-15666744760655 -51 27025924948000768;8125368800065 -50 27025924947968512;83465\
    22195857 -50 27025924947968064;-305749250289 -45 27025924947968008;1009010956299 -50 27025\
    924947968000;5171195527925 -51 27025924945903616;7038610212415 -51 27025924945871360;71803\
    6341065 -48 27025924945870856;-148462625753 -49 27025924945870848;2394934499293 -51 270259\
    23421274112;-24635561657591 -51 27025923421241856;20134182249475 -51 27025923421241352;653\
    5177631625 -50 27025923421241344;5357610616579 -51 27025923419176960;1272374798701 -47 270\
    25923419144704;2624558672909 -49 27025923419144256;13481149078861 -51 27025923419144200;45\
    125538844391 -50 27025923419144192;-7934298951519 -51 27025923352068096;-3834394731221 -5\
    0 27025923352035840;6848593323151 -50 27025923352035392;98823881767 -43 27025923352035336;\
    26828667818597 -50 27025923352035328;13291993143349 -51 27025923219947520;562146374717 -4\
    9 27025923219915264;26378065900813 -51 27025923219914816;-7817915472279 -51 27025923219914\
    760;8344858761191 -51 27025923219914752;-1229793972043 -48 27025923217850368;-83347782027 \
    -47 27025923217818112;-10092234387409 -51 27025923217817664;-781218221681 -47 270259232178\
    17608;8321407015253 -51 27025923217817600;11535739709587 -51 27025923083632640;-1595429518\
    2761 -51 27025923083600384;-9663910675809 -50 27025923083599936;-12785554168969 -50 270259\
    23083599880;-152893346021201 -51 27025923083599872;14229826158331 -51 27025923081535488;-2\
    547713820627 -51 27025923081503232;-11370164248089 -51 27025923081502728;-31092001150923 -\
    51 27025923081502720;101670791499 -46 27025923077341184;16131981843007 -50 270259230773089\
    28;1704612648763 -49 27025923077308480;4298446540637 -49 27025923077308424;-3445616256304\
    9 -51 27025923077308416;-1619909907197 -50 27025923073146880;5534951946059 -51 27025923073\
    114624;3211841308853 -50 27025923073114120;35963020206045 -51 27025923073114112;3612949113\
    53 -45 27025922951512064;584694131305 -47 27025922951479808;10086643834125 -51 27025922951\
    479360;-28985971281599 -51 27025922951479304;10297892096135 -51 27025922951479296;-8820281\
    739523 -51 27025922949414912;-16417395781545 -50 27025922949382656;1078837005965 -50 27025\
    922949382208;-9733987258739 -50 27025922949382152;41245951401925 -51 27025922949382144;100\
    1521659869 -50 27025922947317760;-838921327991 -51 27025922947285504;-8352164096993 -51 27\
    025922947285056;-306877580123 -51 27025922947285000;-20566582851697 -51 27025922947284992;\
    -1740612066747 -51 27025922945220608;-5078752415445 -51 27025922945188352;2489117223391 -5\
    0 27025922945187904;-8307611245417 -50 27025922945187848;-27821112115537 -50 2702592294518\
    7840;-1149634857675 -50 27025922943123456;3482923064515 -51 27025922943091200;-11958191632\
    719 -51 27025922943090752;-342397853 -41 27025922943090696;3188508074625 -47 2702592294309\
    0688;5939030487827 -51 27025922938929152;8759598018769 -50 27025922938896896;-453520882287\
    3 -51 27025922938896448;-889398454527 -51 27025922938896392;-32117470749983 -51 2702592293\
    8896384;7829369398907 -50 27025922936832000;723154574339 -48 27025922936799744;59942700340\
    53 -51 27025922936799240;-135981494569771 -51 27025922936799232;688068870191 -51 270259229\
    34734848;-5088475659799 -50 27025922934702592;-2591482484121 -49 27025922934702144;-371381\
    4051045 -50 27025922934702088;88365014064915 -51 27025922934702080"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "22095253982387 -51 2702\
    5922882306048;-18489746213401 -51 27025922882273792;-10165779034173 -51 27025922882273344;\
    -1473855891783 -48 27025922882273288;4081539181601 -49 27025922882273280;268262173897 -50 \
    27025922880208896;-6456777073353 -51 27025922880176640;-11001208952651 -51 270259228801761\
    36;-3704933102977 -50 27025922880176128;-7499156046741 -51 27025922876014592;983999007175\
    5 -51 27025922875982336;1100374155895 -50 27025922875981888;-6142139888069 -51 27025922875\
    981832;551577709423 -51 27025922875981824;676775150197 -49 27025922871820288;-193874388701\
    1 -51 27025922871788032;-9975623945607 -51 27025922871787528;-13271814172545 -50 270259228\
    71787520;1477105338413 -50 27025922867625984;4144349959189 -51 27025922867593728;-13042791\
    26203 -49 27025922867593280;642640814603 -49 27025922867593224;-63387226896199 -51 2702592\
    2867593216;-1728077494661 -50 27025922865528832;-1886893009239 -50 27025922865496576;-1385\
    181811667 -50 27025922865496072"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.rows.drop 1721).take 353) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice004.rows).drop
        185).take 353 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.two 185 353 (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice003.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice004.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice007.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 5391).take 159) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice010.rows.drop
        271).take 159 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.one 271 159
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice010.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice012.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512
    (certificateNumeral% "219617241902190132445246143387871825309587869582809046784111497046357\
    1930044507080945456893096364912959732391875025552820760077269446154474119845488543301392\
    9927450127536386426972921515155538005414257908529014532710227463941022851316168162226885\
    1648395005984163636326972774909820307644378975627618350536021")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.rows.drop 1721).take 353)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 5391).take 159)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice014



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "4914186045033 -51 27025922865496064;8\
    53309933449 -48 27025719343218688;-2902792140319 -51 27025719343186432;4921997108393 -51 2\
    7025719343185984;1146698782535 -50 27025719343185921;-1841319109577 -51 27025719343185920;\
    -14195416747895 -51 27025719339024384;47917374409 -44 27025719338995712;-8956915321001 -5\
    1 27025719338991680;-4502427732033 -50 27025719338991617;708004928507 -51 2702571933899161\
    6;23125796154993 -51 27025719209000960;97527184165 -51 27025719208972288;6581726835311 -5\
    1 27025719208968704;4812328083 -47 27025719208968256;-119776574211 -51 27025719208968200;-\
    776926274293 -48 27025719208968193;47707967605239 -51 27025719208968192;-129189329101 -46 \
    27025719206903808;-731691938057 -49 27025719206871552;-822047798631 -49 27025719206871104;\
    -16431650417035 -51 27025719206871041;-9064633128883 -51 27025719206871040;13103670354011 \
    -51 27025719204806656;-876902277849 -46 27025719204777984;3822006532713 -50 27025719204773\
    952;28623704853567 -51 27025719204773889;14023412678761 -51 27025719204773888;-16877563346\
    35 -50 27025719200612352;852531557865 -48 27025719200583680;-890004597465 -49 270257192005\
    79648;-11985053973821 -51 27025719200579585;2401922790015 -51 27025719200579584;9554428451\
    05 -49 27025719137697792;-7356688592167 -51 27025719137669120;16212131717403 -51 270257191\
    37665088;-1464298690597 -50 27025719137665025;9737005205343 -51 27025719137665024;77182947\
    94275 -51 27025719133503488;1984739984133 -49 27025719133474816;-1007029312219 -49 2702571\
    9133470784;12601143120569 -51 27025719133470721;8632464652869 -49 27025719133470720;156844\
    42509525 -50 27025719007674368;-9851676397243 -50 27025719007645696;3703099114871 -51 2702\
    5719007642112;1614556430225 -51 27025719007641664;-2518171399137 -50 27025719007641608;-15\
    18760509 -47 27025719007641601;5978956093487 -48 27025719007641600;8232925615171 -49 27025\
    719005577216;-263057809367 -46 27025719005548544;-24163714954851 -51 27025719005544960;-41\
    01717823823 -50 27025719005544512;1579386755049 -49 27025719005544456;-2025156001041 -49 2\
    7025719005544449;-78699811135423 -51 27025719005544448;-12129481885771 -51 270257190034800\
    64;-5371676354115 -50 27025719003451392;-1640237231981 -49 27025719003447808;-330989782773\
    5 -51 27025719003447360;-152068640105 -51 27025719003447304;23744348424855 -51 27025719003\
    447297;-425994474035 -48 27025719003447296;10716713018093 -51 27025718999285760;-124233012\
    69707 -51 27025718999257088;-12961775729991 -51 27025718999253504;-1118937474821 -50 27025\
    718999253056;2090892174025 -49 27025718999253000;-8737415258689 -51 27025718999252993;-230\
    90148648701 -51 27025718999252992;174710990989 -45 27025718997188608;9907738394761 -51 270\
    25718997159936;-630842997759 -51 27025718997156352;-5185701666235 -49 27025718997155904;16\
    61962929063 -51 27025718997155848;-4544234217033 -51 27025718997155841;3025767308785 -51 2\
    7025718997155840;-16451227552585 -51 27025718995091456;-3804551186471 -51 2702571899505920\
    0;-10887958101551 -51 27025718995058752;6402574063067 -51 27025718995058689;-5465864700632\
    5 -51 27025718995058688;-3586971458855 -50 27025718992994304;2200641272621 -51 27025718992\
    965632;293116354227 -49 27025718992962048;5861145620671 -50 27025718992961600;-12102951456\
    1 -45 27025718992961544;-2495196331185 -51 27025718992961537;23822210265859 -50 2702571899\
    2961536;28465319441117 -51 27025718936371200;28182947954023 -51 27025718936342528;-3896915\
    918135 -50 27025718936338944;-5720827111069 -51 27025718936338496;2598012860781 -51 270257\
    18936338440;-1274203187215 -48 27025718936338433;-43438253168371 -51 27025718936338432;117\
    7579581049 -51 27025718932176896;79284002831 -47 27025718932148224;-4393373931101 -51 2702\
    5718932144640;-12304710940191 -51 27025718932144192;-10973101770827 -51 27025718932144136;\
    29748434380513 -51 27025718932144129;9540095719627 -51 27025718932144128;4935001958525 -5\
    0 27025718930079744;-755592717235 -51 27025718930047488;1335333770921 -51 2702571893004704\
    0;1271746762157 -51 27025718930046977;-18024965866605 -50 27025718930046976;-1658589739601\
    7 -51 27025718925885440;3504403520191 -49 27025718925856768;371936004071 -46 2702571892585\
    3184;-7603516292715 -51 27025718925852736;-14980247462931 -51 27025718925852680;9052767078\
    933 -51 27025718925852673;65154846748971 -51 27025718925852672;-20523067086909 -51 2702571\
    8923788288;-14430948233465 -51 27025718923756032;34889670539 -43 27025718923755584;-560597\
    3476689 -50 27025718923755521;-29392968015457 -51 27025718923755520;-1122052140533 -51 270\
    25718806347776;-7098975280141 -51 27025718806319104;827156015757 -49 27025718806315520;-10\
    359918160335 -51 27025718806315072;-1584699699009 -51 27025718806315016;-7177462317787 -5\
    1 27025718806315009;20455302117011 -51 27025718806315008;-18544657078689 -51 2702571880425\
    0624;-1537669154567 -51 27025718804221952;14353300261661 -51 27025718804218368;12946135679\
    705 -51 27025718804217920;-1637055414781 -50 27025718804217864;520363831319 -51 2702571880\
    4217857;4627980377915 -51 27025718804217856;-5478306331921 -50 27025718802153472;-20490073\
    75309 -48 27025718802124800;-11659649401733 -51 27025718802120768;-14077971688585 -51 2702\
    5718802120705;-31698407611825 -51 27025718802120704;3000426872539 -51 27025718797959168;15\
    637556235131 -51 27025718797930496;-10924814510037 -51 27025718797926464;11709781469245 -5\
    1 27025718797926401;-15976663561185 -51 27025718797926400;-1917074771625 -50 2702571879586\
    2016;2636945512195 -50 27025718795833344;-11536141972831 -51 27025718795829312;-6880878583\
    41 -51 27025718795829249;961086303201 -47 27025718795829248;-18261121040637 -50 2702571879\
    3764864;2801323429425 -49 27025718793736192;-11578991813437 -51 27025718793732608;18413624\
    12677 -51 27025718793732160;-321159495057 -51 27025718793732104;816445740997 -50 270257187\
    93732097;12888689604169 -51 27025718793732096;24159414291987 -51 27025718791667712;-109385\
    64825837 -51 27025718791639040;-9989544984011 -50 27025718791635456;153007709681 -48 27025\
    718791635008;-1481653191159 -49 27025718791634952;-18061550262383 -51 27025718791634945;75\
    0105841721 -51 27025718791634944;-22726655892429 -51 27025718789570560;8317013860225 -50 2\
    7025718789541888;-12914369326311 -51 27025718789538304;1584698766177 -50 27025718789537856\
    \x3b-3132951210557 -51 27025718789537800;-546116660377 -48 27025718789537793;165835787880\
    5 -49 27025718789537792;24937671014827 -51 27025718787473408;-4606690322503 -50 2702571878\
    7441152;2236540147559 -50 27025718787440704;-12686314105979 -51 27025718787440641;93531964\
    56367 -50 27025718787440640;1608684811891 -48 27025718785376256;-167718699303 -46 27025718\
    785347584;4255743039675 -50 27025718785343552;9460013611243 -51 27025718785343489;16507039\
    411295 -51 27025718785343488;-8496864873747 -50 27025715048251392;-2917591896771 -49 27025\
    715048222720;-6730506461897 -51 27025715048218688;-3977227460883 -51 27025715048218625;408\
    38373435599 -51 27025715048218624;-260651330447 -48 27025715046154240;1546020711903 -50 27\
    025715046125568;4785777577339 -50 27025715046121536;1276205475593 -50 27025715046121473;74\
    15494342777 -50 27025715046121472;-17097164007753 -51 27025715044057088;-5550346044787 -5\
    1 27025715044028416;4905254882915 -51 27025715044024384;-5472284995183 -51 270257150440243\
    21;-12660562788271 -50 27025715044024320;-18272478358413 -51 27025714914033664;56121090110\
    73 -51 27025714914004992;2172402929105 -51 27025714914000960;-2608269881043 -50 2702571491\
    4000897;2418421572589 -50 27025714914000896;-448750319085 -50 27025714911936512;-685619717\
    4685 -51 27025714911907840;-2274024276129 -51 27025714911903808;734533283651 -51 270257149\
    11903745;267083287885 -44 27025714911903744;-7439102124645 -50 27025714909839360;477451832\
    4647 -50 27025714909810688;26177044419195 -51 27025714909806656;-3409405956533 -51 2702571\
    4909806593;24393099446291 -51 27025714909806592;-6837393493733 -51 27025714905645056;-2379\
    912632977 -48 27025714905616384;9667916633211 -50 27025714905612352;14369467545569 -51 270\
    25714905612289;690223015273 -47 27025714905612288;-45033036781 -46 27025714842730496;17742\
    37531683 -49 27025714842701824;-8109513336891 -51 27025714842697792;4760752661899 -51 2702\
    5714842697729;183164617857 -46 27025714842697728;-1573748313477 -51 27025714838536192;-490\
    4916883729 -51 27025714838507520;367165770813 -49 27025714838503488;17369787812103 -50 270\
    25714838503425;4767955594971 -49 27025714838503424;1796609791353 -51 27025714779815936;-39\
    43338630177 -49 27025714779787264;4356568192925 -51 27025714779783232;9997837776415 -51 27\
    025714779783169;-20668647529937 -51 27025714779783168;32336695045203 -51 27025714777718784\
    \x3b10939064528621 -51 27025714777690112;-1159965218735 -51 27025714777686080;17243239119\
    1 -51 27025714777686017;-27675673675793 -50 27025714777686016;6412741404815 -50 2702571477\
    5621632;-18511124048091 -51 27025714775592960;-7373833493263 -50 27025714775588928;-204908\
    11967991 -51 27025714775588865;-95991497503857 -51 27025714775588864;-4317555339935 -50 27\
    025714771427328;22403816120711 -50 27025714771398656;-703614046249 -49 27025714771394624;-\
    14808186269295 -51 27025714771394561;-6890055656085 -48 27025714771394560;164884691067 -5\
    1 27025714769330176;2875582319541 -51 27025714769301504;-42949567089 -47 27025714769297472\
    \x3b-15746077008247 -51 27025714769297409;-13122284963537 -51 27025714769297408;1360906037\
    6349 -50 27025714767233024;-12316608750211 -50 27025714767204352;-12147231924151 -51 27025\
    714767200320;-7795868368161 -51 27025714767200257;27159766823807 -49 27025714767200256;876\
    7972360949 -50 27025714712707072;-224630525793 -51 27025714712678400;600049833499 -48 2702\
    5714712674368;-6493905085649 -50 27025714712674305;-50437632263493 -51 27025714712674304;2\
    577209364163 -50 27025714710609920;99582181993 -48 27025714710581248;-9183615047231 -51 27\
    025714710577216;-3939284804383 -51 27025714710577153;-6975029938119 -49 27025714710577152;\
    2488347784969 -47 27025714708512768;14537834816121 -51 27025714708484096;3857239878993 -4\
    9 27025714708480064;1400248522801 -51 27025714708480001;11904819164051 -50 270257147084800\
    00;-1036098342245 -48 27025714704318464;3945625972079 -50 27025714704289792;-180254857833\
    9 -50 27025714704285760;-2383573112551 -49 27025714704285697;-1567381409111 -51 2702571470\
    4285696;-2342988710535 -51 27025714702221312;1403642446989 -50 27025714702192640;445462808\
    4389 -51 27025714702188608;-16952636707885 -51 27025714702188545;-1691574902007 -48 270257\
    14702188544;-5555373366299 -50 27025714700124160;20034209167463 -51 27025714700095488;6512\
    097409495 -51 27025714700091456;5188319212643 -50 27025714700091393;-18304844742975 -50 27\
    025714700091392;-1938323438013 -48 27025714698027008;-2512199706237 -51 27025714697998336;\
    2674989469409 -50 27025714697994304;-18684848456339 -51 27025714697994241;3019471937681 -4\
    7 27025714697994240;7597638642705 -49 27025714645598208;-330469446013 -48 2702571464556953\
    6;-932924753789 -51 27025714645565504;-1166333651615 -49 27025714645565441;10554032115601 \
    -50 27025714645565440;-4319111612461 -50 27025714643501056;-238110472265 -46 2702571464347\
    2384;845419416437 -51 27025714643468352;2099499545327 -51 27025714643468289;4670642812383\
    1 -51 27025714643468288;5692733805921 -51 27025714641403904;12013672903695 -51 27025714641\
    375232;18978290076291 -51 27025714641371200;-3827982132015 -51 27025714641371137;776815664\
    47499 -51 27025714641371136;-1847804609351 -49 27025714637209600;-2838212645185 -49 270257\
    14637180928;-990144254391 -47 27025714637176896;-5264058991855 -51 27025714637176833;15492\
    027071145 -50 27025714637176832;-773527408629 -47 27025714635112448;-1036639256275 -48 270\
    25714635083776;429847998073 -48 27025714635079744;-5462842394711 -51 27025714635079681;109\
    93448529423 -50 27025714635079680;-30240950505651 -51 27025714633015296;2547176251601 -49 \
    27025714632986624;25504010310477 -51 27025714632982592;7712322780371 -50 27025714632982529\
    \x3b-35683150732545 -50 27025714632982528;-19227994701199 -50 27025714630918144;-269514086\
    99215 -51 27025714630889472;-20088269511543 -51 27025714630885440;-3487122176793 -49 27025\
    714630885377;22428301917745 -51 27025714630885376;5145199688479 -51 27025714628820992;-595\
    4857581445 -50 27025714628792320;-476454496135 -47 27025714628788288;-2556329100387 -51 27\
    025714628788225;37980946819737 -51 27025714628788224;2363769969369 -51 27025714511380480;-\
    4975776983903 -51 27025714511351808;-2187614457851 -50 27025714511347776;7955821896511 -5\
    1 27025714511347713;-5221257521337 -49 27025714511347712;3647695341655 -50 270257145092833\
    28;-10193416841305 -51 27025714509254656;4903231961457 -51 27025714509250624;-253069457802\
    1 -49 27025714509250561;1236532652439 -50 27025714509250560;-3189889687589 -49 27025714507\
    186176;5710223113533 -50 27025714507157504;-2590624477417 -51 27025714507153472;4808300790\
    17 -49 27025714507153409;-1295619336103 -50 27025714507153408;3588992160553 -51 2702571450\
    2991872;4461307425157 -51 27025714502963200;13657300559185 -51 27025714502959168;-20542084\
    96521 -51 27025714502959105;-16545419616623 -51 27025714502959104;3298215179583 -51 270257\
    14500894720;10435585477975 -51 27025714500866048;34806100793 -51 27025714500862016;-210661\
    7822353 -51 27025714500861953;-5675121409951 -51 27025714500861952;-7765673623617 -51 2702\
    5714498797568;-4603001257751 -49 27025714498768896;-6024096875751 -51 27025714498764864;97\
    9613755837 -49 27025714498764801;29088816616263 -51 27025714498764800;-14060857531563 -51 \
    27025714496700416;3194465401205 -50 27025714496671744;-1145818747643 -51 27025714496667712\
    \x3b3625438218763 -51 27025714496667649;-8266610533477 -49 27025714496667648;579465991515 \
    -49 27025714494603264;3536781776041 -49 27025714494574592;8122816592149 -51 27025714494570\
    560;-1518303946379 -50 27025714494570497;26221385937709 -51 27025714494570496;-11452479220\
    315 -51 27025714490408960;-4997787614899 -50 27025714490380288;6221779257273 -51 270257144\
    90376256;-8303488250277 -51 27025714490376193;5196485050193 -50 27025714490376192;-1339893\
    718099 -49 27025650623741952;-8326844108921 -51 27025650623709696;-1404721798235 -51 27025\
    650623709248;-1157504756491 -50 27025650623709185;-614728481751 -51 27025650623709184;1521\
    2245910649 -51 27025650619547648;3378439258739 -49 27025650619518976;1576477006519 -51 270\
    25650619514944;-1187168880011 -51 27025650619514881;6598258224429 -51 27025650619514880;12\
    62264226537 -51 27025650489524224;-8034513553853 -51 27025650489495552;504847480223 -49 27\
    025650489491968;-2922617791847 -51 27025650489491520;-144335732023 -51 27025650489491464;-\
    10935900175545 -51 27025650489491457;-5994308633381 -51 27025650489491456;-2926566485725 -\
    50 27025650487427072;951640638171 -49 27025650487394816;-2032922179537 -50 270256504873943\
    68;463559624881 -49 27025650487394305;-5115039776803 -50 27025650487394304;1792342472941 -\
    50 27025650485329920;-1562201809529 -50 27025650485301248;-1091301294343 -47 2702565048529\
    7216;5767243220983 -49 27025650485297153;969280287333 -49 27025650485297152;-521128171418\
    1 -49 27025650481135616;-3475293026005 -49 27025650481106944;-3470105557825 -51 2702565048\
    1102912;-2909219314117 -50 27025650481102849;-14699311388949 -51 27025650481102848;-287871\
    4190259 -48 27025650288197632;-3879792829487 -51 27025650288168960;1979288159283 -49 27025\
    650288165376;3486391014919 -49 27025650288164928;221646961075 -51 27025650288164872;848431\
    4405527 -51 27025650288164865;36185169114243 -50 27025650288164864;8525751279979 -49 27025\
    650286100480;1550444342573 -50 27025650286071808;20363678377997 -51 27025650286068224;5266\
    263524899 -51 27025650286067776;10726075456839 -51 27025650286067720;-2593501599497 -51 27\
    025650286067713;-9524855406717 -51 27025650286067712;9894920242217 -51 27025650284003328;3\
    724958657679 -51 27025650283974656;-4656066546589 -50 27025650283971072;4052548922503 -51 \
    27025650283970624;-1218793955049 -49 27025650283970568;2437381156169 -50 27025650283970561\
    \x3b12864375346501 -50 27025650283970560;1961675553153 -50 27025650279809024;-987332548736\
    5 -51 27025650279780352;-7354157582785 -51 27025650279776768;41473211871 -46 2702565027977\
    6320;1897187351157 -51 27025650279776264;8720255040899 -51 27025650279776257;6799969956065\
    1 -51 27025650279776256;22361076823243 -51 27025650275614720;-10958933753963 -51 270256502\
    75582464;-27208365451531 -51 27025650275582016;-1771015075121 -48 27025650275581953;-42882\
    947534049 -50 27025650275581952;22422188661683 -51 27025650273517568;-7146486690729 -50 27\
    025650273488896;2191818656041 -49 27025650273485312;-2941221317171 -48 27025650273484864;1\
    71884080371 -46 27025650273484808;-484303812103 -48 27025650273484801;-33034814205555 -51 \
    27025650273484800;12887107976787 -51 27025650216894464;-2679522796935 -50 2702565021686579\
    2;-1554357131605 -51 27025650216862208;20463893902553 -51 27025650216861760;1003565421817\
    9 -51 27025650216861704;-889888055931 -51 27025650216861697;9119437022437 -50 270256502168\
    61696;-29997546954839 -51 27025650212700160;-3671192284187 -50 27025650212671488;-25569379\
    92773 -49 27025650212667904;9058420305843 -50 27025650212667456;-548647352853 -48 27025650\
    212667400;-13799974275219 -50 27025650212667393;2688460733729 -51 27025650212667392;-59151\
    2344585 -47 27025650206408704;-10750584009791 -50 27025650206380032;676772722455 -49 27025\
    650206376448;-558270427347 -49 27025650206376000;-2248692681871 -50 27025650206375944"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-418\
    446258619 -51 27025650206375937;6586737903981 -51 27025650206375936;-2406036652941 -51 270\
    25650204311552;10255267140989 -51 27025650204279296;1023221875835 -51 27025650204278848;18\
    25117214967 -48 27025650204278785;2460995876209 -50 27025650204278784;7131150008389 -49 27\
    025650086871040;14511966498923 -51 27025650086842368;12272331355877 -51 27025650086838784;\
    154325737737 -44 27025650086838336;-1518141820359 -51 27025650086838280;289294180729 -51 2\
    7025650086838273;13315465585577 -51 27025650086838272;1604051574235 -48 27025650084773888;\
    -866709943193 -50 27025650084745216;-8612466764261 -50 27025650084741632;17727599591733 -5\
    1 27025650084741184;3073429490611 -50 27025650084741128;1548218091327 -48 2702565008474112\
    1;14233979262795 -50 27025650084741120;-13533156350031 -51 27025650082676736;-416861285341\
    1 -51 27025650082648064;-14586148953281 -51 27025650082644032;-4727302309845 -51 270256500\
    82643969;-19837515295043 -51 27025650082643968;30312738747571 -51 27025650078482432;150448\
    90813979 -50 27025650078453760;2946407424925 -50 27025650078449728;924335706341 -51 270256\
    50078449665;-19833410655339 -50 27025650078449664;19991153460415 -51 27025650074288128;-26\
    13279818585 -51 27025650074259456;-1642048698663 -49 27025650074255872;-167789468919 -51 2\
    7025650074255424;-7424422146649 -51 27025650074255368;-912287242743 -49 27025650074255361;\
    4480177940565 -49 27025650074255360;3989286468769 -50 27025650072190976;10988081525649 -5\
    1 27025650072162304;9114345638519 -51 27025650072158720;469370941375 -50 27025650072158272\
    \x3b-3413119919729 -51 27025650072158216;-1263306229499 -51 27025650072158209;-87489063817\
    187 -51 27025650072158208"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.rows.drop 2074).take 302) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice004.rows.drop 26).take
        302 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.one 26 302 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice004.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice007.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 5550).take 210) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice010.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice011.rows).drop
        430).take 210 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.two 430 210 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice010.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice011.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice012.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512
    (certificateNumeral% "147476016165183737613385936922031727630382965685266896767281378090019\
    4041792919697467910462754026487923381079304637118523611999652152422022814634445115660475\
    9837765504898397001793300634841166265240535012115757399020433575352988242056336346523536\
    467479654581568560180925166316588545722889334416129270284091712")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.rows.drop 2074).take 302)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 5550).take 210)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice014
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice015



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-20683668578621 -51 27025650070093824\
    \x3b-1792430477667 -47 27025650070065152;1942714523937 -49 27025650070061568;-515751342045\
    9 -51 27025650070061120;-961983006663 -51 27025650070061064;-802137830311 -48 270256500700\
    61057;9274883904753 -50 27025650070061056;-5421924117507 -49 27025650067996672;-1961627803\
    663 -49 27025650067964416;-12272853359727 -51 27025650067963968;-5801962781917 -51 2702565\
    0067963905;-14912991367279 -51 27025650067963904;-11826362041903 -50 27025650065899520;-40\
    26689891663 -51 27025650065870848;4519868020561 -51 27025650065866816;755083236439 -48 270\
    25650065866753;15953276341081 -51 27025650065866752;-8574531627641 -51 27025646328774656;-\
    18597046248657 -50 27025646328745984;17287901812599 -51 27025646328741952;4414813655563 -5\
    1 27025646328741889;26605197540607 -51 27025646328741888;-1071208434005 -49 27025646326677\
    504;7544844601533 -51 27025646326648832;-2748365816659 -49 27025646326644800;-74429628979\
    1 -51 27025646326644737;25823383478017 -51 27025646326644736;1544408328985 -49 27025646324\
    580352;14075881203611 -51 27025646324551680;3238245402603 -51 27025646324547648;7095266230\
    779 -51 27025646324547585;3467616977965 -50 27025646324547584;820523740329 -50 27025646194\
    556928;12613121333619 -50 27025646194528256;4803259619795 -51 27025646194524224;1881387969\
    603 -51 27025646194524161;36970139332519 -51 27025646194524160;3575021041679 -50 270256461\
    92459776;-1570882111835 -50 27025646192431104;9515812039967 -51 27025646192427072;26634900\
    037981 -51 27025646192427009;28056506648837 -51 27025646192427008;-315324184279 -45 270256\
    46190362624;427124919671 -49 27025646190333952;-6987061934141 -50 27025646190329920;979004\
    712055 -48 27025646190329857;-15984861780571 -51 27025646190329856;-4518550322353 -51 2702\
    5646186168320;6372685231209 -51 27025646186139648;3376841675161 -49 27025646186135616;6317\
    455387351 -51 27025646186135553;10356289677599 -51 27025646186135552;3061872546999 -48 270\
    25646060339200;-4930294476855 -50 27025646060310528;-4382972028545 -50 27025646060306496;-\
    3905715244511 -51 27025646060306433;70274897925975 -51 27025646060306432;17307289651795 -5\
    1 27025646058242048;-1287024744629 -49 27025646058213376;1189155285979 -49 270256460582093\
    44;-10013498639105 -50 27025646058209281;17748284286143 -49 27025646058209280;-81520686635\
    85 -50 27025646056144896;-3871270682765 -51 27025646056116224;-6594946774057 -51 270256460\
    56112192;-16346323454151 -51 27025646056112129;18432683508397 -51 27025646056112128;307949\
    6241293 -51 27025646051950592;5239448439783 -51 27025646051921920;-1909046956145 -51 27025\
    646051917888;-14354679238867 -51 27025646051917825;-97316267659357 -51 27025646051917824;1\
    431149732575 -50 27025646047756288;-4270690285589 -50 27025646047727616;883453083615 -50 2\
    7025646047723584;1549868317085 -50 27025646047723521;30273647744573 -50 27025646047723520;\
    21760381434233 -51 27025645993230336;13460297018063 -51 27025645993201664;-1994925216289 -\
    49 27025645993197632;5832064547867 -50 27025645993197569;-83495807075 -49 2702564599319756\
    8;23597731810339 -51 27025645991133184;78630095177 -44 27025645991104512;-509032222119 -4\
    9 27025645991100480;-3575044400425 -50 27025645991100417;-1815138900873 -48 27025645991100\
    416;-877748768209 -47 27025645989036032;32364608818277 -51 27025645989007360;-215752881353\
    5 -50 27025645989003328;2711116539919 -50 27025645989003265;927383496355 -51 2702564598900\
    3264;-1367471193635 -50 27025645984841728;-1342573880245 -51 27025645984813056;-2238455016\
    0893 -51 27025645984809024;-9091725499105 -51 27025645984808961;-20825192334167 -51 270256\
    45984808960;-3372437260283 -49 27025645980647424;21961640313361 -51 27025645980618752;1222\
    7102173001 -50 27025645980614720;1072896296523 -49 27025645980614657;-5337722023369 -50 27\
    025645980614656;86087940513 -49 27025645978550272;-1148237689735 -48 27025645978521600;192\
    87223704609 -51 27025645978517568;638489081357 -51 27025645978517505;7397052890487 -50 270\
    25645978517504;-16205316001329 -51 27025645926121472;-2784711486957 -51 27025645926092800;\
    -8332384248917 -51 27025645926088768;8330638943493 -51 27025645926088705;-120704316658231 \
    -51 27025645926088704;-175286371893 -47 27025645924024320;-13569090070439 -51 270256459239\
    95648;-236460120431 -50 27025645923991616;-10051936404207 -51 27025645923991553;-120408385\
    189101 -51 27025645923991552;20628639308555 -51 27025645921927168;400394806187 -47 2702564\
    5921898496;4242768163387 -49 27025645921894464;1753570603541 -49 27025645921894401;2783741\
    4033985 -51 27025645921894400;20683413646031 -51 27025645917732864;-3896704776993 -50 2702\
    5645917704192;-672032889875 -48 27025645917700160;-11260803068729 -51 27025645917700097;-5\
    67980158687 -49 27025645917700096;7885589738699 -51 27025645913538560;16887196148937 -51 2\
    7025645913509888;5485734124131 -50 27025645913505856;-643638917949 -48 27025645913505793;-\
    54568520828067 -51 27025645913505792;-2502261744725 -49 27025645911441408;-6199620520135 -\
    51 27025645911412736;891955068959 -47 27025645911408704;-14569910304937 -51 27025645911408\
    641;16897300388745 -50 27025645911408640;-2532405435801 -49 27025645909344256;55775695053 \
    -46 27025645909315584;67886146839 -49 27025645909311552;-4563948267343 -51 270256459093114\
    89;40790182511179 -51 27025645909311488;1909679056443 -49 27025645791903744;8538681799083 \
    -51 27025645791875072;-6297689984201 -51 27025645791871040;-3754971184555 -51 270256457918\
    70977;-349398085303 -50 27025645791870976;-600242218737 -48 27025645789806592;184994698383\
    5 -49 27025645789777920;-2114394456255 -50 27025645789773888;-1212651553497 -51 2702564578\
    9773825;4694389443257 -49 27025645789773824;10134447791659 -51 27025645787709440;181220065\
    93499 -51 27025645787680768;-3433898206359 -51 27025645787676736;-8815108384957 -51 270256\
    45787676673;10311859441409 -50 27025645787676672;-7873688616663 -51 27025645783515136;3482\
    506990145 -51 27025645783486464;-5550964600475 -51 27025645783482432;-11104114189365 -51 2\
    7025645783482369;-28101852646395 -51 27025645783482368;13824703257321 -51 2702564577932083\
    2;-28226500588787 -51 27025645779292160;2661586981465 -50 27025645779288128;9162322049949 \
    -50 27025645779288065;27919969036367 -50 27025645779288064;-22711178988495 -51 27025645777\
    223680;-4116328618721 -50 27025645777195008;3232150685323 -49 27025645777190976;6933344424\
    413 -50 27025645777190913;-5482937200765 -50 27025645777190912;-1499156828479 -49 27025645\
    775126528;-1056279318877 -51 27025645775097856;5845840150631 -51 27025645775093824;7600171\
    63029 -51 27025645775093761;28977285362649 -50 27025645775093760;1847772967551 -51 2702564\
    5770932224;1060188193843 -50 27025645770903552;1964898223363 -51 27025645770899520;2256318\
    275715 -51 27025645770899457;18959615351087 -50 27025645770899456;-13022529882107 -51 2702\
    5444331094016;12669731591863 -51 27025444331061760;-2877707963069 -48 27025444331061256;-1\
    849259308753 -46 27025444331061248;21901310184985 -51 27025444328996864;205886121159 -51 2\
    7025444328964608;3619830636497 -51 27025444328964160;5886094181725 -50 27025444328964104;-\
    9896249237843 -51 27025444328964096;6184036729537 -51 27025444324802560;-12333330082425 -5\
    1 27025444324773888;12507584582613 -51 27025444324769800;-4917683193983 -49 27025444324769\
    792;-755701292321 -49 27025444322705408;14476321062455 -51 27025444322676736;-304380017357\
    7 -51 27025444322672704;4582699998975 -50 27025444322672648;3947371417195 -51 270254443226\
    72640;3524447397771 -51 27025444255596544;769136098797 -51 27025444255567872;104304581773\
    1 -50 27025444255563840;-4518354358471 -50 27025444255563784;496899234799 -49 270254442555\
    63776;-223313686987 -48 27025444188487680;3910543448881 -50 27025444188459008;182126536699\
    9 -50 27025444188455424;22718279550599 -51 27025444188454976;48193364853 -49 2702544418845\
    4920;10454190611445 -48 27025444188454912;2967208188687 -50 27025444186390528;-28992627470\
    51 -50 27025444186358272;5813843718205 -50 27025444186357768;-8141801362073 -51 2702544418\
    6357760;709478681733 -50 27025444184293376;-357709795543 -49 27025444184261120;-2989035092\
    875 -51 27025444184260616;-1083927937735 -48 27025444184260608;1110382733143 -47 270254440\
    56367104;7639281116315 -50 27025444056338432;2783667651891 -51 27025444056334848;418486158\
    5275 -50 27025444056334400;-10394399734047 -51 27025444056334344;75932541562313 -51 270254\
    44056334336;-13000381923501 -50 27025444054269952;23259597733797 -51 27025444054241280;125\
    3952131945 -50 27025444054237696;726996939641 -51 27025444054237248;796143974559 -49 27025\
    444054237192;-17157621810785 -50 27025444054237184;-1168011608335 -49 27025444052172800;-3\
    649308793449 -50 27025444052140544;1897349488503 -51 27025444052140096;-303852711349 -48 2\
    7025444052140040;6455631008713 -50 27025444052140032;-6845252457307 -51 27025444050075648;\
    11031728517973 -51 27025444050043392;3988201569769 -50 27025444050042944;-20584059741351 -\
    51 27025444050042888;4170889664645 -51 27025444050042880;-3579800095763 -49 27025444047978\
    496;2350240114853 -49 27025444047946240;12021265978151 -51 27025444047945736;456974431640\
    1 -51 27025444047945728;122832633353 -44 27025444045881344;1532356785971 -50 2702544404584\
    9088;-617021208413 -51 27025444045848640;-11829855884975 -51 27025444045848584;69006860264\
    5 -50 27025444045848576;-1211496313847 -47 27025443926343680;-1393159868349 -48 2702544392\
    6315008;506821528435 -50 27025443926311424;-8616448936833 -51 27025443926310976;-364045622\
    2335 -50 27025443926310920;-1159391806427 -50 27025443926310912;-18256132625855 -51 270254\
    43920052224;3584623484323 -51 27025443920023552;-13414447846791 -51 27025443920019520;-251\
    87057214833 -51 27025443920019464;-21383552474933 -50 27025443920019456;-5999323439 -45 27\
    025443917955072;-1328587943585 -51 27025443917926400;1230801241945 -51 27025443917922312;-\
    664914996605 -49 27025443917922304;430977848709 -51 27025443915857920;-5921713745295 -51 2\
    7025443915829248;-1313928768125 -48 27025443915825664;-8329667207183 -51 27025443915825160\
    \x3b-6255880414087 -48 27025443915825152;-9470046610429 -51 27025443911663616;125101103455\
    03 -51 27025443911634944;-7500175053237 -51 27025443911631360;10226729481965 -51 270254439\
    11630912;9704721188261 -50 27025443911630856;38010354926241 -51 27025443911630848;-3734677\
    195229 -51 27025443909566464;-1949590028597 -51 27025443909534208;8007892964557 -51 270254\
    43909533704;617070985185 -49 27025443909533696;7907986041459 -51 27025443907469312;-843480\
    9153939 -51 27025443907440640;10471822513985 -51 27025443907436552;8655715971365 -51 27025\
    443907436544;1772471067113 -51 27025440036126720;1222000499725 -49 27025440036098048;13624\
    80355959 -50 27025440036094016;14670281651 -50 27025440036093960;-7429792204273 -49 270254\
    40036093952;2091430399517 -49 27025440034029568;2194065336445 -50 27025440034000896;-22865\
    20785431 -49 27025440033996864;-325724075479 -49 27025440033996808;-35308130287851 -51 270\
    25440033996800;-2210590992893 -51 27025440029835264;6727641128407 -51 27025440029806592;-5\
    113738062677 -50 27025440029802504;1734598526935 -51 27025440029802496;-2783332643283 -49 \
    27025440027738112;-9680011942147 -51 27025440027709440;2434916616509 -49 27025440027705408\
    \x3b171149942949 -47 27025440027705352;24144926523541 -51 27025440027705344;1485193778571 \
    -49 27025439960629248;-488285728383 -50 27025439960600576;-523588516281 -49 27025439960596\
    544;674352362979 -49 27025439960596488;-4066243863891 -50 27025439960596480;-767498025772\
    7 -51 27025439899811840;6135642350963 -51 27025439899783168;25919238699 -42 27025439899779\
    136;14730351081713 -51 27025439899779080;127785380445 -48 27025439899779072;1575697382385\
    3 -51 27025439893520384;1223099403929 -50 27025439893491712;12902830950681 -51 27025439893\
    487680;-2897281127365 -48 27025439893487624;12927113296691 -50 27025439893487616;183634464\
    509 -46 27025439891423232;5615127680477 -51 27025439891394560;1852942629409 -50 2702543989\
    1390472;10638794199011 -51 27025439891390464;1060787242999 -50 27025439889326080;335949909\
    3427 -50 27025439889297408;-1427347554577 -51 27025439889293320;11349224656219 -50 2702543\
    9889293312;-1146661983619 -51 27025439767691264;3202678152189 -50 27025439767662592;-69271\
    0784595 -49 27025439767658560;247073526211 -47 27025439767658504;8741089431959 -49 2702543\
    9767658496;-6311776985445 -50 27025439765594112;-14009274233095 -51 27025439765565440;-174\
    370491261 -51 27025439765561408;-8035015934963 -51 27025439765561352;27370824743617 -51 27\
    025439765561344;22364305312009 -51 27025439761399808;9850133749927 -51 27025439761371136;3\
    030194431925 -50 27025439761367104;-19248700547709 -51 27025439761367048;-21319414168615 -\
    51 27025439761367040;11917640406007 -51 27025439759302656;18834225094657 -51 2702543975927\
    3984;25090744874939 -51 27025439759269952;-321910271785 -47 27025439759269896;198297373774\
    41 -51 27025439759269888;2168142545057 -51 27025439757205504;5671335124533 -51 27025439757\
    176832;3038862749513 -49 27025439757172800;-7908497914591 -51 27025439757172744;6575008262\
    137 -51 27025439757172736;1637558128849 -50 27025439755108352;-3210672911395 -51 270254397\
    55079680;-13462595542159 -51 27025439755075648;-11122199920845 -51 27025439755075592;-8570\
    881329655 -48 27025439755075584;6824506833043 -50 27025439753011200;-4198552588347 -49 270\
    25439752982528;-24078117391775 -51 27025439752978440;1916398274151 -51 27025439752978432;4\
    569329689891 -51 27025439750914048;1535630927433 -49 27025439750885376;-2020179078921 -50 \
    27025439750881344;-3636934042475 -51 27025439750881288;610994175263 -49 27025439750881280;\
    -11147951005895 -51 27025439631376384;-6110760500281 -51 27025439631347712;9254062557215 -\
    51 27025439631343680;-17054556467 -49 27025439631343624;17895515676705 -50 270254396313436\
    16;-4329177177009 -50 27025439625084928;1140234412815 -51 27025439625056256;4751234842683 \
    -51 27025439625052224;2986765416329 -48 27025439625052168;-34237836670189 -50 270254396250\
    52160;1345252640277 -50 27025439622987776;-96556119861 -47 27025439622959104;125391103062\
    7 -51 27025439622955016;2016914066779 -50 27025439622955008;3441393782457 -50 270254396208\
    90624;12548799573295 -50 27025439620861952;10359457831153 -50 27025439620857864;1867984846\
    5267 -51 27025439620857856;-7181329606209 -49 27025439616696320;4812454980755 -50 27025439\
    616667648;-15404979468547 -51 27025439616663616;16304939149259 -51 27025439616663560;14077\
    152177975 -50 27025439616663552;-3084182062339 -51 27025439612502016;-7802862004305 -51 27\
    025439612473344;-6047916250395 -50 27025439612469256;9113218862477 -51 27025439612469248;6\
    088525033557 -51 27025375611617280;20479710319225 -51 27025375611584520;-4988520237035 -5\
    1 27025375611584512;-36294161331327 -51 27025375605325824;18527249053905 -51 2702537560529\
    7152;-18799151482303 -51 27025375605293568;-10010345973303 -50 27025375605293064;-38276571\
    291645 -50 27025375605293056;25970849104837 -51 27025375603228672;-5236199364123 -50 27025\
    375603195968;7553698484585 -51 27025375603195912;182428707273 -49 27025375603195904;-56921\
    58782483 -51 27025375469010944;2408063966757 -49 27025375468978240;3059133061547 -49 27025\
    375468978184;1066919527283 -51 27025375468978176;470393881935 -49 27025375464816640;282692\
    0812981 -51 27025375464783880;-26148526565471 -50 27025375464783872;-3409990713427 -49 270\
    25375206866944;6395592307 -50 27025375206838272;6722245991119 -51 27025375206834688;219187\
    12584123 -51 27025375206834240;-504664386315 -51 27025375206834184;35024629378601 -51 2702\
    5375206834176;-10204268251025 -50 27025375200575488;-204380683249 -47 27025375200546816;-7\
    665869193255 -50 27025375200543232;20887953740423 -51 27025375200542784;6996796237963 -51 \
    27025375200542728;50215256417497 -50 27025375200542720;15123190942501 -51 2702537519638118\
    4;-23215271874167 -51 27025375196352512;19715473233019 -51 27025375196348928;-365270943025\
    43 -51 27025375196348424;52084618162675 -50 27025375196348416;-8352258843647 -50 270253751\
    92186880;11363404101451 -51 27025375192154176;1646085388829 -50 27025375192154120;-2107576\
    7073531 -49 27025375192154112;-31649093261 -46 27025375190089728;-1064141213679 -50 270253\
    75190057472;6389039982389 -50 27025375190056968;-10780531907463 -50 27025375190056960;-440\
    361948429 -49 27025375187992576;10967177936973 -51 27025375187963904;841153664721 -49 2702\
    5375187960320;5100250767347 -50 27025375187959816;-21153642563785 -50 27025375187959808;78\
    48047425101 -51 27025358431748096;785442425007 -48 27025358431719424;6922926317275 -50 270\
    25358431715840;-1800134188229 -50 27025358431715392;17365582501647 -49 27025358431715328;5\
    72484408683 -49 27025358429650944;-3255286217523 -49 27025358429618688;4025830032087 -50 2\
    7025358429618240;-67373566647 -49 27025358429618176;-12983498880699 -51 27025358425456640;\
    -20930983342085 -51 27025358425427968;15339713148301 -51 27025358425424384;-9519277800257 \
    -50 27025358425423936;19892276951391 -51 27025358425423872;-1601750480499 -48 270253584233\
    59488;291267292163 -47 27025358423330816;781970505645 -48 27025358423327232;-1351042849575\
    1 -51 27025358423326784;-5107142100793 -50 27025358423326720;8827167578135 -49 27025358291\
    238912;-337439743669 -50 27025358291210240;-13354451762103 -51 27025358291206656;-33395018\
    63213 -48 27025358291206208;8369815832341 -51 27025358291206144;3286269270787 -49 27025358\
    289141760;-8033445678121 -51 27025358289113088;18621477107933 -50 27025358289109504"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-14066\
    47238165 -49 27025358289109056;31070321948383 -50 27025358289108992;4854049736403 -50 2702\
    5358284947456;-2699280211199 -49 27025358284915200;6379833041097 -51 27025358284914752;-86\
    30743960415 -51 27025358284914688;4669717601581 -51 27025358157021184;135340944369 -45 270\
    25358156992512;239096727853 -51 27025358156988928;750781383811 -47 27025358156988480;-3793\
    93324065 -48 27025358156988416;-3318987624719 -49 27025358154924032;7871691055087 -51 2702\
    5358154895360;-1814376942289 -50 27025358154891776;-5821686722911 -50 27025358154891328;15\
    943176579197 -51 27025358154891264;6284647193319 -51 27025358150729728;-13508108885971 -5\
    1 27025358150697472;22125543725247 -51 27025358150697024;-3870880581605 -49 27025358150696\
    960;7064199350657 -50 27025358146535424;1652775000063 -51 27025358146503168;833269974431 -\
    49 27025358146502720;-5341263870081 -49 27025358146502656;-4220914461341 -49 2702535802909\
    4912;-10366081783335 -51 27025358029066240;2285080010245 -49 27025358029062656;-9988257273\
    427 -50 27025358029062208;-30910034488899 -50 27025358029062144;15154959178343 -51 2702535\
    8026997760;3351279869129 -49 27025358026969088;-1319380134451 -49 27025358026965504;140016\
    39198305 -50 27025358026965056;41907288058265 -50 27025358026964992;8065880407505 -51 2702\
    5358022803456;-1015462154081 -49 27025358022774784;898917919429 -48 27025358022771200;1085\
    13233331 -47 27025358022770752;6838056009105 -51 27025358022770688;19218059316163 -50 2702\
    5358020706304;-2784038191197 -51 27025358020677632;4021621597343 -49 27025358020674048;-26\
    492738144687 -51 27025358020673600;-61659723719 -49 27025358020673536"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.rows.drop 2376).take 337) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice005.rows).drop
        328).take 337 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.two 328 337
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice004.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice005.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice007.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 5760).take 198) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice011.rows.drop
        128).take 198 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.one 128 198 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice011.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice012.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 535
    (certificateNumeral% "351455158330790373650984113431291836809134354067524710031897044153934\
    7788142150170516627922955733207792163481142349038883936977697012266139291673916263670928\
    3566813089507722363714944102542797266804935514208892602986597632412831869255280953722408\
    13056246657611143224155855909772667836827783539101545851520320")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.rows.drop 2376).take 337)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 5760).take 198)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice016



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-4205432701545 -49 27025358016512000;\
    -15161368336635 -51 27025358016483328;-885335119923 -46 27025358016479744;-9464330564491 -\
    50 27025358016479296;-25127161013041 -49 27025358016479232;-8945666734655 -49 270253580123\
    17696;811261670375 -49 27025358012289024;-29075694800879 -51 27025358012285440;70786155027\
    7 -48 27025358012284992;34208820258631 -51 27025358012284928;-3110978619359 -51 2702535801\
    0220544;-679276604153 -48 27025358010188288;-16624770006077 -51 27025358010187840;-4776526\
    323663 -48 27025358010187776;-1782472708015 -48 27025358008123392;935402895779 -49 2702535\
    8008094720;-3065602554713 -49 27025358008091136;1305539551999 -49 27025358008090688;325257\
    22126149 -51 27025358008090624;-8604376176217 -50 27023657689710592;-7623825903703 -51 270\
    23657689681920;-17538512703233 -51 27023657689677832;18975153105223 -51 27023657689677825;\
    16204559932249 -50 27023657689677824;-8997266656207 -51 27023657687613440;-2496441071415 -\
    49 27023657687584768;-11397136646147 -51 27023657687580673;19336657662067 -51 270236576875\
    80672;5350654898263 -49 27023657685516288;474420072059 -51 27023657685487616;-206785790043\
    5 -51 27023657685483528;12987290432525 -51 27023657685483521;2741599865099 -49 27023657685\
    483520;10139348171287 -51 27023657551298560;-16079863170957 -51 27023657551269888;23126562\
    33367 -51 27023657551265800;-2060538999343 -51 27023657551265793;18484375583749 -51 270236\
    57551265792;4281150215439 -51 27023657421275136;-6446096007361 -49 27023657421246464;-4589\
    58982509 -46 27023657421242376;725524133087 -49 27023657421242369;1820640441439 -51 270236\
    57421242368;-9687539852359 -49 27023657419177984;-1727539116627 -51 27023657419149312;-204\
    84012031563 -51 27023657419145224;-5331630299861 -51 27023657419145217;-2191198484947 -50 \
    27023657419145216;41492699749197 -51 27023657417080832;321120279803 -45 27023657417052160;\
    3373529159587 -51 27023657417048072;-2277553240451 -51 27023657417048065;-31837703211063 -\
    51 27023657417048064;4887717038387 -51 27023657412886528;-55360125619 -48 2702365741285785\
    6;1997599112931 -50 27023657412853768;-7789682227785 -51 27023657412853761;-2883345495812\
    7 -51 27023657412853760;2034627698647 -51 27023657410789376;547442277643 -47 2702365741076\
    0704;18144476057 -47 27023657410756609;12356179486233 -50 27023657410756608;3093093811499 \
    -50 27023657408692224;-90219839045 -45 27023657408663552;-1418872997589 -51 27023657408659\
    464;-14917326175233 -51 27023657408659457;-1693307052641 -50 27023657408659456;-7427720265\
    71 -50 27023657354166272;6157324450301 -50 27023657354137600;1221324863049 -50 27023657354\
    133505;312893270981 -51 27023657354133504;-16281353918317 -50 27023657349971968;1929947410\
    2147 -51 27023657349943296;-1304440075153 -48 27023657349939208;-17464643598265 -51 270236\
    57349939201;-579818133753 -50 27023657349939200;1239845856785 -50 27023657345777664;-23312\
    65969827 -51 27023657345748992;-7069472693797 -50 27023657345744897;4978478596785 -51 2702\
    3657345744896;-11719654499627 -51 27023657341583360;-22635645603701 -51 27023657341554688;\
    -177129720279 -48 27023657341550600;6516427796287 -50 27023657341550593;10937390286641 -4\
    9 27023657341550592;-3262192714889 -49 27023657339486208;385320517013 -49 2702365733945753\
    6;13015072892767 -51 27023657339453441;-541623796429 -48 27023657339453440;-4753182782361 \
    -50 27023657282863104;-371736548613 -51 27023657282834432;5493176997381 -51 27023657282830\
    344;-542808835659 -50 27023657282830337;1961080862745 -51 27023657282830336;1011559250462\
    9 -50 27023657274474496;11398283223401 -50 27023657274445824;4144915409145 -51 27023657274\
    441736;759070575395 -48 27023657274441729;-23390760315171 -51 27023657274441728;-830496860\
    7837 -51 27023657272377344;4330330547599 -51 27023657272348672;-1786390242915 -49 27023657\
    272344577;8304049399873 -50 27023657272344576;-1763230074163 -51 27023657219948544;8931445\
    737147 -50 27023657219919872;-7265743489459 -51 27023657219915777;-13096659764957 -51 2702\
    3657219915776;-999196831697 -50 27023657215754240;26523467831877 -51 27023657215725568;773\
    488157439 -49 27023657215721480;1133994540871 -48 27023657215721473;9037063563193 -49 2702\
    3657215721472;7762130546265 -51 27023657211559936;3843312751639 -50 27023657211531264;1466\
    382869281 -51 27023657211527169;-3320239310623 -50 27023657211527168;10743590612287 -51 27\
    023657207365632;-2715432150179 -49 27023657207336960;-418576982277 -46 27023657207332872;-\
    1592845055997 -50 27023657207332865;-25954414059857 -51 27023657207332864;82045699713 -51 \
    27023657205268480;3649327846687 -50 27023657205239808;-2852413050157 -49 27023657205235713\
    \x3b-9103735398919 -51 27023657205235712;985836480879 -50 27023657203171328;-904680548065 \
    -51 27023657203142656;-1075697317121 -51 27023657203138561;-2175377092257 -50 270236572031\
    38560;-4490288991647 -51 27023657201074176;840845273477 -49 27023657201045504;-83976787610\
    67 -51 27023657201041409;10753055171211 -51 27023657201041408;33175182467887 -51 270236531\
    26307840;-12788940200529 -51 27023653126279168;24222405601567 -51 27023653126275080;-30584\
    574094981 -51 27023653126275073;-31153619627007 -51 27023653126275072;-105002721403 -45 27\
    023653124182016;-851750879227 -50 27023653124177921;26783376184871 -50 27023653124177920;-\
    2758417789269 -49 27023653122084864;-230212179365 -50 27023653122080776;-2655068105661 -4\
    9 27023653122080769;-17974802451299 -50 27023653122080768;11030541985531 -51 2702365311582\
    2080;1048781165981 -49 27023653115793408;-7190449074203 -49 27023653115789313;134578356285\
    25 -51 27023653115789312;13351003645803 -51 27023653113724928;-2914800104405 -49 270236531\
    13696256;8877823513535 -51 27023653113692168;1167696996011 -49 27023653113692161;-12813421\
    032901 -51 27023653113692160;-13073449224977 -51 27023653059198976;811950295069 -49 270236\
    53059170304;320191117587 -49 27023653059166209;3868491128313 -49 27023653059166208;-720721\
    3732257 -50 27023653055004672;-33716139638199 -51 27023653054976000;17604191537403 -51 270\
    23653054971912;-9483172060569 -50 27023653054971905;-6650709112539 -50 27023653054971904;-\
    964519827131 -51 27023653050781696;21926515247673 -51 27023653050777601;20278432624755 -5\
    1 27023653050777600;-5534576244841 -51 27023653046616064;2033586886749 -48 270236530465873\
    92;-814852693821 -48 27023653046583304;-7990521182359 -50 27023653046583297;-8873843279660\
    7 -51 27023653046583296;5680075575543 -51 27023653044518912;387345602843 -48 2702365304449\
    0240;10116684404839 -51 27023653044486145;5977527987 -45 27023653044486144;-9616039544785 \
    -51 27023652924952576;8607891663741 -50 27023652924948481;14035915216707 -51 2702365292494\
    8480;-1111050068973 -50 27023652912398336;5183222432627 -51 27023652912369664;-13839618560\
    993 -50 27023652912365576;2152431045699 -50 27023652912365569;-11118856675845 -49 27023652\
    912365568;3249335204265 -50 27023652910301184;-427622249437 -51 27023652910272512;18444298\
    246061 -51 27023652910268417;7934415546913 -51 27023652910268416;90689556699 -48 270236529\
    06078208;15265185759739 -51 27023652906074113;-8725387258317 -51 27023652906074112;-418430\
    0124421 -50 27023588970233856;-8900340934261 -50 27023588970205184;-656546502719 -51 27023\
    588970201096;-2190980103665 -50 27023588970201089;9417777598419 -51 27023588970201088;6425\
    06308891 -47 27023588968136704;-1708123181579 -49 27023588968108032;-3306726026125 -51 270\
    23588968103937;6447023146383 -50 27023588968103936;14293372513313 -50 27023588966039552;-7\
    307605693261 -50 27023588966010880;-47023251547 -46 27023588966006792;2995648195319 -48 27\
    023588966006785;17873785966079 -50 27023588966006784;-7382818852969 -51 27023588701798400;\
    7962117579565 -51 27023588701769728;8965392893907 -51 27023588701765640;7206011355837 -51 \
    27023588701765633;-42022530166173 -51 27023588701765632;-5279574162489 -51 270235886997012\
    48;1729168849097 -50 27023588699672576;-1467478954479 -50 27023588699668488;-770037370057 \
    -50 27023588699668481;-37880203138433 -51 27023588699668480;-7782871131907 -51 27023588697\
    604096;6063295396165 -50 27023588697575424;544829523381 -49 27023588697571336;-15763629129\
    481 -51 27023588697571329;-26594264250605 -51 27023588697571328;-13824944922135 -51 270235\
    88691312640;504956945399 -48 27023588691283968;144441657667 -49 27023588691279873;29725165\
    54589 -49 27023588691279872;-4229518267731 -49 27023588689215488;1701813151217 -48 2702358\
    8689186816;885666583435 -51 27023588689182728;559597840373 -48 27023588689182721;-15253989\
    196749 -50 27023588689182720;8170846650769 -51 27023588567580672;202965955841 -50 27023588\
    567552000;-2136736298133 -50 27023588567547905;38238171669723 -51 27023588567547904;-47900\
    6505315 -47 27023588563386368;-13916396841365 -51 27023588563357696;-299162408671 -50 2702\
    3588563353608;-2473505991979 -50 27023588563353601;22534955583219 -50 27023588563353600;-4\
    152443547505 -51 27023588554997760;-8796329395605 -51 27023588554969088;-9177914749619 -5\
    1 27023588554965000;-7650614098885 -51 27023588554964993;16609698431611 -50 27023588554964\
    992;20788787789 -46 27023588552900608;4159948845121 -51 27023588552871936;-3347583737023 -\
    51 27023588552867841;29037182421685 -51 27023588552867840;7457003386143 -51 27023588550803\
    456;11795971611573 -51 27023588550774784;-1517473006687 -51 27023588550770689;-10383141809\
    363 -51 27023588550770688;3898876775769 -49 27023588500471808;16343237362519 -51 270235885\
    00443136;1801188233759 -50 27023588500439041;-20211059074685 -51 27023588500439040;1073037\
    649745 -47 27023588496277504;1708727663455 -49 27023588496248832;-1992910835947 -49 270235\
    88496244744;-5013216011013 -51 27023588496244737;8194341742025 -50 27023588496244736;24928\
    891531195 -51 27023588487888896;3921876433161 -49 27023588487860224;8497420187829 -51 2702\
    3588487856136;4642342184567 -49 27023588487856129;-75802848839695 -51 27023588487856128;27\
    92619870621 -49 27023588483694592;9968641098877 -50 27023588483665920;-272212439685 -50 27\
    023588483661825;-17604948721469 -51 27023588483661824;-5779092203733 -51 27023588481597440\
    \x3b3292969382743 -49 27023588481568768;-6091252430631 -51 27023588481564673;-758677517269\
    3 -50 27023588481564672;-13630250254643 -50 27023580380299264;-7945228465857 -51 270235803\
    80270592;11793222412261 -50 27023580380266504;-5594792718241 -50 27023580380266497;1123685\
    0605009 -50 27023580380266496;-2047947301061 -50 27023580378202112;-6689645623211 -50 2702\
    3580378173440;-11581544652581 -51 27023580378169345;10391139259369 -51 27023580378169344;4\
    557116082339 -50 27023580376104960;3114494270461 -51 27023580376076288;-7357388650235 -51 \
    27023580376072200;7160065393897 -51 27023580376072193;2902454444079 -49 27023580376072192;\
    2597202576559 -49 27023580111863808;1886977896939 -51 27023580111835136;-3794105326143 -5\
    1 27023580111831048;5538753517557 -51 27023580111831041;-4178071653561 -49 270235801118310\
    40;-317317294295 -48 27023580109766656;949312819795 -48 27023580109737984;1320034803893 -4\
    8 27023580109733896;1504049001837 -51 27023580109733889;2208648482047 -51 2702358010973388\
    8;-14640680527341 -51 27023580107669504;8970056466241 -51 27023580107640832;1811643779761\
    9 -51 27023580107636744;-8073514878577 -51 27023580107636737;-45303275456067 -51 270235801\
    07636736;-1439547063231 -51 27023580101378048;8758759306315 -51 27023580101349376;22908939\
    063 -44 27023580101345281;-152248718848493 -51 27023580101345280;-1113291791893 -51 270235\
    80099280896;-4050937029745 -50 27023580099252224;-6544745118981 -51 27023580099248136;2147\
    126836153 -51 27023580099248129;155069961813445 -51 27023580099248128;8043007257225 -50 27\
    023579977646080;631493252393 -50 27023579977617408;-13206967073257 -51 27023579977613313;-\
    16159104025759 -51 27023579977613312;-9410780093041 -51 27023579973451776;-6819133811537 -\
    51 27023579973423104;793146272059 -49 27023579973419016;-13128190887169 -50 27023579973419\
    009;-9390881924469 -50 27023579973419008;-9196235100207 -51 27023579965063168;165696904525\
    49 -51 27023579965034496;17801664504277 -51 27023579965030408;5593332547427 -51 2702357996\
    5030401;18183914692025 -51 27023579965030400;2060972965601 -50 27023579960868864;-13478741\
    12769 -49 27023579960840192;4404365010495 -49 27023579960836097;48755189573539 -51 2702357\
    9960836096;7359276220801 -51 27023579910537216;-6804539048819 -51 27023579910508544;226221\
    8829183 -48 27023579910504449;-26065351597331 -51 27023579910504448;301922597899 -46 27023\
    579906342912;-6210123467091 -51 27023579906314240;-5323574955623 -51 27023579906310152;-67\
    1163034161 -48 27023579906310145;-2365992379017 -50 27023579906310144;-5473389175115 -51 2\
    7023579897954304;-670291077825 -47 27023579897925632;1288918204619 -49 27023579897921544;-\
    9028824879353 -51 27023579897921537;-33313175120895 -51 27023579897921536;1277172461997 -4\
    9 27023579893760000;4794216391885 -51 27023579893731328;6525027242501 -51 2702357989372723\
    3;-45438573556083 -51 27023579893727232;194421694629 -50 27023579891662848;1576538510715 -\
    49 27023579891634176;-3792763108101 -50 27023579891630081;-6080746406771 -51 2702357989163\
    0080;990163448859 -51 27023245372850176;17932322314083 -51 27023245372821504;-154726322651\
    69 -51 27023245372817472;1395649398463 -50 27023245372817416;-1107651184295 -48 2702324537\
    2817408;253915515341 -48 27023245368655872;-2334168774939 -49 27023245368627200;1374803279\
    267 -49 27023245368623168;10342392243313 -51 27023245368623112;14698165778849 -51 27023245\
    368623104;-12511502555931 -50 27023245238632448;-20686299658625 -51 27023245238603776;-389\
    5097623913 -51 27023245238600192;-12808300566087 -51 27023245238599688;79101791643 -49 270\
    23245238599680;18466970109047 -51 27023245234438144;5661871100191 -50 27023245234409472;-4\
    239232845069 -51 27023245234405888;-1599779125693 -51 27023245234405440;-14067066268899 -5\
    0 27023245234405384;9441851545091 -51 27023245234405376;-10950860324665 -51 27023245232340\
    992;-15974387837291 -51 27023245232312320;-4865689274787 -51 27023245232308288;10708941594\
    9 -51 27023245232308232;10246670258335 -51 27023245232308224;1396275242889 -49 27023245230\
    243840;1283416407085 -50 27023245230215168;2942970778909 -50 27023245230211584;-4300477789\
    43 -51 27023245230211080;9504688171035 -49 27023245230211072;20605088540907 -51 2702324517\
    1523584;-9568388558447 -50 27023245171494912;-935841165551 -48 27023245171490880;101623103\
    4079 -50 27023245171490824;-6628603689529 -51 27023245171490816;2398786380869 -49 27023245\
    167329280;-3050792261749 -50 27023245167300608;155182625259 -45 27023245167296576;-6676481\
    7831 -44 27023245167296520;27659265338441 -51 27023245167296512;767954959179 -48 270232451\
    63134976;-35524904057105 -51 27023245163106304;1862085959319 -50 27023245163102720;-274435\
    9420217 -51 27023245163102272;-1123981587531 -51 27023245163102216;5562533061627 -49 27023\
    245163102208;-124789485697 -47 27023245161037824;1956383544367 -51 27023245161009152;14225\
    04223779 -50 27023245161005120;-3388120978669 -50 27023245161005064;-13591091000555 -51 27\
    023245161005056;77552793033 -44 27023245104414720;9046384614857 -51 27023245104386048;6725\
    365817823 -51 27023245104382016;-2027268532741 -50 27023245104381960;-34656600392093 -51 2\
    7023245104381952;418079993201 -49 27023245100220416;-10090888321959 -51 27023245100191744;\
    -7253718717035 -51 27023245100187712;-4860346199543 -51 27023245100187656;14272724729053 -\
    51 27023245100187648;8147530888051 -50 27023245096026112;23925155869419 -51 27023245095997\
    440;16899350971597 -51 27023245095993856;1602930462253 -50 27023245095993408;2253684382188\
    5 -51 27023245095993352;1239760069553 -51 27023245095993344;18033321139917 -50 27023245093\
    928960;1972271496563 -49 27023245093900288;-17323668898491 -51 27023245093896256;-19927232\
    790381 -50 27023245093896200;-3931728458305 -51 27023245093896192;5496305659089 -51 270232\
    45091831808;3879699146691 -51 27023245091803136;-5174922968579 -51 27023245091799104;-1275\
    1418941405 -51 27023245091799048;-8521910058383 -49 27023245091799040;3505089011103 -51 27\
    023244970196992;-6254794173095 -51 27023244970168320;11267543979641 -51 27023244970164736;\
    14889256995609 -51 27023244970164232;27441267998157 -51 27023244970164224;-4101912693277 -\
    50 27023244966002688;5811640697375 -51 27023244965974016;2343248964829 -50 270232449659704\
    32;6432369973137 -50 27023244965969984;-6070496478217 -51 27023244965969928;-836107273628\
    3 -51 27023244965969920;-6311512695981 -50 27023244963905536;-12962239060419 -50 270232449\
    63876864;476566964921 -49 27023244963873280;1399084715913 -49 27023244963872832;-153231671\
    3093 -51 27023244963872776;8869435261767 -51 27023244963872768;-1906673782937 -51 27023244\
    961808384;11998780257865 -51 27023244961779712;-281234937997 -49 27023244961776128;2198855\
    38475 -51 27023244961775624;5766082922093 -50 27023244961775616;-1134351686859 -47 2702324\
    4959711232;1517970220165 -48 27023244959682560;6833773435839 -50 27023244959678976;-328783\
    2629685 -50 27023244959678528;2007456878335 -51 27023244959678472;-35493128172637 -51 2702\
    3244959678464;-20288874077331 -51 27023244957614080;-203689061243 -44 27023244957585408;-9\
    199166522873 -50 27023244957581824;-1140695843607 -51 27023244957581376;-5568370399279 -5\
    1 27023244957581320;-11455222982031 -49 27023244957581312;1262016417219 -49 27023244955516\
    928;1862053420371 -51 27023244955488256;-271499391203 -51 27023244955484224;-172364078811\
    1 -49 27023244955484168;23682232019711 -50 27023244955484160"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-610496586707 -48 27023244953\
    419776;-5607497543517 -51 27023244953391104;-7407941537083 -50 27023244953387520;-20287480\
    10347 -51 27023244953387016;-15114087539975 -51 27023244953387008;-5218308793365 -51 27023\
    244903088128;-6236259584255 -50 27023244903059456;7566635653265 -50 27023244903055424;1973\
    569507525 -49 27023244903055368;-19409179209323 -51 27023244903055360;-429240288373 -47 27\
    023244898893824;1135938884337 -49 27023244898865152;17036520307563 -51 27023244898861120;-\
    8540953460597 -51 27023244898861064;-9553853657435 -50 27023244898861056;33833541097109 -5\
    1 27023244894699520;11246905226493 -50 27023244894670848;8097219246949 -50 270232448946672\
    64;-211870848595 -50 27023244894666816;-2358425619927 -49 27023244894666760;-4938946218342\
    3 -51 27023244894666752;-18426297779985 -51 27023244892602368;-5280636131327 -50 270232448\
    92573696;-7978363754461 -50 27023244892569664;18350766320635 -51 27023244892569608;7492675\
    432947 -50 27023244892569600;12816107461565 -51 27023244890505216;394252361257 -45 2702324\
    4890476544;-5856111853449 -51 27023244890472512;25514805313513 -51 27023244890472456;-2840\
    918112345 -49 27023244890472448;-2416618889757 -51 27023244886310912;11559048489395 -51 27\
    023244886282240;-6424013082809 -50 27023244886278656;1017851238233 -48 27023244886278208;-\
    4112155958067 -51 27023244886278152;-11088372998677 -50 27023244886278144;1017978866921 -4\
    9 27023244884213760;-2126828030273 -50 27023244884185088;-16102663145661 -51 2702324488418\
    1056;-18780218793793 -51 27023244884181000;-9391334937185 -51 27023244884180992;1079914311\
    895 -49 27023236782915584;-7113659618671 -51 27023236782886912;-13138120490005 -51 2702323\
    6782883328"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.rows.drop 2713).take 321) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice005.rows.drop
        153).take 321 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.one 153 321
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice005.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice007.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 5958).take 191) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice011.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice012.rows).drop
        326).take 191 := by
  have h := PrefixCheck326337.two 326 191 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice011.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice012.prefixPageLength
      (by decide)
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512
    (certificateNumeral% "219670031930158788660360041760160145158852434881433599468167067358914\
    7861939578958551796530697459508366545041642745297933520978870596939687949568739290401260\
    3171056502788591388285462936589397798536741288924515855992115252691178513658680402643219\
    6297672645385258646959903692487892312804149854561969062826004")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.rows.drop 2713).take 321)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 5958).take 191)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice016
end
end

/- ENReplay.Coefficients.Block332UpperMerge05Part0000Slice017 -/
section
/- ENReplay.Coefficients.Block332UpperMerge05Part0000Slice017 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice017



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "5035934922397 -50 27023236782882824;-\
    13001944777497 -50 27023236782882816;-8577357517961 -51 27023236778721280;911453239151 -5\
    0 27023236778692608;5277133846345 -51 27023236778689024;1981398609439 -51 2702323677868852\
    0;422800417043 -49 27023236778688512;4700260852599 -51 27023236711612416;-16516928135051 -\
    51 27023236711583744;-454324243115 -49 27023236711580160;1219038522615 -51 270232367115796\
    56;41110565893959 -51 27023236711579648;-534990100669 -48 27023236648697856;-876834753987\
    3 -51 27023236648669184;-3881292174565 -50 27023236648665600;-4412344305451 -50 2702323664\
    8665096;13743648929527 -51 27023236648665088;5009966906867 -51 27023236644503552;-65120722\
    66783 -50 27023236644474880;-2299937813883 -50 27023236644471296;-729679456471 -50 2702323\
    6644470792;16231587000173 -50 27023236644470784;18326142636149 -51 27023236642406400;-4916\
    686958539 -50 27023236642377728;2118111632199 -51 27023236642374144;-8167858322991 -50 270\
    23236642373640;2070148948349 -51 27023236642373632;-10102669812891 -51 27023236640309248;-\
    6221425960739 -51 27023236640280576;-3699795539213 -51 27023236640276992;956300537029 -50 \
    27023236640276488;651983167313 -50 27023236640276480;-933055424917 -51 27023236581588992;-\
    24517009680667 -51 27023236581560320;6319898166085 -51 27023236581556736;4921270235649 -5\
    1 27023236581556232;-5600512114297 -50 27023236581556224;871317661089 -47 2702323657739468\
    8;-4918730600457 -50 27023236577366016;5901629160149 -51 27023236577362432;1830740529963 -\
    50 27023236577361928;-6731893586985 -49 27023236577361920;-1809558142595 -51 2702323657529\
    7536;758926870755 -48 27023236575268864;-2467664887769 -48 27023236575265280;149841303729 \
    -50 27023236575264776;10904826710741 -50 27023236575264768;-10481083881561 -51 27023236573\
    200384;-44661835047 -48 27023236573171712;9207990219259 -51 27023236573168128;-20456404971\
    965 -51 27023236573167624;1757785224813 -47 27023236573167616;-952144681229 -51 2702323657\
    1103232;22483394263333 -51 27023236571074560;-134746899727 -49 27023236571070976;881605992\
    5275 -51 27023236571070472;3519405391427 -48 27023236571070464;8584411351817 -50 270232365\
    14480128;14291330957739 -50 27023236514451456;16658519670633 -51 27023236514447872;9180865\
    13155 -49 27023236514447368;37001057590169 -51 27023236514447360;-35330717689 -49 27023236\
    510285824;18569738902795 -51 27023236510257152;472713526953 -47 27023236510253568;15280760\
    764079 -51 27023236510253064;-18234399378477 -51 27023236510253057;-4867466769837 -51 2702\
    3236510253056;7082992649539 -51 27023236508188672;8276092134431 -51 27023236508160000;9252\
    3945263 -49 27023236508156416;3410180681171 -50 27023236508155912;-5873634852081 -49 27023\
    236508155904;298407444833 -50 27023236506091520;26973170880371 -51 27023236506062848;-8683\
    98168765 -51 27023236506059264;4649528081861 -49 27023236506058760;1483825805413 -48 27023\
    236506058753;33617780004443 -50 27023236506058752;21071815034523 -51 27023236503994368;743\
    0256126195 -50 27023236503965696;-9217879979743 -50 27023236503962112;-14380597811507 -51 \
    27023236503961608;-3442297196095 -51 27023236503961601;1531345205801 -51 27023236503961600\
    \x3b13812894218313 -51 27023236501897216;2002358303349 -51 27023236501868544;-613775349732\
    5 -51 27023236501864960;-1930253617963 -50 27023236501864456;1239357856411 -48 27023236501\
    864449;27994953360535 -49 27023236501864448;-19764867862241 -51 27023236380262400;-1148061\
    9666383 -51 27023236380233728;5269532030355 -51 27023236380230144;730462487071 -48 2702323\
    6380229640;-35156987601891 -51 27023236380229632;-4536854431655 -51 27023236376068096;3651\
    032912333 -50 27023236376039424;2422074300255 -49 27023236376035840;-5664440738127 -50 270\
    23236376035336;3139599348211 -49 27023236376035329;-4145792576595 -49 27023236376035328;18\
    3049545701 -46 27023236373970944;11518580460821 -51 27023236373942272;-284259006865 -48 27\
    023236373938688;-2717771699863 -51 27023236373938184;-32999149267501 -50 27023236373938176\
    \x3b-13372226731041 -51 27023236371873792;1360469149945 -50 27023236371845120;170348698049\
    3 -51 27023236371841536;-11038115971477 -50 27023236371841032;-7411266264115 -50 270232363\
    71841025;-73860947339887 -51 27023236371841024;-3759128440369 -51 27023236369776640;425608\
    2181011 -51 27023236369747968;9066421175605 -51 27023236369744384;-7079870757169 -51 27023\
    236369743880;23847874693 -49 27023236369743873;-53678496460371 -51 27023236369743872;-6751\
    663918477 -49 27023236367679488;-11966717054469 -51 27023236367650816;2911248751535 -51 27\
    023236367647232;-13486408456373 -51 27023236367646728;-4037426854637 -51 27023236367646721\
    \x3b-20099226943535 -48 27023236367646720;620893376321 -49 27023236363485184;197764803473\
    1 -50 27023236363456512;6064808207811 -51 27023236363452928;13365099336497 -51 27023236363\
    452424;12202692981087 -51 27023236363452417;42265603440225 -50 27023236363452416;488207566\
    3181 -50 27023236313153536;-1569168463235 -48 27023236313124864;-1100103206187 -49 2702323\
    6313121280;1172747938047 -51 27023236313120776;-3674763521853 -51 27023236313120768;189183\
    6898811 -50 27023236308959232;-14216902985767 -51 27023236308930560;-710767607509 -47 2702\
    3236308926976;-5627062974593 -50 27023236308926472;-1762630988333 -50 27023236308926465;-1\
    291979760485 -47 27023236308926464;10132046608531 -50 27023236306862080;13297849783187 -5\
    0 27023236306833408;294432352451 -47 27023236306829824;-807266758043 -47 27023236306829320\
    \x3b-24516002024967 -51 27023236306829312;24294384154115 -51 27023236304764928;42333774175\
    75 -51 27023236304736256;5127718952627 -49 27023236304732672;3488765950641 -51 27023236304\
    732168;1676673437299 -51 27023236304732161;4727529939747 -50 27023236304732160;4686517626\
    9 -45 27023236302667776;-18930114791021 -51 27023236302639104;-18076993861695 -50 27023236\
    302635520;-176880256571 -48 27023236302635016;2862000132557 -49 27023236302635009;-1337891\
    1399741 -51 27023236302635008;-6255603141179 -51 27023236300570624;10309662002779 -51 2702\
    3236300541952;-2829537997659 -49 27023236300538368;15293758734445 -51 27023236300537864;-1\
    577913733763 -51 27023236300537857;3538148739811 -50 27023236300537856;1815778907949 -49 2\
    7023236296376320;-2102698469885 -50 27023236296347648;-2352226159541 -51 27023236296344064\
    \x3b-1220814188797 -50 27023236296343560;-1716901421515 -50 27023236296343553;284837880046\
    1 -50 27023236296343552;20555491733595 -51 27023236294279168;-10284047380261 -51 270232362\
    94250496;4414107002947 -51 27023236294246912;331765001779 -50 27023236294246408;-933799880\
    3859 -51 27023236294246401;-20657336221617 -51 27023236294246400;11176428651149 -51 270231\
    07933896704;-6237001664129 -50 27023107933864448;4203027454383 -49 27023107933863944;-6196\
    959889287 -50 27023107933863937;-31942334873219 -51 27023107933863936;3397256744655 -51 27\
    023107929702400;-3027021604891 -50 27023107929673728;3326565232937 -49 27023107929670144;-\
    67232703127 -43 27023107929669640;199612102223 -49 27023107929669633;32975115761467 -51 27\
    023107929669632;16581168430667 -51 27023107795484672;-19879512663845 -51 27023107795456000\
    \x3b8987281487233 -50 27023107795452416;18717440379619 -51 27023107795451968;3451117178384\
    1 -51 27023107795451912;-94855263453 -46 27023107795451905;47979176585249 -50 270231077954\
    51904;3900691566729 -51 27023107791290368;-8486682393287 -51 27023107791258112;67639524310\
    9 -49 27023107791257608;6353604626717 -50 27023107791257601;6339385090929 -48 270231077912\
    57600;9880742235703 -50 27023107728375808;-27409116461927 -51 27023107728347136;-674344960\
    2533 -50 27023107728343552;-3054236495051 -51 27023107728343104;-6945755396825 -50 2702310\
    7728343048;-1055015333087 -49 27023107728343041;-55180324887031 -51 27023107728343040;-153\
    48330917665 -51 27023107724181504;-2216151426953 -49 27023107724149248;-7131408590173 -51 \
    27023107724148744;-2094854898539 -51 27023107724148737;-41651005459347 -51 270231077241487\
    36;-1137013191053 -48 27023107722084352;-2419934222619 -50 27023107722052096;1568457013162\
    1 -51 27023107722051592;368601575339 -50 27023107722051585;-33056573520505 -51 27023107722\
    051584;1848492255517 -50 27023107598352384;-4845737812661 -51 27023107598323712;-690500225\
    4673 -50 27023107598320128;27071242367801 -51 27023107598319680;3810141871721 -50 27023107\
    598319617;-75998737750583 -51 27023107598319616;-1386225552537 -51 27023107594158080;-3887\
    941111561 -51 27023107594129408;20586761260559 -50 27023107594125824;93784698299 -47 27023\
    107594125376;-4623320522813 -50 27023107594125320;4830833108581 -51 27023107594125313;-285\
    33644703945 -51 27023107594125312;-27117882175825 -51 27023107589963776;-7693300050889 -4\
    9 27023107589935104;3607516614815 -51 27023107589931520;-26744553643365 -51 27023107589931\
    072;-2064127116733 -49 27023107589931016;13181132342137 -51 27023107589931009;232024748633\
    83 -50 27023107589931008;28919140888151 -51 27023107587866624;29957624301033 -51 270231075\
    87837952;-2167326564371 -49 27023107587834368;7432048448161 -51 27023107587833920;16004239\
    047729 -51 27023107587833864;4056432348377 -50 27023107587833857;243983009837 -45 27023107\
    587833856;6956723039393 -51 27023107585769472;6101024682925 -51 27023107585737216;12556571\
    598041 -51 27023107585736712;1327609243769 -49 27023107585736705;-27996180535387 -50 27023\
    107585736704;19186211888279 -51 27023107583672320;6525759329083 -50 27023107583643648;1224\
    9027632657 -51 27023107583640064;-7356864673759 -51 27023107583639616;1391076628427 -49 27\
    023107583639553;-2061296467945 -50 27023107583639552;40341441732369 -51 27023107464134656;\
    -302904015139 -47 27023107464105984;7547507334005 -49 27023107464102400;11501227716641 -5\
    0 27023107464101952;17228058418423 -51 27023107464101896;-1719369430015 -50 27023107464101\
    889;-24349684153549 -51 27023107464101888;31893539460325 -51 27023107459940352;30461590225\
    15 -50 27023107459911680;-14606891227587 -51 27023107459908096;-4924545811537 -49 27023107\
    459907648;-2593709565487 -50 27023107459907592;-5436050458857 -51 27023107459907585;273078\
    39783165 -51 27023107459907584;7275020480513 -50 27023107455746048;7257810804075 -51 27023\
    107455717376;-2731111483221 -47 27023107455713792;-39838797261479 -51 27023107455713344;53\
    32304330953 -50 27023107455713288;-2654831926973 -50 27023107455713281;-13609997885699 -5\
    1 27023107455713280;-1240442082081 -50 27023107453648896;-18717014197335 -50 2702310745362\
    0224;-3565014360331 -51 27023107453616640;27461275884483 -51 27023107453616192;-6032845647\
    541 -50 27023107453616136;-6342362721439 -50 27023107453616129;7755908218231 -50 270231074\
    53616128;16460662872709 -51 27023107451551744;-12737761541179 -50 27023107451523072;-36275\
    9682903 -47 27023107451519488;14252609362815 -51 27023107451519040;-11470650221745 -51 270\
    23107451518984;22562868054369 -51 27023107451518977;68897465054747 -51 27023107451518976;-\
    1488894364653 -50 27023107449454592;-2503577177559 -51 27023107449425920;9882009444937 -5\
    1 27023107449422336;-897626704453 -48 27023107449421888;-3602476734025 -50 270231074494218\
    32;3887960611 -50 27023107449421825;-66799589411441 -51 27023107449421824;-25097332832565 \
    -51 27023107447357440;-6607344718545 -49 27023107447325184;13332852194215 -51 270231074473\
    24680;3779887428955 -51 27023107447324673;-36324741228401 -50 27023107447324672;8470852738\
    167 -51 27023107445260288;6310557337099 -51 27023107445231616;-18024739128285 -51 27023107\
    445228032;-29659756807275 -51 27023107445227584;-9428166380481 -50 27023107445227528;-6217\
    079290449 -50 27023107445227521;29858841876763 -50 27023107445227520;4169363114831 -51 270\
    23090888245248;8342773275311 -50 27023090888216576;7251224900373 -51 27023090888212992;205\
    0532016095 -51 27023090888212544;-6926204485367 -50 27023090888212481;62717557811939 -51 2\
    7023090888212480;-438225197983 -47 27023090754027520;-2969034172745 -50 27023090753998848;\
    958287196773 -49 27023090753995264;15380833788307 -51 27023090753994816;-19268587673327 -5\
    1 27023090753994753;-12195414487655 -50 27023090753994752;-60437790911 -46 270230906198097\
    92;19961301964475 -51 27023090619781120;16418687708219 -51 27023090619777536;1349662458027\
    1 -51 27023090619777088;-14919039885 -48 27023090619777025;13135171540507 -49 270230906197\
    77024;-12407916371025 -51 27023090615615488;1703672240807 -50 27023090615586816;9674312566\
    505 -51 27023090615583232;14732752140981 -51 27023090615582784;9378520073961 -50 270230906\
    15582721;-234995702947 -51 27023090615582720;-1533352578097 -50 27023090611421184;48635522\
    57113 -50 27023090611392512;-2471715235299 -48 27023090611388928;17742495876475 -51 270230\
    90611388480;-7253707176505 -51 27023090611388417;3155668769941 -49 27023090611388416;-1336\
    9471048579 -51 27023090552700928;-71665933500485 -51 27023090552672256;655650053255 -48 27\
    023090552668672;-28192135385251 -51 27023090552668224;-8801398896701 -51 27023090552668161\
    \x3b-122299898202691 -50 27023090552668160;5305377068997 -50 27023090548506624;-1120461183\
    9887 -51 27023090548477952;4178114720277 -49 27023090548474368;5607761318161 -51 270230905\
    48473920;-1453361101049 -50 27023090548473857;3423976021063 -51 27023090548473856;-1969738\
    0447277 -51 27023090544312320;1658073967469 -51 27023090544283648;29389914667073 -51 27023\
    090544280064;-52313074674509 -51 27023090544279616;16281665454539 -51 27023090544279553;39\
    723091994131 -51 27023090544279552;-18340177344927 -51 27023090542215168;23347152381103 -5\
    1 27023090542186496;1859701885823 -51 27023090542182912;46131602657359 -51 270230905421824\
    64;5941116315313 -50 27023090542182401;134620825276433 -51 27023090542182400;751680582173\
    5 -51 27023090418483200;-39458382875135 -51 27023090418454528;-23233687528701 -51 27023090\
    418450944;-12244558273813 -50 27023090418450496;673671349383 -46 27023090418450433;-259027\
    52991381 -50 27023090418450432;32817786847639 -51 27023090414288896;-3110644045463 -50 270\
    23090414260224;3433597679401 -49 27023090414256640;4446748490881 -51 27023090414256192;121\
    88612240389 -51 27023090414256129;27843449104417 -50 27023090414256128;-24212715009645 -5\
    1 27023090410094592;1770434128505 -48 27023090410065920;18271997882595 -50 270230904100623\
    36;-35183513201267 -51 27023090410061888;2235882918443 -50 27023090410061825;-340818795618\
    59 -50 27023090410061824;-14823534046221 -51 27023090407997440;11212670604089 -51 27023090\
    407968768;9497095523681 -49 27023090407965184;1143398833177 -51 27023090407964736;44979147\
    34125 -51 27023090407964673;14130998267005 -49 27023090407964672;-41575947599 -48 27023090\
    403803136;6379671548049 -51 27023090403774464;10773705059999 -51 27023090403770880;-257616\
    877887 -51 27023090403770432;-11230203308339 -51 27023090403770369;6557856669081 -51 27023\
    090403770368;-763263694763 -51 27023090351374336;-686521869303 -50 27023090351345664;-1854\
    3198854683 -51 27023090351342080;-7991668034965 -51 27023090351341632;-8348293458909 -51 2\
    7023090351341569;-135244271717 -46 27023090351341568;-92417509995 -47 27023090347180032;-3\
    56330692023 -51 27023090347151360;-10207737982975 -51 27023090347147776;7573590767851 -51 \
    27023090347147328;-5271303541147 -50 27023090347147265;2189589588169 -49 27023090347147264\
    \x3b10493963149505 -51 27023090342985728;1268695355363 -50 27023090342957056;4731871296537\
    7 -51 27023090342953472;4874352507953 -51 27023090342953024;1719748275553 -50 270230903429\
    52961;5493572217303 -50 27023090342952960;-6593985324233 -50 27023090340888576;-1917078826\
    3133 -51 27023090340859904;-18503231126593 -51 27023090340856320;18750617997363 -49 270230\
    90340855872;-672411538957 -49 27023090340855809;-89847059301321 -51 27023090340855808;3785\
    7349935545 -51 27023090336694272;-255583786425 -48 27023090336665600;-13446573890653 -51 2\
    7023090336662016;4730985345505 -49 27023090336661568;230693445229 -47 27023090336661505;-5\
    430767925223 -50 27023090336661504;-25036649200487 -51 27023090334597120;-9765392684915 -5\
    1 27023090334568448;-4398935622213 -50 27023090334564864;-13092337119661 -51 2702309033456\
    4416;3592818643525 -50 27023090334564353;20112553425301 -50 27023090334564352;-10484385385\
    799 -51 27023090284265472;-9319829412645 -51 27023090284236800;16514319678037 -51 27023090\
    284233216;-10213229291579 -50 27023090284232768;-1829947809587 -51 27023090284232705;-7791\
    9110841155 -51 27023090284232704;-21026200779829 -51 27023090280071168;5503010981035 -50 2\
    7023090280042496;-4916501806525 -51 27023090280038912;1113573079729 -50 27023090280038464;\
    -942085933115 -50 27023090280038401;-38313007302139 -50 27023090280038400;-12151318982539 \
    -50 27023090275876864;2493464017999 -50 27023090275848192;-5429988987237 -50 2702309027584\
    4608;-26056983275027 -50 27023090275844160;-6398951251829 -50 27023090275844097;-723006289\
    95603 -51 27023090275844096;-1792261822225 -50 27023090273779712;20009943902699 -50 270230\
    90273751040;-19281669047585 -51 27023090273747456;2698837020791 -50 27023090273747008;1146\
    8198748165 -51 27023090273746945;63021087040231 -51 27023090273746944;-6732343891559 -51 2\
    7023090269585408;3436537771733 -51 27023090269556736;-953260430983 -49 27023090269553152;1\
    2260531567583 -50 27023090269552704;-9215321723395 -50 27023090269552641;-97522055729493 -\
    51 27023090269552640;-3415728052761 -50 27023090267488256;5517320338963 -51 27023090267459\
    584;-44536389666471 -51 27023090267456000;452636990369 -49 27023090267455552;-194990515351\
    95 -51 27023090267455489;4425935241647 -48 27023090267455488"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-1392173333521 -50 2702309026\
    5391104;10074140904857 -51 27023090265362432;13538090111557 -51 27023090265358848;31277538\
    65041 -50 27023090265358400;9209817268647 -51 27023090265358337;33079475369431 -49 2702309\
    0265358336;2169736748907 -48 27022145720713216;119426523457 -51 27022145720684544;21359492\
    285143 -51 27022145720680512;-15570140666201 -50 27022145720680456;-2948625960391 -49 2702\
    2145720680449;27582554238485 -51 27022145720680448;4037540607125 -49 27022145718616064;115\
    6340369169 -48 27022145718587392;-1549953966167 -51 27022145718583808;8651612090933 -50 27\
    022145718583304;18439071540447 -51 27022145718583297;1454266360153 -49 27022145718583296;3\
    872508540301 -50 27022145651507200;-4500388816765 -49 27022145651478528;-61794381768971 -5\
    1 27022145651474944;194035303137 -46 27022145651474440;-3914385515393 -51 2702214565147443\
    3;-237987119680237 -51 27022145651474432;-24920750298697 -51 27022145649410048;29016414676\
    3 -47 27022145649381376;26072332662833 -50 27022145649377288;13811582737917 -51 2702214564\
    9377281;38892881971169 -50 27022145649377280;68789254676487 -51 27022145452277760;31742531\
    01283 -50 27022145452249088;-1804879252169 -51 27022145452245504;-46536557084509 -51 27022\
    145452245056;1934127535103 -51 27022145452245000;5990029074673 -48 27022145452244993;32275\
    805063039 -50 27022145452244992;2861598039043 -51 27022145450180608;-1928304099273 -50 270\
    22145450151936;-2114255346761 -49 27022145450148352;-54915787379265 -51 27022145450147848;\
    -20218057398059 -51 27022145450147841;-14044512899283 -48 27022145450147840;-1270990963938\
    9 -49 27022145448083456;15682202400693 -51 27022145448054784;13632579321475 -50 2702214544\
    8051200;34865203028909 -51 27022145448050696;-5281236334347 -51 27022145448050689"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.rows.drop 3034).take 273) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice006.rows).drop
        474).take 273 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.two 474 273 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice005.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice006.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice007.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 6149).take 269) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice012.rows.drop 5).take
        269 := by
  have h := PrefixCheck326337.one 5 269 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice012.prefixPageLength (by
      decide)
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 542
    (certificateNumeral% "144046336285893930510098167540838252549225358144876532456633608251366\
    9350313011639364133623398005896492311021267966433097950819842736350112824976415494400192\
    0886746509583718710013051245516518709401625520448654905824771501370178169876218448378642\
    491065745665584426026912536653647562603569788774037444625665")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.rows.drop 3034).take 273)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 6149).take 269)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice018



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "88810871478241 -51 27022145448050688;\
    -2940020035491 -50 27022145443889152;-8342704319001 -51 27022145443860480;5979525902871 -5\
    1 27022145443856448;-32361195075047 -51 27022145443856392;-22919680098713 -51 270221454438\
    56385;-3404822510497 -47 27022145443856384;-1276300939419 -50 27022145441792000;1031435557\
    5537 -51 27022145441763328;-4389451563227 -50 27022145441759744;2461247156777 -48 27022145\
    441759240;13793182501577 -51 27022145441759233;51656306026537 -50 27022145441759232;121991\
    91553207 -51 27022145383071744;-17458974680075 -51 27022145383043072;-10383613928507 -50 2\
    7022145383039488;51946175703035 -51 27022145383038984;8657765645235 -51 27022145383038977;\
    17475155304887 -50 27022145383038976;-4396283095127 -50 27022145380974592;-14164701121851 \
    -51 27022145380945920;1255381638479 -50 27022145380941832;7687665636707 -51 27022145380941\
    825;-57043005203483 -51 27022145380941824;-18415668549815 -51 27022145374683136;-343185900\
    389 -49 27022145374654464;38343033866333 -51 27022145374650880;-176061062711 -51 270221453\
    74650376;25602476569955 -51 27022145374650369;18067631339953 -50 27022145374650368;-120602\
    465777 -45 27022145372585984;-1711332382845 -50 27022145372557312;2787221118829 -51 270221\
    45372553224;-1968132443223 -50 27022145372553217;1868390894981 -51 27022145372553216;-6742\
    93270399 -50 27022128475803648;-11010668124823 -51 27022128475799616;892825064079 -48 2702\
    2128475799553;-5858054612983 -50 27022128475799552;-221276039095 -50 27022128469540864;452\
    4547976499 -50 27022128469512192;-442882371251 -46 27022128469508160;-804610071645 -51 270\
    22128469508097;-21471393033931 -51 27022128469508096;29128174251675 -50 27022128274505728;\
    25144753181665 -51 27022128274477056;6147934679803 -49 27022128274473472;6231431278857 -5\
    1 27022128274473024;2433881445471 -49 27022128274472968;-3226748337073 -50 270221282744729\
    61;-24060931890967 -51 27022128274472960;16316441607839 -50 27022128272379904;-1436783141\
    3 -50 27022128272375872;-7569060210695 -51 27022128272375809;-15081506217433 -51 270221282\
    72375808;8663229536641 -51 27022128270282752;-12755705905387 -51 27022128270279168;-661257\
    794815 -49 27022128270278720;-2677452144233 -50 27022128270278657;3892962707269 -48 270221\
    28270278656;1409491622165 -50 27022128268214272;40681598835647 -51 27022128268185600;12678\
    96256373 -50 27022128268182016;-8038911611799 -49 27022128268181568;3598089478449 -49 2702\
    2128268181512;40566463553 -46 27022128268181505;-32837283627665 -50 27022128268181504;-106\
    88190689011 -51 27022128264019968;-3175088532577 -51 27022128263991296;880607718411 -47 27\
    022128263987264;9886019164169 -51 27022128263987208;-2446757955865 -49 27022128263987201;-\
    6394177816181 -47 27022128263987200;-1928462913453 -51 27022128261922816;-1584674463407 -5\
    0 27022128261894144;-21258680765231 -51 27022128261890560;-29745890377557 -50 270221282618\
    90112;9398858754245 -51 27022128261890056;-1758678296465 -50 27022128261890049;24310625996\
    815 -50 27022128261890048;-5586501262699 -49 27022128201105408;-7094149470567 -49 27022128\
    201076736;4638503137135 -49 27022128201072704;12332731838411 -51 27022128201072648;-253800\
    1784277 -49 27022128201072641;25319340351937 -51 27022128201072640;-2854554534849 -49 2702\
    2128194813952;4500761843525 -49 27022128194785280;10252708217569 -51 27022128194781696;114\
    56278386509 -51 27022128194781248;-3323126126071 -51 27022128194781192;-14155891718675 -5\
    1 27022128194781185;373471766965 -51 27022128194781184;7272948512507 -50 27022128192688128\
    \x3b243666564001 -51 27022128192684096;-43883364215 -51 27022128192684033;-2346836611205 -\
    49 27022128192684032;-1033367461457 -50 27021870842806272;-23658872548625 -51 270218708427\
    77600;8554147599471 -50 27021870842773568;-5561011473571 -51 27021870842773505;-3666888994\
    2723 -51 27021870842773504;-4067429706463 -49 27021870840709120;22423196401327 -51 2702187\
    0840680448;-8504986462447 -51 27021870840676864;-9426198438103 -51 27021870840676416;76886\
    79549319 -51 27021870840676353;-111529276921 -51 27021870840676352;7901698526941 -50 27021\
    870706491392;-28143502356155 -51 27021870706462720;1169320244417 -51 27021870706459136;680\
    8484511267 -49 27021870706458688;-5302608124507 -50 27021870706458632;-668443138917 -48 27\
    021870706458625;55809964935219 -50 27021870706458624;-10872671867321 -51 27021870704394240\
    \x3b-14978621177 -45 27021870704365568;-23923376063767 -51 27021870704361536;-402557976754\
    3 -50 27021870704361473;-4656220918297 -51 27021870704361472;2200982866705 -49 27021870702\
    297088;-4864482110739 -50 27021870702268416;-12640973698323 -50 27021870702264384;13044527\
    9535 -46 27021870702264328;16312919891449 -50 27021870702264320;34905823847939 -51 2702187\
    0574370816;26660527659787 -51 27021870574342144;79982527153023 -51 27021870574338560;49896\
    99006685 -49 27021870574338112;3925788421991 -48 27021870574338049;12255993082187 -49 2702\
    1870574338048;-307340101523 -45 27021870572273664;-29073971867589 -51 27021870572244992;-3\
    659127030319 -48 27021870572241408;-6495281714093 -50 27021870572240960;-22209535986237 -5\
    1 27021870572240897;-15710837532519 -51 27021870572240896;42375530038997 -51 2702187056807\
    9360;31604917566829 -51 27021870568050688;2775110639229 -51 27021870568047104;-31118906771\
    115 -51 27021870568046656;1946817080033 -49 27021870568046600;742913003939 -51 27021870568\
    046593;-9990883917901 -47 27021870568046592;72411805109 -50 27021870565982208;-17359513562\
    79 -48 27021870565953536;2070564922091 -50 27021870565949504;-19115032079095 -51 270218705\
    65949441;-242527187204199 -51 27021870565949440;-58252653237 -51 27021870563885056;2148109\
    833789 -48 27021870563856384;1661611929789 -51 27021870563852800;-8578230863931 -50 270218\
    70563852352;12645294132727 -50 27021870563852289;212914934902483 -51 27021870563852288;179\
    2470729955 -51 27021870505164800;-1020071540067 -51 27021870505136128;5811907603845 -49 27\
    021870505132544;-4738792989579 -50 27021870505132096;5926999770071 -51 27021870505132033;-\
    5824926484145 -50 27021870505132032;2944530971343 -50 27021870500970496;5919376527943 -51 \
    27021870500941824;-27932338064229 -50 27021870500937792;-3527255661101 -51 270218705009377\
    36;-153939393575 -47 27021870500937729;22665801446793 -51 27021870500937728;-169830503505\
    5 -47 27021870496776192;11888354039761 -51 27021870496747520;24730912499209 -51 2702187049\
    6743936;-18427577816645 -51 27021870496743488;11138450540437 -50 27021870496743425;-380703\
    08522103 -51 27021870496743424;-1052387891879 -51 27021870494679040;820973004479 -51 27021\
    870494650368;-2107428092255 -51 27021870494646336;646038286821 -51 27021870494646273;18065\
    6216451 -49 27021870494646272;-5097034680535 -51 22518133707251712;-9940904938551 -50 2251\
    8133707248128;-12322500712729 -51 22518133707247624;-1955108000907 -49 22518133707247617;-\
    2255398505005 -49 22518133707247616;-13167471966443 -51 22518133707244544;-6184371696249 -\
    51 22518133707244040;521184368773 -51 22518133707244033;-7255081340893 -49 225181337072440\
    32;-773501046597 -51 22518133707243592;160515305845 -48 22518133707243536;2381958262995 -5\
    1 22518133707243529;10336456280597 -49 22518133707243528;-77047194124035 -51 2251813370724\
    3521;-3416805486217 -50 22518133707243520;39607603396273 -51 22518133705154560;13244621889\
    699 -51 22518133705150976;185919664955 -49 22518133705150528;25965564597511 -51 2251813370\
    5150472;-387692874739 -51 22518133705150465;12368144913833 -50 22518133705150464;929856427\
    9067 -49 22518133705147392;-1208264325465 -51 22518133705146944;-18152303551147 -51 225181\
    33705146888;13833624498977 -51 22518133705146881;600035208031 -48 22518133705146880;470857\
    42334011 -52 22518133705146496;11100571404603 -51 22518133705146440;-18909389469149 -51 22\
    518133705146433;10233992651567 -50 22518133705146432;51692567180119 -52 22518133705146384;\
    -3128800174969 -51 22518133705146377;43696917200873 -51 22518133705146376;19160392115711 -\
    50 22518133705146369;1733910861909 -45 22518133705146368;-9105247143071 -51 22518133638045\
    696;-2436487288611 -49 22518133638042112;511405412529 -51 22518133638041664;7815770331697 \
    -50 22518133638041608;-9651372940477 -50 22518133638041601;1316577389019 -47 2251813363804\
    1600;1646583308215 -51 22518133638038528;-9016540719639 -50 22518133638038080;783741039648\
    3 -50 22518133638038024;-6435611499029 -51 22518133638038017;-18694583405283 -51 225181336\
    38038016;-3336488011029 -49 22518133638037632;-9133616564861 -50 22518133638037576;2134721\
    8734237 -51 22518133638037569;-6182822432571 -48 22518133638037568;-236473752693 -45 22518\
    133638037520;11686261031685 -51 22518133638037513;-64437149671805 -51 22518133638037512;-2\
    98374639167 -49 22518133638037505;-70670776365075 -51 22518133638037504;29438528879399 -5\
    2 22518133635948544;-8979639211509 -51 22518133635944960;-16443829612229 -51 2251813363594\
    4456;758161000687 -50 22518133635944449;-6372977679171 -50 22518133635944448;3446131439891\
    1 -52 22518133635941376;3530102381527 -51 22518133635940872;5283748150457 -50 225181336359\
    40865;10173366199839 -51 22518133635940864;-2783437282699 -50 22518133635940424;5399069904\
    0749 -52 22518133635940368;9491519836091 -51 22518133635940361;3723726568189 -48 225181336\
    35940360;16695115873871 -51 22518133635940353;184079739601089 -52 22518133635940352;-21819\
    367656441 -51 22518133505925120;-4549551341583 -50 22518133505921536;7605825505823 -51 225\
    18133505921088;-44565107489 -51 22518133505921032;-9193114280021 -51 22518133505921025;612\
    7009031349 -48 22518133505921024;-496305008599 -46 22518133505917952;28071127346893 -51 22\
    518133505917504;-10686503556979 -49 22518133505917448;-1029031285807 -51 22518133505917441\
    \x3b74817643976427 -51 22518133505917440;-3955365545349 -49 22518133505917056;-20508260971\
    7 -49 22518133505917000;-14015671941129 -51 22518133505916993;42687058019193 -51 225181335\
    05916992;-5665259106955 -51 22518133505916944;-2481996399185 -48 22518133505916937;3339223\
    234927 -50 22518133505916936;69659454737723 -51 22518133505916929;-31032907914821 -50 2251\
    8133505916928;5240069372741 -51 22518133503827968;32563414895847 -51 22518133503824384;263\
    9480729535 -51 22518133503823936;-33870194065357 -51 22518133503823880;28269109128053 -51 \
    22518133503823873;-34807534684111 -51 22518133503823872;1760404816985 -50 2251813350382080\
    0;-4064523142685 -51 22518133503820352;-3753765123579 -51 22518133503820296;426402540377 -\
    48 22518133503820289;-252494818421 -43 22518133503820288;-5430759316307 -51 22518133503819\
    904;9503595655107 -49 22518133503819848;4213837381379 -51 22518133503819841;-4882806185425\
    5 -51 22518133503819840;-13159620296589 -51 22518133503819792;2438547232401 -48 2251813350\
    3819785;-1987878737581 -46 22518133503819784;-32838960786359 -51 22518133503819777;-375422\
    92786381 -50 22518133503819776;3334462227261 -51 22518133501730816;-828279492641 -50 22518\
    133501727232;-7005134017761 -51 22518133501726784;629160322391 -49 22518133501726728;-1516\
    715971107 -49 22518133501726721;-59034478847949 -51 22518133501726720;389559359807 -47 225\
    18133501723648;4257509246351 -51 22518133501723200;-3573854339739 -48 22518133501723144;-1\
    0173509989405 -51 22518133501723137;33895853569629 -51 22518133501723136;9731039960959 -5\
    1 22518133501722752;-118149828789 -44 22518133501722696;606602084515 -51 22518133501722689\
    \x3b55714906857509 -51 22518133501722688;6933865580473 -50 22518133501722640;-107150562320\
    91 -51 22518133501722633;15197417129965 -51 22518133501722632;-35637660901007 -51 22518133\
    501722625;-25375893794051 -50 22518133501722624;-3754433661171 -50 22518133499633664;-7640\
    644316083 -50 22518133499630080;7001235973585 -50 22518133499629576;-16957834340191 -50 22\
    518133499629569;-16833888999839 -50 22518133499629568;-10080425677575 -51 2251813349962649\
    6;-12738873915739 -51 22518133499625992;-4296092357823 -48 22518133499625985;-901659438013\
    3 -51 22518133499625984;-3303947590189 -50 22518133499625544;-5045180294319 -51 2251813349\
    9625488;-1341880731455 -51 22518133499625481;11474062300447 -49 22518133499625480;-6386244\
    471957 -51 22518133499625473;-110253901396555 -51 22518133499625472;90412681309503 -52 225\
    18133497536512;6087661422241 -51 22518133497532928;-15276613920129 -51 22518133497532480;-\
    6605302375133 -50 22518133497532424;1398999608319 -48 22518133497532417;7622359706223 -51 \
    22518133497532416;70351767348689 -52 22518133497529344;-13226135529 -46 22518133497528896;\
    14986090424131 -51 22518133497528840;18338772681195 -50 22518133497528833;-22572380910383 \
    -51 22518133497528832;7689413109837 -50 22518133497528448;-4265591036811 -50 2251813349752\
    8392;-3217040611965 -51 22518133497528385;-8189824383007 -51 22518133497528384;91664456337\
    63 -50 22518133497528336;1516755202645 -48 22518133497528329;-883769812343 -48 22518133497\
    528328;22925451170587 -51 22518133497528321;445760531070745 -52 22518133497528320;-3715300\
    256965 -50 22518133436719104;-3812309295085 -51 22518133436715520;3931763050801 -51 225181\
    33436715072;-8562951089541 -51 22518133436715016;-16208947321423 -51 22518133436715009;749\
    2631400523 -50 22518133436715008;-1966818880709 -49 22518133436711936;-18184037707589 -51 \
    22518133436711488;23056677156973 -51 22518133436711432;-5154723396845 -50 2251813343671142\
    5;47843689761531 -51 22518133436711424;-8118627718049 -51 22518133436711040;-874084457643 \
    -47 22518133436710984;-6407865292565 -50 22518133436710977;-27972555819335 -50 22518133436\
    710976;-7589991343691 -51 22518133436710928;-804031402953 -51 22518133436710921;1630867899\
    991 -51 22518133436710920;10002155568817 -51 22518133436710913;-3289431971581 -48 22518133\
    436710912;-72250934631 -49 22518133434621952;-261424522427 -46 22518133434618368;-85022695\
    3403 -49 22518133434617864;-438334785555 -49 22518133434617857;2231469013791 -51 225181334\
    34617856;5490689381795 -50 22518133434614784;-14992418334653 -51 22518133434614280;-907280\
    9075871 -51 22518133434614273;26842305858069 -51 22518133434614272;8877313774899 -51 22518\
    133434613832;-4479723994749 -51 22518133434613776;-9226774749571 -51 22518133434613769;205\
    83627773091 -51 22518133434613768;-14022840720919 -51 22518133434613761;-39156890912103 -5\
    1 22518133434613760;-11043597550709 -50 22518133430427648;-3572323478059 -49 2251813343042\
    4064;-16666691921655 -51 22518133430423616;-753854429585 -50 22518133430423560;30408056317\
    577 -51 22518133430423553;8755857443407 -51 22518133430423552;2220823253515 -50 2251813343\
    0420480;18161669791167 -51 22518133430420032;-7156154486473 -50 22518133430419976;41462885\
    66123 -51 22518133430419969;-64095486810091 -51 22518133430419968;2107941354475 -51 225181\
    33430419584;2111104480061 -51 22518133430419528;7656090541227 -51 22518133430419521;322592\
    52870649 -51 22518133430419520;893164580335 -49 22518133430419472;508819513411 -49 2251813\
    3430419465;-7590452830941 -51 22518133430419464;-12315356323213 -50 22518133430419457;2666\
    0821583095 -50 22518133430419456;22563833317503 -51 22518133428330496;6367658923963 -51 22\
    518133428326912;9082345212057 -51 22518133428326408;-12276227608773 -51 22518133428326401;\
    -462894890571 -47 22518133428326400;31809331349629 -52 22518133428323328;-2176039030805 -5\
    1 22518133428322824;-195035902639 -49 22518133428322817;-8055950035109 -50 225181334283228\
    16;-1568681543153 -50 22518133428322376;9785702973073 -50 22518133428322320;-122650770632\
    7 -51 22518133428322313;-2248562330349 -48 22518133428322312;-68697752795 -51 225181334283\
    22305;45974270055151 -51 22518133428322304"
theorem prefixPageLength : rows.length = 413 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.rows.drop 3307).take 342) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice006.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice007.rows).drop
        235).take 342 := by
  have h := PrefixCheck326337.two 235 342 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice006.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice007.prefixPageLength
      (by decide)
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 6418).take 71) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice012.rows.drop
        274).take 71 := by
  have h := PrefixCheck326337.one 274 71 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice012.prefixPageLength (by
      decide)
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 413
    (certificateNumeral% "229422371990267604395617307002176278086685141640184337665231528471763\
    8107591664125455565922121070568164153509415854116339719360160432140111824950290530164859\
    1330965710106655061075662878367332439568614270951965376002369069454030248604712059160507\
    52")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.rows.drop 3307).take 342)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 6418).take 71)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge03Part0007Slice000.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge03Part0007Slice000.prefixPageLength

theorem checked : ReplayPlan326337.merge 512 0
    [] (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.take 512) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2724821315069 -51 114670860;-60294177\
    76151 -51 114670800;10786426499 -41 114670799;7885838263111 -49 114670797;-1060754244541 -\
    49 114670796;534501702105 -51 114670768;-12224016002869 -51 114670767;559231962685 -47 114\
    670765;-30066814149867 -51 114670764;-9506233294393 -51 114670762;154598065773 -51 1146707\
    60;707859603497 -48 114670758;11930715180751 -50 114670757;-4193600119571 -50 114670704;-3\
    830098122353 -50 114670703;-5315888496799 -51 114670701;-15140406718411 -50 114670700;-405\
    6171113285 -50 114670698;-16463257533859 -51 114670696;436206224097 -50 114670694;20825690\
    98021 -50 114670693;3649883712353 -51 114670691;161236443785 -50 114670672;2986916574701 -\
    50 114670671;8134179415791 -51 114670669;6062120364491 -51 114670668;5444036922319 -51 114\
    670666;5304948511093 -49 114670664;-13069164359973 -51 114670662;-557784329987 -48 1146706\
    61;26669718800085 -51 114670659;708674510201 -49 114670658;-16125822499241 -51 114670640;-\
    19592750228727 -51 114670639;493642071543 -51 114670637;-3437775644469 -48 114670636;-2525\
    784668161 -51 114670634;-2198468346981 -50 114670632;26725719618343 -51 114670630;61904243\
    76273 -50 114670629;-2705658206299 -49 114670627;9348676612269 -50 114670626;-359362998771\
    7 -50 114670625;-16012650582525 -51 114670608;1119521933155 -51 114670607;6426518690863 -5\
    0 114670605;-1537216388235 -51 114670604;5131699240701 -50 114670597;1547622279511 -50 114\
    670595;-5726608008059 -51 114670594;1314620141605 -48 114670593;-1189453605933 -51 1146699\
    04;-3364628904245 -50 114669840;-5835238287645 -51 114669839;-2486679522191 -51 114669834;\
    210902827801 -46 114669832;4583335249513 -49 114669744;937002302797 -51 114669743;-3577615\
    859387 -49 114669741;10470570111925 -51 114669738;8651346623605 -49 114669736;106634394210\
    87 -51 114669733;1181858580569 -51 114669680;-333434496565 -51 114669679;9869378654641 -5\
    1 114669677;19498564366911 -51 114669676;6984052886969 -50 114669674;-13347795965837 -51 1\
    14669672;-6534052253171 -51 114669669;-4713311901695 -51 114669667;10227832619659 -51 1146\
    69648;-6021944901557 -50 114669647;-19057021841577 -51 114669645;-731539854975 -47 1146696\
    44;8851043252861 -51 114669642;14593253006413 -51 114669640;-13749339617369 -51 114669638;\
    -6678770552981 -50 114669637;-450167060861 -50 114669635;1534216204951 -51 114669634;42118\
    95934935 -51 114669610;-514274408335 -50 114669608;2959255649713 -48 114669605;54026668198\
    43 -49 114669603;-4784532777077 -51 114669602;2231872213635 -50 114669601;72865099101 -50 \
    114293932;2014716100787 -49 114293926;-7544033618123 -51 114293925;-6767684748961 -51 1142\
    93807;6799640109917 -51 114293804;-7873501149059 -51 114293800;21529617326711 -51 11429379\
    9;-760231057887 -49 114293798;43094724876767 -51 114293797;-17937303005327 -51 114293795;1\
    2874678933615 -51 114293794;-9880931003709 -51 114293793;9245220251583 -51 114293765;19836\
    911601393 -51 114293761;-10118554782253 -50 114292908;346320092961 -51 114292902;-30695636\
    63563 -51 114292901;16429316535329 -51 114292783;21636227750611 -51 114292780;809160165894\
    7 -51 114292776;-2263863352279 -49 114292775;-1251454122021 -50 114292774;93244742509 -48 \
    114292773;-5046379030271 -51 114292771;-1269255591685 -51 114292770;13863216844211 -51 114\
    292769;-583193180271 -46 114277776;3414996977667 -51 114277775;2763299252747 -48 114277773\
    \x3b-139923217375 -51 114277772;-1303363198025 -51 114277645;998637405383 -48 114277644;77\
    51908812939 -49 114277584;11332423848289 -51 114277583;-10386384720631 -49 114277581;89776\
    68706941 -51 114277580;-52924743325 -51 114277549;-1001023408955 -51 114277548;-6628882317\
    21 -51 114277544;-24674118661561 -51 114277542;91633820431 -46 114277541;-7581050030263 -5\
    0 114277485;-27560429967629 -51 114277484;5608951142399 -50 114277480;-1855705491991 -48 1\
    14277478;-5234039242389 -50 114277477;1944773674223 -49 114277475;-5045831623633 -49 11427\
    7424;2390129720063 -48 114277423;-4655365621853 -51 114277421;22324926802447 -51 114277420\
    \x3b-5544774066239 -50 114277416;23726770385223 -51 114277415;-2070642096399 -49 114277414\
    \x3b-2703021213639 -48 114277413;15754915366495 -51 114277411;1398411808565 -51 114277410;\
    128137522985 -51 114277409;6929203401073 -50 114277389;15697661539203 -50 114277388;-53323\
    94767023 -50 114277381;3526900027865 -51 114277379;-6401467255847 -51 114277377;-566889123\
    0467 -51 114276752;12170516815949 -51 114276751;3351938443409 -48 114276749;219651274937 -\
    46 114276748;1533479378121 -51 114276621;20558706099343 -51 114276620;-1157039994619 -50 1\
    14276560;-1462653862045 -50 114276559;-3914104202519 -49 114276557;270135637485 -50 114276\
    556;-6890550213921 -51 114276525;10456357497089 -50 114276524;-1870347280951 -50 114276520\
    \x3b-4672897312683 -51 114276518;-3054353440093 -50 114276517;-10718371997365 -50 11427646\
    1;3125396755717 -50 114276460;-3796324808695 -50 114276456;-10338136337817 -51 114276454;-\
    21696643470505 -51 114276453;-9851611172109 -51 114276451;1766761770861 -48 114276400;2245\
    281375343 -51 114276399;146107449991 -49 114276397;19382132034879 -51 114276396;-103930138\
    07239 -51 114276392;-9175204769825 -51 114276391;3921006730533 -50 114276390;-525967166355\
    1 -50 114276389;-1802405449151 -50 114276387;-322064130415 -48 114276386;11429775896091 -5\
    1 114276385;-17296405160823 -51 62585999;-4416767394395 -51 62585994;-25408484833779 -51 6\
    2585993;-5349063636447 -51 62585991;7659055104133 -50 62585989;-2027019255539 -50 62585988\
    \x3b296301576875 -46 62585967;4933012113065 -51 62585961;-28236259634845 -51 62585959;-482\
    03202201909 -51 62585956;1439377588421 -48 62585955;756786752637 -48 62585924;-20171287667\
    781 -51 62585923;-5285547722369 -48 62585871;2189681105459 -51 62585869;14423228341319 -5\
    1 62585867;2363993206951 -50 62585865;-391545878249 -50 62585863;-18465539861683 -51 62585\
    860;8804709229305 -51 62585859;9910451720561 -51 62585858;7915432983289 -51 62585857;12475\
    70053465 -48 62585856;7876619141831 -51 62584239;2399823367351 -50 62584111;126015303195 -\
    44 62584110;-290955579915 -47 62584109;-3733702147711 -51 62584106;8480924506847 -50 62584\
    105;1378787586013 -49 62584045;1011151441123 -50 62584041;2767826216571 -51 62583951;16524\
    393913363 -51 62583950;-7503918671557 -49 62583949;-3259714674853 -51 62583946;-2980316729\
    799 -49 62583945;-1426612406723 -50 62583943;-2798534558097 -49 62583941;-5663026761619 -4\
    9 62583940;8071505745837 -50 62583919;-8113557639329 -51 62583917;12090775141469 -51 62583\
    913;-6733558625619 -51 62583911;-2360334370747 -49 62583908;-1551167115281 -50 62583907;-1\
    1372435958669 -50 62583885;-8384129346615 -51 62583881;-13004443957157 -50 62583876;-28452\
    96950719 -49 62583875;-1603235392907 -51 62583823;-7844461749257 -51 62583821;433105077770\
    3 -50 62583817;-10133637211117 -51 62583815;-2998391640743 -51 62583812;8639340308539 -51 \
    62583811;-718106030491 -49 62583810;232147366359 -50 62583808;9176394132411 -50 62581903;2\
    0447644963973 -51 62581898;947867846519 -47 62581897;111277745855 -47 62581895;-1638645635\
    181 -48 62581893;-3502943111161 -50 62581892;-1005242981031 -47 62581871;9878641281603 -5\
    0 62581865;2344249907701 -49 62581863;1018570379685 -47 62581860;-8279890848147 -50 625818\
    59;3284377492149 -50 62581775;-2502111011395 -49 62581773;-5337826238407 -50 62581771;3067\
    1793915003 -51 62581769;-2604832839077 -49 62581767;7429396005735 -51 62581764;85867295844\
    1 -47 62581763;-2935860127537 -51 62581761;-624026605361 -50 62581760;-53861333435379 -51 \
    62580143;968497478975 -50 62580015;1003634113879 -48 62580014;-13218294904235 -51 62580013\
    \x3b-5705122950377 -49 62580010;-10335198591985 -51 62580009;-10580406542569 -50 62579949;\
    -27704132121125 -51 62579945;-3527805625987 -47 62579855;-14963190251597 -50 62579854;-219\
    606958723 -51 62579853;-274555494265 -51 62579850;12984830326719 -50 62579849;261174126712\
    3 -51 62579847;-3134192425821 -50 62579845;2973764381065 -50 62579844;-38489149085175 -51 \
    62579823;-6138531749261 -50 62579821;7879855916549 -50 62579817;3028311025597 -50 62579815\
    \x3b-43030307740811 -51 62579812;-10825735974313 -51 62579811;621706185145 -51 62579727;-2\
    711645331901 -49 62579725;14384374928201 -51 62579721;2549292180815 -50 62579719;-24613314\
    64639 -49 62579716;-7079125010333 -50 62579715;-932034268829 -51 62579712;-9207961425037 -\
    51 60488847;7009461670125 -50 60488846;1882730778723 -50 60488845;-4416767394395 -51 60488\
    842;-8555167085113 -51 60488841;-15941479267717 -51 60488839;26440962055831 -51 60488837;6\
    89468823659 -49 60488836;-5390560829905 -51 60488815;-12795211733105 -50 60488813;22881993\
    267 -44 60488809;11728928861939 -50 60488807;-47699040846245 -51 60488804;-3109444183601 -\
    49 60488803;9007290845923 -49 60488772;-13841515510035 -51 60488771;-829887068669 -47 6048\
    8751;8625393505639 -50 60488749;-154188035935 -49 60488745;-14851478482499 -51 60488743;25\
    25359065263 -49 60488740;717935748119 -49 60488739;-4814829231611 -51 60488738;13625850496\
    89 -48 60488737;-11521733214647 -50 60488719;3286579897941 -50 60488717;-8911800214101 -5\
    0 60488713;1437210730771 -50 60488711;-4636370567761 -51 60488708;5770086563173 -50 604887\
    07;13045555428545 -51 60488706;-8366451818577 -51 60488705;1213932862343 -47 60488704;3235\
    76410633 -47 60488111;-849612481365 -49 60488110;-6762509042843 -51 60488109;684113286043 \
    -46 60487983;21472974616663 -51 60487982;2763092196175 -49 60487981;-425633125953 -48 6048\
    7823;5443418627659 -51 60487822;-16647609086019 -51 60487821;1548418032023 -51 60487818;81\
    67796735101 -50 60487817;960354366379 -49 60487813;-25852062917583 -51 60487812;1038501046\
    5547 -51 60487791;2369903565693 -49 60487789;2857725631635 -49 60487785;-13475412322677 -5\
    1 60487780;20039252369843 -51 60487779;-199410502893 -49 60487757;6155147612363 -50 604877\
    53;-4141290820603 -49 60487748;14607654463737 -51 60487747;189715295489 -48 60487727;-7156\
    20847303 -51 60487725;15469496634803 -51 60487721;-4047292780233 -49 60487716;276281657755\
    5 -50 60487715;5735502955763 -51 60487714;-2740126003919 -50 60487713;7876619141831 -51 60\
    487087;2399823367351 -50 60486959;126015303195 -44 60486958;-290955579915 -47 60486957;-37\
    33702147711 -51 60486954;8480924506847 -50 60486953;1378787586013 -49 60486893;10111514411\
    23 -50 60486889;2767826216571 -51 60486799;16524393913363 -51 60486798;-7503918671557 -49 \
    60486797;-3259714674853 -51 60486794;-2980316729799 -49 60486793;-1426612406723 -50 604867\
    91;-2798534558097 -49 60486789;-5663026761619 -49 60486788;8071505745837 -50 60486767;-811\
    3557639329 -51 60486765;12090775141469 -51 60486761;-6733558625619 -51 60486759;-236033437\
    0747 -49 60486756;-1551167115281 -50 60486755;-11372435958669 -50 60486733;-8384129346615 \
    -51 60486729;-13004443957157 -50 60486724;-2845296950719 -49 60486723;-1603235392907 -51 6\
    0486671;-7844461749257 -51 60486669;4331050777703 -50 60486665;-10133637211117 -51 6048666\
    3;-2998391640743 -51 60486660;8639340308539 -51 60486659;-718106030491 -49 60486658;232147\
    366359 -50 60486656;2063146538551 -51 60484751;19673227337105 -51 60484750;-272336779541 -\
    46 60484749;20447644963973 -51 60484746;315087914623 -47 60484745;-805661711049 -48 604847\
    43;-24491665846825 -51 60484741;-9809124728555 -50 60484740;-177165449903 -45 60484719;-46\
    86021139737 -51 60484717;-9053319005983 -50 60484713;-699500119247 -51 60484711;1607692940\
    9613 -50 60484708;-26029996213863 -51 60484707;9324205500483 -50 60484655;1501889499867 -5\
    1 60484653;-6599948630331 -51 60484649;1868704801979 -49 60484647;-3622685917283 -50 60484\
    644;3353365760659 -48 60484643;-14900806207023 -51 60484641;-8345809357753 -50 60484623;-5\
    354773106559 -50 60484621;39342055070095 -51 60484617;-319628389733 -47 60484615;157089143\
    94407 -51 60484612;25471702019533 -51 60484611;-15209744518779 -51 60484609;296418919657 -\
    48 60484608;12235386892917 -51 60484015;298171779751 -47 60484014;6608827546653 -51 604840\
    13;-3059203930151 -50 60483887;-9847491554025 -51 60483886;7795960536437 -49 60483885;-131\
    6744785507 -46 60483727;-6049136715171 -50 60483726;6255184781929 -51 60483725;-1962586770\
    6007 -50 60483722;10605396537179 -50 60483721;-35358984883687 -51 60483717;14714105369773 \
    -50 60483716;-18476157564445 -51 60483695;2457964350257 -50 60483693;-255111227599 -50 604\
    83689;-57550243177511 -51 60483684;-12913999846825 -51 60483683;10869790597639 -51 6048363\
    1;-836097657313 -47 60483629;421757083415 -50 60483625;2154298903841 -48 60483620;10955889\
    500481 -51 60483619;-1661581518917 -50 60483617;-53861333435379 -51 60482991;-272539475289\
    21 -50 60482703;-10948653796081 -50 60482702;-6718950931479 -50 60482701;-274555494265 -5\
    1 60482698;12984830326719 -50 60482697;-14544438326575 -50 60482693;-4387669829855 -51 604\
    82692;-38489149085175 -51 60482671;-8359469145915 -49 60482669;18371453100221 -51 60482665\
    \x3b3028311025597 -50 60482663;-4420902491371 -47 60482660;-10825735974313 -51 60482659;62\
    1706185145 -51 60482575;-2711645331901 -49 60482573;4539049069645 -51 60482564;-2264916414\
    759 -49 60482563;-932034268829 -51 60482560;-10959538806773 -51 60357711;-11357010280447 -\
    51 60357705;-5493352270923 -51 60357699;-5509236532525 -51 60357698;4862813426005 -49 6035\
    7647;7009461670125 -50 60357645;10470631544969 -51 60357641;5630623091891 -50 60357636;-37\
    907702608563 -51 60357634;11122851847565 -51 60357633;-33468197437 -46 60357632;-224009119\
    1623 -51 60349519;-825240283319 -50 60349513;-16259700773643 -51 60349506;28607894111113 -\
    51 60349455;19673227337105 -51 60349453;2502831381459 -49 60349449;-863481773431 -48 60349\
    444;13376276517517 -50 60349442;-11382500765377 -51 60349441;1200036641709 -50 60349440;-1\
    0129470869289 -51 50331055;5783115669 -46 50331053;5394045496991 -50 50330991;-20045166964\
    097 -50 50330989;-1909960286011 -51 50330988;16088812148551 -51 50330987;3211024914293 -4\
    9 50330799;-2130138220441 -50 50330797;28584903257521 -51 50330795;-4872554650967 -49 5033\
    0794;-1583156679429 -51 50330789;-2602640397437 -51 50330767;-21927184526355 -51 50330765;\
    -2114274129271 -49 50330763;-22467340084073 -51 50330762;-9187986937471 -51 50330761;19542\
    69197463 -49 50330757;-10978704628657 -51 50330756;-3303794549641 -48 50330703;-9362173119\
    51 -48 50330701;7022218478077 -50 50330700;-66352585323423 -51 50330699;-596750391143 -51 \
    50330698;-1097078677763 -49 50330697;1301214515763 -51 50330696;1753311730265 -51 50330695\
    \x3b22170332997777 -51 50330693;9527610641053 -51 50330692;21495226555185 -51 50330691;-31\
    68948786829 -50 50330690;11995911055027 -51 50330671;1386715824073 -50 50330669;-130140511\
    82191 -50 50330667;24947615726101 -51 50330666;14037064748173 -50 50330665;7583152968061 -\
    51 50330663"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 512).take 512) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice001.rows.drop 0).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.one 0 512
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice001.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice002.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice011.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 548
    (certificateNumeral% "119846208990821060515274323508315971825729255129502892364173600684767\
    6237042833661686061555213305885634258238169638950375808268967666014349585344079655540997\
    2313878052895158308339479838299224442204441104402608450520414108042429918871845029557158\
    6133532148066545433223610989794507419935508500808088772930786645")
    (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.take 36)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 512).take 512)
      = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "9976809902007 -51 50330662;7498534551\
    203 -51 50330661;11878265770547 -51 50330660;-1592797677009 -47 50330658;3746776497037 -5\
    1 50330657;-12886921829441 -51 50330639;11691769252609 -51 50330637;1351444535137 -49 5033\
    0635;588026304999 -50 50330629;-176610834475 -46 50330628;5807581366065 -50 50330626;88903\
    9754539 -48 50330625;-4052595848671 -50 50330031;-3569070265317 -50 50330029;115832117176\
    7 -49 50329967;-8945832091983 -51 50329965;957757899065 -48 50329964;4745029654529 -50 503\
    29963;-2839771152883 -51 50329775;1460303889707 -50 50329773;-4963490896373 -49 50329771;-\
    3051570963793 -51 50329770;-5408740144417 -50 50329765;-13181316373813 -51 50329743;735495\
    5971081 -51 50329741;-12646397086269 -50 50329739;-2159768912685 -50 50329738;513379116506\
    1 -49 50329737;4348106470445 -51 50329733;-5086581786705 -49 50329732;267043441981 -47 503\
    29679;1975351236619 -49 50329677;-4573855225115 -51 50329676;-19701939550321 -51 50329675;\
    3003929758593 -51 50329674;-10315866457067 -51 50329673;2529778648233 -50 50329672;-124733\
    29774611 -51 50329671;1983827634961 -51 50329669;-248523421531 -47 50329668;1540365895768\
    3 -51 50329667;-2321238407523 -51 50329666;5451884317391 -51 50329647;39612795909955 -51 5\
    0329645;13045268563951 -51 50329643;10659159116217 -51 50329642;29732153405067 -50 5032964\
    1;-1122682992955 -48 50329639;46214314849 -50 50329638;5675037991853 -51 50329637;-4946985\
    030661 -50 50329636;-6489834395109 -50 50329634;19498544697275 -51 50329633;336445037831 -\
    51 50265519;430325137359 -50 50265517;27339137880415 -51 50265455;13287140763587 -50 50265\
    453;-766996613387 -51 50265452;8333866948191 -51 50265451;-4183217836837 -50 50265423;1326\
    471790691 -50 50265421;-7083108598779 -50 50265419;-7053578941497 -50 50265391;17418643592\
    89 -48 50265389;14057880253197 -51 50265387;19127241050715 -51 50265327;-2510471008055 -5\
    1 50265325;-8387218392969 -51 50265324;678772524025 -50 50265323;12160493204367 -51 502652\
    63;-3699281482325 -49 50265261;782886563259 -47 50265259;2284629286083 -50 50265258;-27702\
    91589073 -50 50265257;1131036020987 -48 50265255;-5744289158075 -50 50265253;1111832964703\
    7 -51 50265231;29696094386199 -51 50265229;-13377847676995 -51 50265227;16210704301293 -5\
    1 50265226;-504328648825 -51 50265225;8049221147263 -51 50265223;492589285759 -50 50265221\
    \x3b7743227701953 -51 50265220;261171825537 -47 50265167;4346145155709 -50 50265165;-20044\
    066343575 -51 50265164;-29823722633375 -51 50265163;11885589113007 -51 50265162;-100413342\
    81597 -51 50265161;2158772634537 -50 50265160;-5076568702261 -51 50265159;-21670063895005 \
    -51 50265157;-12336852182959 -50 50265156;4485367130049 -51 50265155;-4053392472803 -49 50\
    265154;4043777556305 -49 50265135;6370854489205 -50 50265133;1591381766631 -48 50265131;-1\
    6813703004483 -51 50265130;26872389686917 -51 50265129;1068280679961 -49 50265127;40360806\
    47811 -49 50265125;-16565732455343 -51 50265124;2076978431501 -48 50265122;-1326554662820\
    1 -51 50265121;-6058942674209 -51 50265103;10705084464583 -51 50265101;5852881762095 -51 5\
    0265099;-9086719386795 -51 50265093;-377994713305 -50 50265092;-163086583831 -48 50265090;\
    16474150211333 -51 50265089;-2647716089227 -50 50264495;-10723233375485 -51 50264493;-1876\
    819043555 -49 50264431;-3395731870227 -48 50264429;8435879049139 -50 50264428;246381279806\
    5 -48 50264427;52687952309 -51 50264399;-8078276769543 -51 50264397;8170937613017 -51 5026\
    4395;-2951987144851 -49 50264367;-21504638156667 -51 50264365;410161092309 -50 50264363;76\
    3230036249 -49 50264303;-3636064543425 -50 50264301;7647254564601 -50 50264300;-9341493266\
    369 -51 50264299;559767691377 -51 50264239;11191573990673 -49 50264237;-4496588344397 -48 \
    50264235;21739237091637 -51 50264234;2679471763679 -49 50264233;1357480751563 -50 50264231\
    \x3b-5017458871957 -49 50264229;-5280437336407 -51 50264207;5243234439271 -50 50264205;536\
    1226603179 -51 50264203;2597909955299 -49 50264202;2519099987673 -49 50264201;-53987350570\
    83 -50 50264199;-2843865773603 -49 50264197;14938619405605 -51 50264196;394436481279 -48 5\
    0264143;30665000064863 -51 50264141;7739925280307 -49 50264140;5614949693115 -50 50264139;\
    5496360341887 -51 50264138;2163439856171 -50 50264137;18985260298035 -51 50264136;-2387862\
    848083 -50 50264135;-1554061982193 -47 50264133;10045522025347 -51 50264132;9323696466703 \
    -51 50264131;-3403957213323 -51 50264130;13592151748765 -51 50264111;8277430938843 -50 502\
    64109;-874130205983 -49 50264107;-2243549641227 -50 50264106;-8426805191207 -50 50264105;-\
    11362382688335 -51 50264103;6960924947615 -50 50264101;7214257171275 -51 50264100;49999754\
    85745 -50 50264098;15174270385373 -51 50264097;2499803659607 -51 50068911;8860748443603 -5\
    1 50068909;-2268960662629 -50 50068879;-1257904749017 -49 50068877;-7334680037787 -51 5006\
    8876;12983334216579 -51 50068847;-44958121266539 -51 50068845;6928985976827 -50 50068844;2\
    9390618404335 -51 50068843;6282090529339 -50 50068815;1306148085613 -49 50068813;-26628266\
    698555 -51 50068812;1196272564705 -48 50068811;-7823479633677 -49 50068810;13655258075005 \
    -51 50068783;1381060747239 -50 50068781;-2337174869347 -50 50068780;-17009320110983 -51 50\
    068779;1998718761979 -48 50068778;-11430319281387 -51 50068777;-7288944002151 -51 50068719\
    \x3b12020405419363 -51 50068717;-3799756895097 -51 50068716;-6672537964507 -49 50068715;10\
    57561053167 -49 50068714;-529863045225 -47 50068713;7118550505967 -51 50068711;-1208066661\
    697 -49 50068687;-8996707555521 -50 50068685;-14865586718169 -51 50068684;-4971850074407 -\
    51 50068683;17815426827895 -50 50068682;3169953234173 -49 50068681;-3541036462205 -49 5006\
    8679;-2087328248517 -48 50068678;5139604374143 -51 50068655;-475761071371 -51 50068653;288\
    45160053151 -51 50068652;23105540185259 -51 50068651;-8251299500235 -51 50068650;-91173271\
    9333 -49 50068649;-3132369665671 -51 50068647;879523327549 -48 50068646;247860067779 -48 5\
    0068645;-15525990718251 -51 50068623;-20549945176229 -51 50068621;-1814731385709 -48 50068\
    620;-350427602127 -49 50068619;6924933070557 -50 50068618;3655807634401 -50 50068617;-5772\
    235691049 -50 50068615;-1199098364021 -51 50068614;4799755182497 -49 50068613;-95938054672\
    67 -51 50068612;-2724069103553 -48 50068591;-8150129753047 -51 50068589;6552835176695 -50 \
    50068588;5730735796195 -51 50068587;209086296665 -45 50068586;-13439217022293 -51 50068585\
    \x3b1301214515763 -51 50068583;76472940131 -44 50068582;15358190890845 -50 50068581;235271\
    4516615 -48 50068580;9625982520315 -50 50068579;-17779830036281 -51 50068559;-65867503058\
    9 -50 50068557;-7336158957243 -51 50068556;-77957948965057 -51 50068555;-3253499792019 -5\
    0 50068554;9870150855303 -51 50068553;-1568420815443 -49 50068551;-7447978282331 -51 50068\
    550;23048256413805 -51 50068549;-2256381434025 -50 50068548;16974339279379 -50 50068547;-3\
    168948786829 -50 50068546;6886861775161 -49 50068527;-7830000206249 -51 50068525;-10199425\
    085661 -51 50068524;974390931247 -48 50068523;8837070238243 -49 50068522;4250848274825 -5\
    0 50068521;3545142801975 -51 50068519;3804722794809 -49 50068518;11293303327989 -50 500685\
    17;-1645488788039 -49 50068516;-15698431450811 -51 50068515;-1010815250109 -49 50068514;-5\
    7102472565 -47 50068513;-7801488330817 -49 50068495;-6419629800279 -50 50068493;-120762035\
    36927 -51 50068492;15058993691617 -50 50068491;-2303878087619 -48 50068490;-2353880068237 \
    -51 50068489;134469954781 -45 50068487;-156881502053 -46 50068486;-9252223843565 -51 50068\
    485;3221211275773 -51 50068484;6468556019083 -51 50068483;11269986256801 -51 50068482;9810\
    441825997 -50 50068481;-1347125312255 -48 50067887;-2373272289085 -51 50067885;28343362947\
    37 -50 50067855;-3293867938433 -48 50067853;-528204932369 -47 50067852;1967272847329 -50 5\
    0067823;388143449991 -48 50067821;-325739830137 -48 50067820;-1941054710971 -50 50067819;2\
    384420091239 -49 50067791;-913775842729 -47 50067789;1845784068263 -50 50067788;3069542844\
    5781 -51 50067787;1670426573773 -50 50067786;2258098766059 -50 50067759;15101352281855 -5\
    1 50067757;-6975100088579 -50 50067756;23104449036623 -51 50067755;17017770429089 -51 5006\
    7754;4759134832985 -49 50067753;2368173391617 -51 50067695;15334020081229 -51 50067693;-22\
    52404086123 -49 50067692;-33291989939337 -51 50067691;-12631785756391 -51 50067690;-349692\
    26026923 -51 50067689;9253360129141 -51 50067687;-6661262356151 -50 50067663;939416669698\
    1 -49 50067661;-57104261963 -46 50067660;1734135701823 -48 50067659;-6407498979843 -51 500\
    67658;1120121475061 -50 50067657;282728485139 -47 50067655;4557483694781 -51 50067654;3671\
    473010461 -51 50067631;19712748876021 -51 50067629;-22413838658817 -50 50067628;1496256307\
    285 -49 50067627;7202810556591 -51 50067626;935859102091 -47 50067625;-6615471206827 -49 5\
    0067623;-8893264712675 -51 50067622;-542802228769 -49 50067621;-2782114469029 -48 50067599\
    \x3b39901206786215 -51 50067597;2681116405579 -51 50067596;-134945977873 -46 50067595;-138\
    55472529837 -51 50067594;19605898464245 -50 50067593;-22337278928557 -51 50067591;29497590\
    625647 -51 50067590;14751696175255 -51 50067589;-18831217227123 -51 50067588;365235190792\
    9 -49 50067567;9956248515721 -51 50067565;-1520052600041 -51 50067564;-85993906115 -51 500\
    67563;-25230946014059 -51 50067562;-9681922540003 -50 50067561;2529778648233 -50 50067559;\
    -10583983087761 -51 50067558;-3755352156217 -51 50067557;-2235829469479 -49 50067556;-6974\
    283125 -49 50067555;4926983088307 -51 50067535;-2527559371313 -48 50067533;1314026665905 -\
    46 50067532;-20782220874621 -50 50067531;68990890971239 -51 50067530;-154414750201 -46 500\
    67529;-20514983373019 -51 50067527;405955742705 -50 50067526;11301708644969 -50 50067525;-\
    3959150426447 -50 50067524;14835159740115 -50 50067523;-2321238407523 -51 50067522;-146840\
    49033305 -51 50067503;7413204049615 -51 50067501;3302701165525 -48 50067500;-378446957714\
    5 -48 50067499;30278036464045 -51 50067498;14069785912551 -51 50067497;183626710445 -50 50\
    067495;5574046710737 -50 50067494;3106148439249 -50 50067493;-10253513026707 -50 50067492;\
    2973347640279 -50 50067491;-5453450431945 -50 50067490;16404633323129 -51 50067489;-698305\
    963749 -50 50066863;-282266274219 -49 50066861;-360871484645 -48 50066829;9673816258169 -5\
    1 50066799;15344562319361 -51 50066797;4334471693215 -50 50066796;-584522325895 -49 500667\
    95;-2097072948873 -51 50066767;-8299366792199 -50 50066765;-15925512391947 -51 50066764;-1\
    758197157511 -50 50066763;-3797889726433 -51 50066762;966976608523 -47 50066735;7228060364\
    69 -51 50066733;1576104043355 -51 50066732;-10218825081873 -51 50066731;6583553127207 -51 \
    50066730;11928211527943 -51 50066729;2874596263221 -50 50066671;20418263550901 -51 5006666\
    9;9459422458227 -51 50066668;-19160306330639 -51 50066667;204311209469 -51 50066666;249586\
    1162295 -49 50066665;-4323699673931 -50 50066663;193328617949 -50 50066639;4277760106455 -\
    51 50066637;-16280466916401 -51 50066636;-10100403282869 -51 50066635;235430573771 -50 500\
    66634;69562982311 -45 50066633;588540830861 -49 50066631;611645799339 -48 50066630;-134524\
    20310563 -50 50066607;1515792247241 -51 50066605;-516626458711 -49 50066604;-791159715587\
    3 -51 50066603;12461153178631 -50 50066602;8499874568203 -51 50066601;-2203866927477 -50 5\
    0066599;-16601390977119 -51 50066598;505290426641 -47 50066575;4731805187785 -51 50066573;\
    31160684518423 -51 50066572;4593998103917 -50 50066571;1600492357545 -47 50066570;91373192\
    5769 -51 50066569;-7808714393701 -51 50066567;-56266556619 -50 50066566;-1186854425049 -4\
    9 50066511;-1235192397755 -51 50066509;-1149234420953 -50 50066508;-13556971655761 -51 500\
    66507;5229597840577 -50 50066506;-6474093622545 -50 50066505;862964965659 -49 50066503;278\
    0634217799 -50 50066502;14432804660357 -51 50066447;-2003847540915 -48 50066445;9032649769\
    747 -50 50066444;1591216364785 -51 50066443;-24780199499 -42 50066442;76935571083 -45 5006\
    6441;274943151471 -49 50066439;16305622237839 -51 50066438;-1417412995817 -49 50065839;201\
    9464241911 -48 50065837;-304351474447 -46 50065805;17054228198401 -51 50065775;97662002215\
    35 -50 50065773;-37146347483 -49 50065772;1463903208145 -49 50065771;-10268082363213 -51 5\
    0065743;-6451397143983 -49 50065741;21256562901545 -51 50065740;2713886709845 -50 50065739\
    \x3b-994810412245 -49 50065738;-10994009274907 -51 50065711;9159538041409 -50 50065709;751\
    4564568469 -51 50065708;1800716892903 -50 50065707;13660215685883 -51 50065706;15258859128\
    783 -51 50065705;-19859464118639 -51 50065647;-2318989172689 -51 50065645;7821866248437 -5\
    0 50065644;-25528912901993 -51 50065643;-1486636331215 -48 50065642;-22695019126379 -50 50\
    065641;4648425402825 -49 50065639;2955586189505 -51 50065615;8671445151779 -51 50065613;90\
    00522574241 -51 50065612;14253015815453 -51 50065611;-8051926581747 -51 50065610;-14931945\
    274383 -51 50065609;197668005109 -45 50065607;-2185296399783 -51 50065606;3057218021017 -4\
    9 50065583;24190847382225 -51 50065581;-1437864832781 -48 50065580;-7261388186897 -51 5006\
    5579;4212103654475 -50 50065578;5965086270537 -51 50065577;-1340513980993 -50 50065575;956\
    0892061243 -51 50065574;7749418774345 -51 50065551;-535130383767 -51 50065549;-11292286916\
    173 -51 50065548;-20258594402269 -51 50065547;22196195122631 -51 50065546;10207178225727 -\
    51 50065545;-15686858524225 -51 50065543;1555249112909 -51 50065542;-4711469418093 -51 500\
    65487;15223223096565 -51 50065485;1057498157079 -51 50065484;-1273151581429 -48 50065483;1\
    1642622152749 -51 50065482;-4105227147163 -49 50065481;585623637859 -49 50065479;980046489\
    09 -47 50065478;-3790249296289 -51 50064815;-4801228541595 -50 50064813;231999997185 -46 5\
    0064751;-337590402255 -47 50064749;5878210378441 -51 50064748;114621354395 -44 50064747;-2\
    58943509723 -47 50064559;-1556645092475 -48 50064557;7783225061309 -51 50064556;-205130589\
    94509 -50 50064555;-4846769064171 -51 50064554;6018988491243 -51 50064549;-3453351516581 -\
    49 50064527;-8627881522945 -49 50064525;-13721347579211 -51 50064524;-18520239399005 -51 5\
    0064523;268617583929 -51 50064522;571618280729 -49 50064521;-3885611238467 -50 50064517;17\
    4802294945 -49 50064516;-11927688533645 -51 50064495;-3408039975395 -50 50064493;-92770156\
    42871 -51 50064492;-10508885385105 -50 50064491;447508869733 -50 50064490;3747191123893 -5\
    1 50064489;-5645952613215 -50 50064485;-4399017488641 -51 50064484;8713427541377 -51 50064\
    483;-34099235541027 -51 50064431;4935814291771 -51 50064429"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 1024).take 512) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice002.rows.drop 0).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.one 0 512 (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice002.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice011.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 970
    (certificateNumeral% "116280216961326211504289449265070628691308730500615102160349950476399\
    7676192289198675105630342859348490300715080037471302698399901980575260363876723593042835\
    7333734547447579226316522293239645861171417359760050145322154496857703219026089194397945\
    4251864341255313916811311905501545224705982766500740754603420330")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 36).take 458)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 1024).take 512)
      = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "5199333494583 -50 50064428;-124929121\
    99971 -51 50064427;794747988871 -51 50064426;-8921190395639 -50 50064425;86935048459 -44 5\
    0064423;3200482215551 -51 50064422;-6542119141759 -51 50064421;-17621515953417 -51 5006442\
    0;17019712347261 -50 50064419;-5751567328091 -51 50064417;-2064183944161 -50 50064399;1045\
    217916627 -48 50064397;20523129932165 -51 50064395;5429589498533 -51 50064389;90380164597\
    1 -49 50064388;6535113458293 -51 50064387;557211186907 -50 50064385;-4097967679905 -51 500\
    63791;138799688003 -47 50063789;2350630314719 -50 50063727;-28496349978899 -51 50063725;47\
    0658052275 -49 50063724;10751753946467 -51 50063723;-9119528854335 -50 50063535;1346577245\
    6083 -50 50063533;-198645665293 -45 50063532;205795447979 -47 50063531;-14155256252827 -5\
    1 50063530;-16597030647085 -51 50063525;-3529000610341 -51 50063503;12909405884253 -49 500\
    63501;13419035428985 -51 50063500;3805092393697 -48 50063499;-10516028103 -42 50063498;391\
    359017633 -47 50063497;-323474570997 -48 50063493;9791492304941 -51 50063492;-127970906143\
    7 -51 50063471;-6680893896579 -50 50063469;-5229473365349 -50 50063468;-465476684173 -49 5\
    0063467;3344809134285 -51 50063466;520009261465 -51 50063465;-507457118429 -45 50063461;14\
    2032765349 -49 50063460;4124947782423 -50 50063459;-4672584869983 -49 50063407;-8370084244\
    735 -51 50063405;-166448924893 -50 50063404;3975438707663 -51 50063403;-4972267138789 -51 \
    50063402;6959487731759 -50 50063401;-2113331327611 -51 50063399;-545280114705 -51 50063398\
    \x3b-6807370789599 -50 50063397;3037590963807 -48 50063396;1840809365541 -48 50063395;2745\
    787546069 -51 50063393;2887400073189 -51 50060719;4970244895759 -51 50060717;-328310744471\
    7 -51 50060685;2195243222597 -51 50060655;739067199643 -49 50060653;359389505037 -47 50060\
    652;1662725781973 -48 50060651;10099033927139 -51 50060463;583964461457 -50 50060461;-1206\
    3924603369 -50 50060460;-2319148870751 -49 50060459;3050389571757 -49 50060458;-7823479633\
    677 -49 50060453;-1739821778623 -51 50060431;-10068650428399 -51 50060429;-8799724251649 -\
    51 50060428;5674399084585 -51 50060427;17989855247465 -51 50060426;5439901292343 -50 50060\
    425;1998718761979 -48 50060421;-11430319281387 -51 50060420;170197794837 -48 50060367;1200\
    09294401 -45 50060365;-553381286481 -50 50060364;-19147757749831 -50 50060363;-11444137248\
    39 -50 50060362;-3477018458575 -50 50060361;-8026994992037 -51 50060359;1057561053167 -49 \
    50060357;-529863045225 -47 50060356;7118550505967 -51 50060354;-1131378294665 -51 50060335\
    \x3b-15992651336963 -51 50060333;-5664508162225 -49 50060332;5658239845145 -51 50060331;31\
    682349983865 -51 50060330;-10265921978845 -51 50060329;-232034289023 -49 50060327;-4804180\
    50853 -48 50060326;17815426827895 -50 50060325;3169953234173 -49 50060324;-3541036462205 -\
    49 50060322;-2087328248517 -48 50060321;-16099191960267 -51 50060303;-16074172708159 -51 5\
    0060301;-1873567470659 -49 50060300;11534724718801 -51 50060299;-2303878087619 -48 5006029\
    3;-2353880068237 -51 50060292;134469954781 -45 50060290;-156881502053 -46 50060289;-104090\
    03106287 -51 50059695;-1051538579467 -51 50059693;10845354996719 -51 50059663;-97258476597\
    99 -51 50059661;6501197906569 -51 50059660;-349369496205 -50 50059631;8398212225385 -50 50\
    059629;2815735898049 -50 50059628;-1671521091375 -48 50059627;1392279460251 -48 50059439;4\
    0184261865 -46 50059437;7526175807687 -49 50059436;15167753973367 -51 50059435;8126039270\
    1 -45 50059434;1670426573773 -50 50059429;1316488229511 -47 50059407;24386284598825 -51 50\
    059405;6134320620701 -51 50059404;12765738694773 -51 50059403;7750724551859 -51 50059402;5\
    657272313373 -50 50059401;42968165856367 -51 50059397;20646218041421 -51 50059396;75561535\
    2057 -49 50059343;-3313711104933 -50 50059341;7250935130641 -49 50059340;-27577246069129 -\
    50 50059339;1938377272435 -48 50059338;-23176254812371 -50 50059337;-1005206699801 -48 500\
    59335;-6070364710339 -51 50059333;-15069084849175 -50 50059332;9253360129141 -51 50059330;\
    -6912058249203 -50 50059311;-2078222859791 -48 50059309;53069154684629 -51 50059308;-25203\
    90079347 -48 50059307;5110311093235 -48 50059306;1377633860257 -50 50059305;-1375957925907\
    9 -51 50059303;736473404461 -49 50059302;919918151373 -51 50059301;1234114406845 -48 50059\
    300;144123704251 -45 50059298;26450203010013 -51 50059297;-590254696163 -50 50003375;18834\
    0033029 -45 50003373;-12213678710937 -51 50003343;14104516108755 -51 50003341;144488075727\
    1 -50 50003340;27339137880415 -51 50003311;25792457904443 -51 50003309;14306855367231 -51 \
    50003308;8333866948191 -51 50003307;-7793824950541 -50 50003279;16437386141197 -51 5000327\
    7;-5759346928079 -50 50003276;1062350335483 -51 50003275;-8676491527199 -50 50003247;17944\
    53862943 -49 50003245;6212339420903 -51 50003244;-4738763583319 -50 50003243;1912724105071\
    5 -51 50003183;-2510471008055 -51 50003181;-8387218392969 -51 50003180;678772524025 -50 50\
    003179;1424862155447 -48 50003119;-26319000478569 -51 50003117;39907371216895 -51 50003116\
    \x3b-5202497381517 -49 50003115;-2827804555401 -48 50003114;-7498107765011 -50 50003113;11\
    31036020987 -48 50003111;-13149804345703 -50 50003109;2807931728597 -50 50003087;345312931\
    3643 -48 50003085;-15069199290699 -50 50003084;12908832547307 -51 50003083;7922413264123 -\
    51 50003082;256873485675 -51 50003081;8049221147263 -51 50003079;582121097779 -47 50003077\
    \x3b15006829557463 -51 50003076;3708691907463 -51 50003055;-11709534997285 -50 50003053;-1\
    6302951240299 -51 50003052;-16659174739355 -51 50003051;1037903611485 -47 50003050;-196793\
    13101689 -51 50003049;2158772634537 -50 50003047;21970761136189 -51 50003045;1715352170839\
    1 -51 50003044;-4766091518499 -51 50003043;261171825537 -47 50003023;24639677320629 -51 50\
    003021;4391285349609 -50 50003020;-29823722633375 -51 50003019;-178952978657 -49 50003018;\
    102754703151 -45 50003017;-5076568702261 -51 50003015;-6605515217795 -49 50003013;-3335581\
    2534097 -51 50003012;3604737354151 -50 50003011;-4053392472803 -49 50003010;1135405759101\
    3 -50 50002991;17662226691307 -51 50002989;3744040080531 -48 50002988;984384077793 -51 500\
    02987;-1459765352781 -47 50002986;11932848425545 -51 50002985;1068280679961 -49 50002983;3\
    5201203343525 -51 50002981;-56366461283 -51 50002980;-146709120625 -46 50002979;1125311489\
    947 -47 50002978;-16714847072103 -50 50002977;-18936901962315 -51 50002959;8289760634387 -\
    50 50002957;-3221396659231 -49 50002956;1479405187497 -49 50002955;-1600363113711 -51 5000\
    2949;-5281572718969 -50 50002948;-4777258170901 -51 50002947;2429140591959 -49 50002946;13\
    072964503463 -50 50002945;-5266122094521 -50 50002351;162894784989 -50 50002349;-152441280\
    20643 -51 50002319;6661965188735 -51 50002317;11520314925795 -51 50002316;-1876819043555 -\
    49 50002287;-5091639811693 -49 50002285;3486680154987 -49 50002284;2463812798065 -48 50002\
    283;5927261957849 -50 50002255;-2447120394985 -48 50002253;-15169080189431 -51 50002252;96\
    52566883769 -51 50002251;150992859419 -48 50002223;-19009125487615 -51 50002221;-103432400\
    11137 -51 50002220;-99611352961 -49 50002219;763230036249 -49 50002159;-3636064543425 -50 \
    50002157;7647254564601 -50 50002156;-9341493266369 -51 50002155;-219660648577 -51 50002095\
    \x3b48369368142943 -51 50002093;-3425612843355 -51 50002092;-27478976098707 -51 50002091;1\
    1504494164107 -51 50002090;9893660386959 -51 50002089;1357480751563 -50 50002087;-33572454\
    99065 -49 50002085;-8065567110791 -51 50002063;3492053727425 -49 50002061;-6061095738963 -\
    50 50002060;-116564743987 -49 50002059;8669676206577 -49 50002058;31895890914011 -51 50002\
    057;-5398735057083 -50 50002055;-18956312229871 -51 50002053;2622134027707 -48 50002052;82\
    9939811333 -50 50002031;8158210552833 -51 50002029;-4093562657007 -50 50002028;50193455819\
    55 -50 50002027;797638679211 -49 50002026;7013743137517 -51 50002025;18985260298035 -51 50\
    002023;-8173535631051 -50 50002021;-861224133149 -45 50002020;-4717151215567 -49 50002019;\
    394436481279 -48 50001999;3790859403945 -49 50001997;427817803403 -45 50001996;56149496931\
    15 -50 50001995;6039012910961 -51 50001994;-7114949343019 -51 50001993;-2387862848083 -50 \
    50001991;-2448034335179 -50 50001989;8993177914389 -49 50001988;29463990537203 -51 5000198\
    7;-3403957213323 -51 50001986;937242800317 -48 50001967;2152932370631 -51 50001965;-554545\
    9617089 -50 50001964;-14177301479265 -51 50001963;-6630570699601 -50 50001962;-54420560968\
    77 -49 50001961;-11362382688335 -51 50001959;19090604998827 -51 50001957;-3061949123487 -4\
    9 50001956;-6011088824101 -50 50001955;1682608748459 -48 50001954;32523324551253 -51 50001\
    953;-3034045106061 -49 49999279;2823090568271 -49 49999277;6738163356107 -51 49999247;8506\
    886099751 -50 49999245;-177234246335 -49 49999244;14772780315375 -51 49999213;-19325984421\
    715 -51 49999212;1473973654163 -50 49999183;233672500149 -49 49999181;303009614427 -45 499\
    99180;7611864062977 -50 49999179;-1299469005853 -49 49999151;-946211593917 -50 49999149;-3\
    685897375801 -51 49999148;5196158110633 -50 49999147;2017267244619 -49 49999023;-170553179\
    19047 -51 49999021;3711106460427 -51 49999020;31774374084287 -51 49999019;-24209025509 -4\
    6 49999018;-18477146798947 -51 49999017;767644086499 -49 49999013;11787185277675 -51 49998\
    991;-17167043571363 -51 49998989;14396985340677 -50 49998988;1712214447847 -49 49998987;-6\
    168432098787 -50 49998986;15894795627705 -51 49998985;2935221852503 -48 49998981;126868824\
    01975 -51 49998980;9474589993449 -50 49998959;1248419720979 -47 49998957;6556445884019 -5\
    1 49998956;2060421673999 -51 49998955;117220324813 -51 49998954;-1281459999631 -51 4999895\
    3;-2497012423325 -50 49998949;3117203966645 -49 49998948;2389075046421 -49 49998947;526460\
    7068085 -51 49998895;-4052822715945 -50 49998893;-532772808079 -49 49998892;-393363498880\
    1 -50 49998891;-1904689744023 -51 49998890;8553811362271 -51 49998889;-15557358241031 -51 \
    49998885;7741364212279 -50 49998884;-5607777282361 -51 49998883;2272397693185 -50 49998881\
    \x3b110533145961 -49 49998863;1995882773775 -51 49998861;3228595412809 -51 49998860;-41192\
    44227995 -51 49998859;-598987148625 -51 49998853;3800429063887 -51 49998852;17935697307 -4\
    5 49998851;6804336101813 -50 49998849;-10131774222883 -51 49998255;3032885871593 -49 49998\
    253;-1478876770125 -49 49998223;8647525741611 -50 49998221;265671942903 -50 49998220;12586\
    33838675 -50 49998189;-20598902493071 -51 49998188;-24120208423883 -51 49998159;1825555483\
    7709 -51 49998157;-7784129885795 -49 49998156;-18121640703633 -51 49998155;-2923756333677\
    1 -51 49998127;-14754398923937 -51 49998125;-25190933168221 -50 49998124;5467680259073 -5\
    1 49998123;7137847149669 -51 49997999;-2747413094371 -51 49997997;5193847931225 -51 499979\
    96;-9477187122409 -51 49997995;-4741513612773 -50 49997994;9165704502629 -50 49997993;-995\
    0747733219 -51 49997989;-1263253596773 -48 49997967;13074680952359 -51 49997965;-451996390\
    2023 -51 49997964;2767417448951 -51 49997963;-3930075212259 -49 49997962;-662724778875 -4\
    7 49997961;3147224348025 -49 49997957;4189990855401 -50 49997956;1631199221333 -51 4999793\
    5;-5494431749677 -51 49997933;-3694719666599 -49 49997932;-2769183681117 -50 49997931;2164\
    469726709 -49 49997930;-3730655169335 -50 49997929;-4601985910765 -51 49997925;-3141222108\
    865 -50 49997924;-322370265371 -51 49997923;1638153024097 -51 49997871;-13821389140759 -5\
    1 49997869;-4675411871215 -51 49997868;2650044798015 -50 49997867;-949252033205 -49 499978\
    66;-6587868089271 -51 49997865;1388407424501 -51 49997861;1416323462453 -50 49997860;13356\
    456954181 -51 49997859;-399077848339 -49 49997857;-698305963749 -50 49995183;-28226627421\
    9 -49 49995181;-360871484645 -48 49995149;9673816258169 -51 49995119;15344562319361 -51 49\
    995117;4334471693215 -50 49995116;-584522325895 -49 49995115;-13452420310563 -50 49995087;\
    1515792247241 -51 49995085;-516626458711 -49 49995084;-7911597155873 -51 49995083;50529042\
    6641 -47 49995055;4731805187785 -51 49995053;31160684518423 -51 49995052;4593998103917 -5\
    0 49995051;-1186854425049 -49 49994991;-1235192397755 -51 49994989;-1149234420953 -50 4999\
    4988;-13556971655761 -51 49994987;-2097072948873 -51 49994927;-8299366792199 -50 49994925;\
    -15925512391947 -51 49994924;-1758197157511 -50 49994923;12461153178631 -50 49994922;16004\
    92357545 -47 49994921;5229597840577 -50 49994919;-3797889726433 -51 49994917;966976608523 \
    -47 49994895;722806036469 -51 49994893;1576104043355 -51 49994892;-10218825081873 -51 4999\
    4891;8499874568203 -51 49994890;913731925769 -51 49994889;-6474093622545 -50 49994887;6583\
    553127207 -51 49994885;11928211527943 -51 49994884;2874596263221 -50 49994831;204182635509\
    01 -51 49994829;9459422458227 -51 49994828;-19160306330639 -51 49994827;-2203866927477 -5\
    0 49994826;-7808714393701 -51 49994825;862964965659 -49 49994823;204311209469 -51 49994821\
    \x3b2495861162295 -49 49994820;-4323699673931 -50 49994818;193328617949 -50 49994799;42777\
    60106455 -51 49994797;-16280466916401 -51 49994796;-10100403282869 -51 49994795;-166013909\
    77119 -51 49994794;-56266556619 -50 49994793;2780634217799 -50 49994791;235430573771 -50 4\
    9994789;69562982311 -45 49994788;588540830861 -49 49994786;611645799339 -48 49994785;14432\
    804660357 -51 49994767;-2003847540915 -48 49994765;9032649769747 -50 49994764;159121636478\
    5 -51 49994763;-24780199499 -42 49994757;76935571083 -45 49994756;274943151471 -49 4999475\
    4;16305622237839 -51 49994753;-1417412995817 -49 49994159;2019464241911 -48 49994157;-3043\
    51474447 -46 49994125;17054228198401 -51 49994095;9766200221535 -50 49994093;-37146347483 \
    -49 49994092;1463903208145 -49 49994091;3057218021017 -49 49994063;24190847382225 -51 4999\
    4061;-1437864832781 -48 49994060;-7261388186897 -51 49994059;7749418774345 -51 49994031;-5\
    35130383767 -51 49994029;-11292286916173 -51 49994028;-20258594402269 -51 49994027;-471146\
    9418093 -51 49993967;15223223096565 -51 49993965;1057498157079 -51 49993964;-127315158142\
    9 -48 49993963;-10268082363213 -51 49993903;-6451397143983 -49 49993901;21256562901545 -5\
    1 49993900;2713886709845 -50 49993899;4212103654475 -50 49993898;22196195122631 -51 499938\
    97;11642622152749 -51 49993895;-994810412245 -49 49993893;-10994009274907 -51 49993871;915\
    9538041409 -50 49993869;7514564568469 -51 49993868;1800716892903 -50 49993867;596508627053\
    7 -51 49993866;10207178225727 -51 49993865;-4105227147163 -49 49993863;13660215685883 -51 \
    49993861;15258859128783 -51 49993860"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 1536).take 512) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice003.rows.drop 0).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.one 0 512
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice003.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice011.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 925
    (certificateNumeral% "262748768734759063336612728856468490895831953551614355734977519141830\
    7405848569826804976254101658859596696201603639147093557087505039135952166669481001047531\
    7856145029696563032492697366825425594967314802198773668351109829112422707707963644724235\
    894962542264246227670329305248552327410453849077062562727945578")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 494).take 413)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 1536).take 512)
      = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-19859464118639 -51 49993807;-2318989\
    172689 -51 49993805;7821866248437 -50 49993804;-25528912901993 -51 49993803;-134051398099\
    3 -50 49993802;-15686858524225 -51 49993801;585623637859 -49 49993799;-1486636331215 -48 4\
    9993797;-22695019126379 -50 49993796;4648425402825 -49 49993794;2955586189505 -51 49993775\
    \x3b8671445151779 -51 49993773;9000522574241 -51 49993772;14253015815453 -51 49993771;9560\
    892061243 -51 49993770;1555249112909 -51 49993769;98004648909 -47 49993767;-8051926581747 \
    -51 49993765;-14931945274383 -51 49993764;197668005109 -45 49993762;-2185296399783 -51 499\
    93761;9741874455707 -51 49937839;926360961609 -49 49937837;-2268960662629 -50 49937775;-23\
    93141922067 -49 49937773;10017700159073 -51 49937772;-7334680037787 -51 49937771;-71387421\
    3163 -50 49937743;3405752257197 -51 49937741;394597759533 -49 49937739;11382117728921 -50 \
    49937711;-65113974775 -47 49937709;-5392306634465 -50 49937707;-1357625946715 -50 49937615\
    \x3b-2713224468987 -51 49937613;6992287144721 -51 49937611;-952899931291 -49 49937583;1108\
    856632963 -49 49937581;148960017389 -43 49937579;-962639183395 -51 49937578;1420745533981 \
    -48 49937577;-7643833394189 -51 49937574;3566037221661 -51 49937573;-5073126481257 -49 499\
    37551;15249834869403 -51 49937549;-15236196390779 -51 49937547;1657227914271 -50 49937546;\
    5619799621587 -51 49937545;2897946702573 -50 49937542;1422742992517 -48 49937541;692449580\
    695 -50 49937540;-2724069103553 -48 49937487;1181034629541 -50 49937485;-18342854439337 -5\
    1 49937484;6552835176695 -50 49937483;828466447209 -48 49937482;-1885592960443 -50 4993748\
    1;-769314955557 -51 49937478;15797152598859 -50 49937477;4781342623817 -51 49937476;124534\
    52003573 -51 49937475;9625982520315 -50 49937474;3641474896731 -49 49937455;-989097115948\
    7 -51 49937453;13793873595155 -51 49937451;-6601664742413 -51 49937450;-8150751368509 -50 \
    49937449;9085425684053 -51 49937446;15088072104775 -51 49937445;-18460220922703 -51 499374\
    44;5743070380897 -51 49937442;-4660416058077 -51 49937441;-277479941695 -48 49937423;-5285\
    53509063 -47 49937421;4297775434797 -50 49937419;-10428276453563 -51 49937413;887275797897\
    3 -51 49937412;3061689771877 -50 49937410;6254282807841 -50 49937409;-4532180217659 -50 49\
    936815;-1207602358181 -49 49936813;2834336294737 -50 49936751;-26562347079553 -51 49936749\
    \x3b-4184649595833 -49 49936748;-528204932369 -47 49936747;17482317527191 -51 49936719;-38\
    26906733315 -51 49936717;5521939830609 -49 49936715;-13753976339493 -51 49936687;-56519550\
    0689 -47 49936685;-3607080896777 -50 49936683;-3400027072131 -49 49936591;4612231846285 -5\
    1 49936589;-5101568868401 -50 49936587;-7123933078283 -51 49936559;23887956858841 -51 4993\
    6557;-29537227521421 -51 49936555;78964318555 -45 49936554;-1459617354123 -51 49936553;218\
    6090579185 -51 49936550;4323135686879 -50 49936549;-21474781384493 -51 49936527;1678034938\
    6939 -50 49936525;-51563170681 -47 49936523;-5133527504979 -50 49936522;4940628583329 -50 \
    49936521;-1732203077591 -49 49936518;5201794852405 -50 49936517;1515109919697 -51 49936516\
    \x3b3652351907929 -49 49936463;-1881811470155 -49 49936461;11692142762983 -51 49936460;-15\
    20052600041 -51 49936459;-1208051702709 -51 49936458;-984284457287 -49 49936457;5504518200\
    329 -50 49936454;2108029687345 -48 49936453;-6442621993157 -50 49936452;14266660522547 -5\
    1 49936451;-6974283125 -49 49936450;266426795797 -47 49936431;1413196637 -45 49936429;6862\
    8503653 -50 49936427;-12299833235533 -51 49936426;-2856261209791 -49 49936425;104894478036\
    71 -50 49936422;537258886645 -51 49936421;-2653263998023 -49 49936420;4009731603443 -50 49\
    936418;-1546955687073 -50 49936417;-3790249296289 -51 49929647;-4801228541595 -50 49929645\
    \x3b-3014117005707 -50 49929613;231999997185 -46 49929583;313393787667 -50 49929581;587821\
    0378441 -51 49929580;114621354395 -44 49929579;-8984972692239 -51 49929551;-2272308694869 \
    -50 49929549;232503419535 -51 49929548;-7535127286047 -49 49929547;8252874143633 -51 49929\
    519;-421072520673 -50 49929517;1574719962629 -50 49929516;-5586329245297 -49 49929515;-471\
    139192661 -45 49929423;2039079036797 -49 49929421;-7988865194979 -51 49929420;69284556895\
    3 -49 49929419;4841876536671 -51 49929391;-3954271675031 -50 49929389;-5442804422415 -50 4\
    9929388;3775360820887 -50 49929387;-4846769064171 -51 49929386;7649330915281 -51 49929385;\
    2867667497197 -51 49929382;6018988491243 -51 49929381;-22066280209957 -51 49929359;-168346\
    90525217 -50 49929357;3825077582183 -51 49929356;-16870787504469 -51 49929355;-92258916641\
    9 -48 49929354;571618280729 -49 49929353;-7284693234411 -51 49929350;-3885611238467 -50 49\
    929349;174802294945 -49 49929348;-11927688533645 -51 49929295;-3408039975395 -50 49929293;\
    -10508885385105 -50 49929292;-9277015642871 -51 49929291;447508869733 -50 49929290;3747191\
    123893 -51 49929289;86935048459 -44 49929286;-5645952613215 -50 49929285;-4399017488641 -5\
    1 49929284;8713427541377 -51 49929282;-3946327210723 -51 49929263;-3220501855417 -51 49929\
    261;-15264294475783 -51 49929260;18387532184145 -51 49929259;-1036459754163 -50 49929258;-\
    10557687556867 -51 49929257;3200482215551 -51 49929254;-6542119141759 -51 49929253;-176215\
    15953417 -51 49929252;17019712347261 -50 49929250;-5751567328091 -51 49929249;-20641839441\
    61 -50 49929231;1045217916627 -48 49929229;7579344309639 -51 49929228;6471892811263 -50 49\
    929227;5429589498533 -51 49929221;903801645971 -49 49929220;6535113458293 -51 49929218;557\
    211186907 -50 49929217;-13730002280667 -51 49928623;17161964804363 -51 49928621;-538186097\
    923 -51 49928591;-819793910045 -50 49928589;1907398048551 -47 49928588;2350630314719 -50 4\
    9928559;-2106531183423 -48 49928557;-4527963009843 -50 49928556;10751753946467 -51 4992855\
    5;8447529175365 -50 49928527;9081726915125 -50 49928525;-10546722498465 -51 49928524;-4490\
    12508921 -50 49928523;686783413501 -49 49928495;31870898578069 -51 49928493;-169865865759\
    1 -50 49928492;40611288746883 -51 49928491;2048175562675 -50 49928490;-12577458738359 -50 \
    49928489;-30340561768625 -51 49928399;21517807296743 -51 49928397;142936120429 -49 4992839\
    6;8073304968491 -50 49928395;665151398755 -51 49928394;-3883569948161 -50 49928393;-871737\
    43993 -50 49928390;-1564486490125 -49 49928367;3691041832733 -49 49928365;9679161099245 -4\
    9 49928364;15146982388487 -51 49928363;-14155256252827 -51 49928362;-21031169130113 -51 49\
    928361;847850079879 -50 49928358;-16597030647085 -51 49928357;-156572119747 -46 49928335;7\
    5114586210141 -51 49928333;-8569864953033 -51 49928332;34875116749663 -51 49928331;-301042\
    01736783 -51 49928330;33543621069411 -51 49928329;-2820188552883 -50 49928326;16529156905\
    1 -50 49928325;12504541808297 -51 49928324;-1279709061437 -51 49928271;2770262962471 -51 4\
    9928269;-8767085367109 -50 49928268;-5229473365349 -50 49928267;-23051220936567 -51 499282\
    66;16695162352479 -50 49928265;-14194519658101 -50 49928262;-5060750681799 -49 49928261;21\
    350574118949 -51 49928260;4124947782423 -50 49928258;4163067591547 -50 49928239;-148277604\
    36033 -51 49928237;-5205914974273 -49 49928236;34190854888925 -51 49928235;-1915334435621\
    7 -50 49928234;613752152715 -50 49928233;-1741928298779 -50 49928230;4996805989709 -50 499\
    28229;13542728282637 -51 49928228;9984015798911 -50 49928226;11209879579957 -51 49928225;1\
    89715295489 -48 49924527;-2740126003919 -50 49924525;10385010465547 -51 49924463;112611361\
    10873 -51 49924461;14607654463737 -51 49924460;20039252369843 -51 49924459;684113286043 -4\
    6 49924271;15469496634803 -51 49924269;11870598875633 -50 49924267;323576410633 -47 499242\
    39;-715620847303 -51 49924237;135655816425 -45 49924235;21472974616663 -51 49924234;-84961\
    2481365 -49 49924233;2763092196175 -49 49924229;-6762509042843 -51 49924228;-425633125953 \
    -48 49924143;-4047292780233 -49 49924141;-30040575605089 -51 49924139;1548418032023 -51 49\
    924138;5443418627659 -51 49924137;960354366379 -49 49924134;8167796735101 -50 49924133;-16\
    647609086019 -51 49924132;-25852062917583 -51 49924129;-1516954430157 -51 49872303;5596555\
    919569 -50 49872301;-12213678710937 -51 49872239;1665336560753 -48 49872237;7536925990309 \
    -50 49872236;1444880757271 -50 49872235;-451325889213 -47 49872207;13784442559815 -51 4987\
    2205;3709873676883 -51 49872203;-811456292851 -49 49872175;-1689274855635 -49 49872173;-43\
    30766999733 -49 49872171;-761595960791 -51 49872047;-11521874549269 -51 49872045;657119667\
    8683 -51 49872043;-13595847507687 -50 49872042;-2363908087969 -49 49872041;-1851378796907 \
    -48 49872037;-5502466189843 -51 49872015;-2071059877055 -51 49872013;-481464794637 -48 498\
    72011;-4144145518585 -50 49872010;190300533625 -49 49872009;4164379496473 -50 49872005;363\
    1800927755 -50 49872004;3708691907463 -51 49871951;-7471682985359 -51 49871949;60837311517\
    19 -50 49871948;-16302951240299 -51 49871947;4005056756125 -51 49871946;-765419454607 -49 \
    49871945;8609382080007 -50 49871941;2117853385053 -49 49871940;2724107578253 -51 49871939;\
    -4766091518499 -51 49871938;3266502478403 -50 49871919;4920517712897 -51 49871917;18205650\
    588993 -51 49871915;-6542542640013 -51 49871914;-3734885315343 -49 49871913;1905688075228\
    1 -51 49871909;4127341498515 -49 49871908;-413191934107 -48 49871906;-20164147516005 -51 4\
    9871905;-6438979644053 -50 49871887;5874436804191 -51 49871885;-12820847649031 -51 4987188\
    3;1871589068271 -49 49871877;-153236812677 -45 49871876;6243996867583 -51 49871874;9671778\
    795593 -51 49871873;-1309203002647 -49 49871279;11049022945463 -51 49871277;-1524412802064\
    3 -51 49871215;13461260903779 -51 49871213;-1462518739165 -50 49871212;11520314925795 -51 \
    49871211;11801835963389 -51 49871183;-11498686390337 -51 49871181;-13687450918679 -51 4987\
    1179;3253972863689 -49 49871151;623878167263 -49 49871149;-11562007607599 -51 49871147;-38\
    9714169977 -50 49871023;3603072180251 -51 49871021;2534058906557 -50 49871019;-51173714637\
    65 -50 49871018;-824226667757 -51 49871017;415053343223 -47 49871013;-174070610899 -47 498\
    70991;1740873015579 -50 49870989;-17949677057053 -51 49870987;3035883125639 -48 49870986;2\
    1819490963319 -51 49870985;-7580849135459 -51 49870981;6038452816051 -51 49870980;82993981\
    1333 -50 49870927;-3671675948125 -50 49870925;3229664730237 -50 49870924;-4093562657007 -5\
    0 49870923;1866603642959 -50 49870922;-1107021479461 -49 49870921;905462945657 -49 4987091\
    7;-29191154889327 -51 49870916;5035073517625 -49 49870915;-4717151215567 -49 49870914;-609\
    4209346229 -51 49870895;-14401929507055 -51 49870893;-21771699889511 -51 49870891;-2193510\
    529187 -49 49870890;-2457307002547 -50 49870889;5168755103597 -51 49870885;-1946205366522\
    3 -51 49870884;-2140314658005 -49 49870882;2168631770735 -48 49870881;-3034045106061 -49 4\
    9864111;2823090568271 -49 49864109;14772780315375 -51 49864077;6738163356107 -51 49864047;\
    8506886099751 -50 49864045;-19325984421715 -51 49864044;-177234246335 -49 49864043;1473973\
    654163 -50 49864015;233672500149 -49 49864013;7611864062977 -50 49864012;303009614427 -45 \
    49864011;-1299469005853 -49 49863983;-946211593917 -50 49863981;5196158110633 -50 49863980\
    \x3b-3685897375801 -51 49863979;2017267244619 -49 49863855;-17055317919047 -51 49863853;31\
    774374084287 -51 49863852;3711106460427 -51 49863851;-24209025509 -46 49863850;-1847714679\
    8947 -51 49863849;767644086499 -49 49863845;11787185277675 -51 49863823;-17167043571363 -5\
    1 49863821;1712214447847 -49 49863820;14396985340677 -50 49863819;-6168432098787 -50 49863\
    818;15894795627705 -51 49863817;2935221852503 -48 49863813;12686882401975 -51 49863812;947\
    4589993449 -50 49863759;1248419720979 -47 49863757;2060421673999 -51 49863756;655644588401\
    9 -51 49863755;117220324813 -51 49863754;-1281459999631 -51 49863753;-2497012423325 -50 49\
    863749;3117203966645 -49 49863748;2389075046421 -49 49863746;5264607068085 -51 49863727;-4\
    052822715945 -50 49863725;-3933634988801 -50 49863724;-532772808079 -49 49863723;-19046897\
    44023 -51 49863722;8553811362271 -51 49863721;-15557358241031 -51 49863717;7741364212279 -\
    50 49863716;-5607777282361 -51 49863714;2272397693185 -50 49863713;110533145961 -49 498636\
    95;1995882773775 -51 49863693;-4119244227995 -51 49863692;3228595412809 -51 49863691;-5989\
    87148625 -51 49863685;3800429063887 -51 49863684;17935697307 -45 49863682;6804336101813 -5\
    0 49863681;-10131774222883 -51 49863087;3032885871593 -49 49863085;1258633838675 -50 49863\
    053;-1478876770125 -49 49863023;8647525741611 -50 49863021;-20598902493071 -51 49863020;26\
    5671942903 -50 49863019;-24120208423883 -51 49862991;18255554837709 -51 49862989;-18121640\
    703633 -51 49862988;-7784129885795 -49 49862987;-29237563336771 -51 49862959;-147543989239\
    37 -51 49862957;5467680259073 -51 49862956;-25190933168221 -50 49862955;7137847149669 -51 \
    49862831;-2747413094371 -51 49862829;-9477187122409 -51 49862828;5193847931225 -51 4986282\
    7;-4741513612773 -50 49862826;9165704502629 -50 49862825;-9950747733219 -51 49862821;-1263\
    253596773 -48 49862799;13074680952359 -51 49862797;2767417448951 -51 49862796;-45199639020\
    23 -51 49862795;-3930075212259 -49 49862794;-662724778875 -47 49862793;3147224348025 -49 4\
    9862789;4189990855401 -50 49862788;1631199221333 -51 49862735;-5494431749677 -51 49862733;\
    -2769183681117 -50 49862732;-3694719666599 -49 49862731;2164469726709 -49 49862730;-373065\
    5169335 -50 49862729;-4601985910765 -51 49862725;-3141222108865 -50 49862724;-32237026537\
    1 -51 49862722;1638153024097 -51 49862703;-13821389140759 -51 49862701;2650044798015 -50 4\
    9862700;-4675411871215 -51 49862699;-949252033205 -49 49862698;-6587868089271 -51 49862697\
    \x3b1388407424501 -51 49862693;1416323462453 -50 49862692;13356456954181 -51 49862690;-399\
    077848339 -49 49862689;2107450366119 -50 49806671;8452235955929 -51 49806669;-175465809013\
    1 -49 49806666;14756743461791 -51 49806575;1310194269305 -47 49806573;1170647211595 -51 49\
    806572;7156766230129 -50 49806571;12570856629063 -51 49806570;-831564833841 -48 49806568;-\
    3886994267013 -51 49806567;-18285121347341 -51 49806543;-1208955036163 -49 49806538;-11684\
    18156313 -48 49806535;11894664077223 -50 49806479;-9528116802283 -51 49806477;366423029545\
    1 -50 49806475;31648514271899 -51 49806474;6740388430179 -50 49806471;125498091659 -51 498\
    06470;-18155443041781 -51 49806469;-16154540300595 -50 49806468;-2638105508257 -51 4980641\
    5;-7541266138851 -50 49806410;-5924568691835 -50 49806408;18757157370825 -51 49806407;3787\
    942381443 -50 49806406;508590528401 -46 49806404"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 907).take 409) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice002.rows).drop
        395).take 409 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.two 395 409
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice002.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 2048).take 512) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice004.rows.drop 0).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.one 0 512 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice004.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice011.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 921
    (certificateNumeral% "119846208990821057228676841861738184376135393329976679350493261738117\
    0587597834380547528534974848900758386288260080659390783711463723885838357908034935031824\
    4099129756381227160173157949942901603321168768465524357231395413700602987972836843779264\
    0941553492179380694695741442903101409632364803520718490806097322")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 907).take 409)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 2048).take 512)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-2996546296273 -49 49806403;586174170\
    77 -50 49806402;-29800198226417 -51 49806351;8148302823281 -50 49806349;1046944900149 -49 \
    49806347;15297407725255 -51 49806346;5417510653293 -50 49806343;748268150555 -51 49806342;\
    -28329203430345 -51 49806341;-481345088031 -45 49806340;20578716731609 -51 49806338;199792\
    586675 -48 49806337;-3174161490035 -50 49806336;6829894388213 -51 49804719;10668892652161 \
    -51 49804655;15715916039739 -51 49804623;-5531230511595 -50 49804621;-2009138321333 -49 49\
    804619;854689613267 -47 49804618;-4084907489771 -50 49804527;5712104063405 -51 49804525;87\
    15353049095 -50 49804524;13857451569391 -51 49804523;12338564740653 -51 49804522;379126875\
    8601 -50 49804520;2595276102521 -49 49804519;-2815726452467 -50 49804495;-7366451538665 -5\
    1 49804490;-2450120697835 -49 49804487;-1623552424705 -48 49804463;13650461187285 -51 4980\
    4461;1832305481701 -51 49804459;-1666091256063 -51 49804458;-3130361613241 -51 49804455;24\
    957613003705 -51 49804454;-10060527664547 -51 49804453;-356340393089 -47 49804431;-3000489\
    15557 -50 49804429;3583925623749 -50 49804427;16634138675011 -51 49804426;30479686975477 -\
    50 49804423;3425025236489 -49 49804422;25216497611955 -51 49804421;3873458474547 -51 49804\
    420;-781483685611 -51 49804367;11850456505421 -51 49804365;11295612226677 -51 49804364;-16\
    93814797839 -48 49804363;433835346179 -49 49804362;-2637946675745 -51 49804360;31235594452\
    51 -48 49804359;786671798479 -50 49804358;-11027207225171 -51 49804357;-2731338105231 -49 \
    49804356;3386829314541 -50 49804355;-1983554933635 -51 49804354;-4241956597091 -50 4980430\
    3;-2135419049787 -49 49804301;-7735041097703 -51 49804299;505812352545 -47 49804298;942883\
    6613295 -51 49804295;-7661917691237 -50 49804294;-2202557511125 -51 49804293;-232511995959\
    1 -49 49804292;-10182226644031 -51 49804290;-7659599228595 -50 49804288;11691123382933 -5\
    0 49798479;757306959565 -50 49798477;-1601701824013 -51 49798474;10033148761235 -51 497984\
    13;-96275889331 -49 49798410;1573010468479 -49 49798383;7338588698777 -50 49798381;1152920\
    3263247 -51 49798380;-2953943532291 -51 49798379;-12513186616323 -51 49798378;144705446560\
    21 -51 49798376;-538187166845 -49 49798375;-5336972697129 -50 49798351;5756317715935 -50 4\
    9798346;-187944135885 -49 49798344;13761304838191 -51 49798343;27205455259297 -51 49798287\
    \x3b30278398137847 -51 49798285;2629484095485 -50 49798284;-13532520998971 -51 49798283;26\
    636501311653 -51 49798282;10960030222349 -51 49798280;2837404895071 -50 49798279;325280029\
    89 -43 49798278;-824103747445 -48 49798277;10942095601527 -51 49798276;675617869899 -48 49\
    798223;-21230474506287 -50 49798218;-6696477881951 -49 49798216;-9048436106217 -51 4979821\
    5;1570357873775 -49 49798214;10088426343731 -50 49798212;-10507170590187 -51 49798210;3033\
    410587197 -51 49798159;-5864899573987 -51 49798157;940898775907 -48 49798156;-45688418040\
    7 -49 49798155;-6550332480465 -51 49798154;-1168078977961 -50 49798152;882163401963 -47 49\
    798151;2018767828321 -50 49798150;-6828748318171 -51 49798149;-14404006211887 -51 49798148\
    \x3b-16818627249895 -51 49798146;7457120919039 -51 49798145;8465531914963 -51 49798144;-26\
    96123206385 -50 49796527;574415695269 -51 49796463;-2426218666805 -50 49796431;-4251929061\
    111 -50 49796429;18504824418213 -51 49796427;3124935500911 -50 49796426;-4634031411655 -5\
    0 49796365;1574914837105 -51 49796363;-7966035699729 -50 49796362;-9601950141111 -50 49796\
    335;-4377927054905 -51 49796333;-4603823544983 -49 49796331;-344532773639 -48 49796330;-16\
    59333077667 -47 49796328;-8152774856407 -51 49796327;-4126717183539 -51 49796303;-30241717\
    90267 -50 49796298;-11413901714029 -50 49796296;-870545756707 -47 49796295;9694966646369 -\
    51 49796271;-15398729041847 -51 49796269;-5584733034055 -51 49796267;-11502253715947 -50 4\
    9796266;-2125701786053 -49 49796264;22774198150477 -51 49796263;-2473279503665 -51 4979626\
    2;3834523946277 -51 49796261;-2837953271287 -51 49796239;-3162771763451 -49 49796237;88042\
    76136797 -51 49796235;-32661918046073 -51 49796234;-3726613875739 -51 49796232;12188112746\
    353 -51 49796231;-8839900124931 -50 49796230;-12968877349269 -51 49796229;-2455689745035 -\
    50 49796228;-3284715722503 -49 49796175;7571516285539 -51 49796173;1215304766693 -48 49796\
    171;6270599071 -47 49796170;6388184349151 -51 49796168;-1942244890137 -50 49796167;4788459\
    808967 -51 49796166;-9431776952193 -50 49796165;-11643499647307 -51 49796164;452285915280\
    1 -51 49796162;-5278115452179 -50 49796111;35506456713 -47 49796109;2977158764667 -50 4979\
    6107;-846716386159 -48 49796106;694217464149 -50 49796104;10903161214855 -51 49796103;-526\
    8205208711 -51 49796102;-2807265452051 -50 49796101;-406165650541 -45 49796100;75856773673\
    49 -51 49796098;3494249321073 -50 49796096;-6085495764939 -51 49741135;18463554751365 -51 \
    49741133;-1862408951413 -48 49741130;7146623621107 -51 49741039;1054830282389 -50 49741037\
    \x3b2562862724213 -51 49741036;-24339537286533 -51 49741035;-21208975589 -46 49741034;1129\
    2687421697 -51 49741032;4485482164105 -51 49741031;8630274035353 -50 49740943;239732462532\
    5 -49 49740941;1176410638617 -47 49740939;19258838672781 -51 49740938;9957012195155 -51 49\
    740935;5168707617949 -50 49740933;593618958927 -51 49740932;8531843952653 -51 49740879;653\
    8866943317 -50 49740874;8232644280557 -50 49740872;-12132334992157 -50 49740871;-174656874\
    85173 -51 49740868;-1376402204151 -48 49740867;6602602589445 -51 49740866;17103710860775 -\
    51 49740815;3296675803325 -50 49740813;33053895300717 -51 49740811;-9640128743243 -51 4974\
    0810;-6787709032199 -51 49740807;4094889406399 -48 49740805;-62973097325 -48 49740804;1047\
    34222315 -48 49740802;903420040243 -48 49740801;800161277255 -49 49740800;-20865779141281 \
    -51 49739183;-8808274913207 -51 49739119;-2608282599491 -49 49739087;-901739831755 -51 497\
    39085;-5159456505521 -51 49739083;2901901290149 -51 49739082;19149203488705 -51 49738991;3\
    033088399925 -51 49738989;-264208627273 -49 49738988;-8870380878191 -51 49738987;-65101839\
    20681 -49 49738986;-12271324759919 -51 49738984;2177628893303 -51 49738983;1038458464479 -\
    50 49738927;7484088888085 -50 49738925;35534473833035 -51 49738923;-32192264437931 -51 497\
    38922;16602848231429 -51 49738919;-6140116135939 -51 49738917;22406703282497 -51 49738895;\
    -13870067453767 -50 49738893;-13187331090441 -51 49738891;220488494873 -48 49738890;756077\
    0320905 -50 49738887;-278687152585 -45 49738885;11330955563467 -51 49738884;-680337538529\
    1 -51 49738831;-6041481668109 -51 49738829;-11643650607439 -51 49738828;797766615909 -51 4\
    9738827;495871155995 -51 49738826;-2932236810333 -50 49738824;-788541350995 -47 49738823;-\
    5187708850093 -51 49738821;1087523766427 -50 49738820;4787256004387 -50 49738819;-52358069\
    08805 -51 49738818;-499252786761 -50 49738767;2896548244213 -49 49738765;1687919139151 -5\
    0 49738763;-6833093406467 -49 49738762;4316016614541 -51 49738759;-297452799811 -51 497387\
    57;-23640923892127 -51 49738756;-759298687795 -51 49738754;19898049117 -49 49738752;-50309\
    25401229 -49 49732943;-6356933118781 -51 49732941;477272885513 -51 49732938;1232628837877 \
    -47 49732877;-6103852742547 -50 49732874;8176915280117 -51 49732847;-8207165288493 -51 497\
    32845;-15669355444227 -51 49732844;-7517768339025 -50 49732843;19094625597629 -51 49732842\
    \x3b2028307286255 -49 49732840;-10628119955093 -51 49732839;135009072241 -45 49732751;2568\
    54279151 -46 49732749;-3907192625473 -51 49732748;-9437887925799 -49 49732747;-11637778760\
    107 -50 49732746;18024350839853 -51 49732744;-58496660312623 -51 49732743;-8681988710823 -\
    50 49732741;-34003138276737 -51 49732740;-1242019966529 -50 49732687;-1206276661097 -48 49\
    732682;-5903534961347 -50 49732680;-17549197028669 -51 49732679;75385488967 -50 49732676;-\
    14843970240199 -51 49732674;12385341574233 -51 49732623;5262067436463 -51 49732621;7065884\
    060663 -51 49732620;18234901891 -42 49732619;3044669982733 -51 49732618;-2653459312739 -4\
    9 49732616;-2537095006215 -49 49732615;32218990692869 -51 49732613;-575465234951 -47 49732\
    612;-13989781177317 -51 49732610;-83629848979 -45 49732609;2191936466241 -51 49732608;2917\
    728150783 -50 49730991;7345235589171 -51 49730927;-7256048667231 -50 49730895;-47409069714\
    61 -51 49730893;6723472825175 -50 49730891;-571390438653 -49 49730890;7590902148925 -50 49\
    730829;3358991772667 -50 49730827;-2327702400041 -49 49730826;-11295616192959 -51 49730799\
    \x3b994750306113 -51 49730797;6029895339823 -50 49730795;4064450403587 -51 49730794;-46828\
    2523089 -51 49730792;-13370290720311 -51 49730791;2817977590699 -49 49730735;908253309713\
    9 -50 49730733;15021918709307 -50 49730731;8919143873515 -50 49730730;4371139006009 -51 49\
    730728;5346617260299 -49 49730727;2284426394797 -49 49730725;5442153103475 -51 49730703;41\
    249915431581 -51 49730701;3252268443847 -48 49730699;-5032763539263 -50 49730698;-16210741\
    05773 -47 49730696;18633516833829 -51 49730695;6627460664709 -50 49730693;-719959356133 -4\
    6 49730692;13327830302953 -51 49730639;-17957884019185 -51 49730637;-8862626863879 -50 497\
    30635;347292381091 -46 49730634;2304806831659 -50 49730632;-3681016088967 -49 49730631;518\
    005395919 -50 49730629;3918270675521 -49 49730628;-218732138079 -50 49730626;-377992751743\
    5 -51 49730575;-56185359969 -48 49730573;-9524868950395 -51 49730571;-4158352674923 -48 49\
    730570;14601212971 -48 49730568;-5359944742499 -51 49730567;-13122819034345 -51 49730565;-\
    2287405876681 -48 49730564;-592399592295 -47 49730562;-4207460237979 -50 49730560;-1267857\
    883937 -51 49282351;254399929075 -51 49282349;-4748823837873 -51 49282345;-496485060151 -5\
    1 49282287;-1163442556279 -47 49282285;9649958888415 -51 49282284;13359746806729 -51 49282\
    283;-4824771269911 -51 49282281;1413669020253 -49 49282280;-1013155535439 -48 49282279;-58\
    028162943 -46 49282255;-44091897293 -48 49282249;3634788671319 -51 49282247;1563095270515 \
    -50 49282223;-4422432430923 -51 49282217;9436101042183 -49 49282215;-4524363221553 -50 492\
    82214;-27421933557 -48 49282213;163853557491 -47 49282191;-39239393891329 -51 49282185;179\
    8677751641 -49 49282183;643403461923 -50 49282182;21897631589633 -51 49282181;739853094482\
    5 -51 49282180;-8290536615177 -50 49282127;18228486724375 -51 49282121;-1588460528397 -48 \
    49282120;-7080470151645 -51 49282119;1219652101211 -50 49282118;-307057632215 -45 49282117\
    \x3b-15017342962779 -51 49282116;-5602943242105 -51 49282115;2925208622219 -50 49282114;41\
    719693946949 -51 49282063;242481843891 -51 49282061;1782004318629 -50 49282059;80057307894\
    97 -51 49282057;-925880569439 -50 49282055;177963408989 -49 49282054;-22985250117479 -51 4\
    9282053;-18101911519535 -51 49282052;-13944920716285 -51 49282050;-4033602165149 -51 49282\
    049;4842769023229 -51 49282048;1209391239611 -50 49280431;-14039853236395 -51 49280367;165\
    7048229437 -51 49280303;-2475281051829 -49 49280301;-39542583951 -48 49280299;533926421426\
    1 -51 49280297;6909883212531 -50 49280239;-23818610822509 -51 49280237;-1771120256407 -50 \
    49280236;-2124081766459 -51 49280235;-1273046875523 -50 49280233;16763778827783 -51 492802\
    32;18739914733891 -51 49280231;-1245304314901 -49 49280207;-5242444248519 -51 49280201;-15\
    2237735003 -48 49280199;-3527850810371 -51 49280175;13944356500107 -51 49280173;4346234250\
    331 -51 49280171;-10639516948235 -50 49280169;2404330764425 -51 49280167;3716300117931 -5\
    1 49280166;-13458580030395 -50 49280165;3904889281985 -51 49280143;-2337761659199 -49 4928\
    0141;-7682933896991 -50 49280139;2004776097433 -50 49280137;9161311295645 -49 49280135;164\
    6340974013 -51 49280134;24233037199897 -51 49280133;8975239009831 -51 49280132;-5394102708\
    819 -51 49280079;3168081652477 -49 49280077;4222169544083 -50 49280076;-3826909976073 -50 \
    49280075;-21256674287383 -51 49280073;-15385673188469 -51 49280072;7094619556671 -51 49280\
    071;-5434345449375 -51 49280070;-2763428942821 -51 49280069;780174472327 -47 49280068;1254\
    31613659 -46 49280067;12418561432029 -51 49280066;-9894274174737 -50 49280015;-10028072771\
    97 -48 49280013;-6165406568889 -51 49280011;-3902826944971 -50 49280009;-20306357946351 -5\
    0 49280007;2674033365203 -50 49280006;4930071246547 -49 49280005;-42582509677761 -51 49280\
    004;9925825601999 -51 49280002;3816786192639 -49 49280000;-16314875739591 -50 49274159;-47\
    55540158129 -50 49274157;-1559315562023 -51 49274153;-46652371435 -42 49274125;-2151177957\
    015 -51 49274121;-2586851581789 -48 49274095;242349081189 -51 49274093;-2257967236243 -48 \
    49274092;100500279459 -45 49274091;-7835611158507 -51 49274089;-6320150232369 -50 49274088\
    \x3b12278145034211 -51 49274087;11619296071255 -51 49274063;-2486619340737 -51 49274057;61\
    19199203623 -51 49274056;-4718474768755 -49 49274055;4401251472433 -51 49274031;2750737822\
    359 -49 49274025;5345689060231 -51 49274024;8010710655429 -49 49274023;-10288223195345 -5\
    1 49274022;1734062836645 -48 49274021;-5055306620677 -49 49273999;36650210977 -45 49273993\
    \x3b9849232854687 -51 49273992;3606357131997 -51 49273991;1360400195935 -51 49273990;19295\
    04386851 -49 49273989;324128101419 -49 49273988;-3523102203453 -50 49273935;707254671851 -\
    51 49273929;1850385670851 -51 49273928;12150238415743 -50 49273927;-5153319147881 -51 4927\
    3926;-25991612408913 -51 49273925;9681614562621 -51 49273924;3039976929971 -49 49273922;52\
    360146403625 -51 49273871;-1191848322923 -51 49273869;16879650906207 -51 49273868;-1190442\
    7473351 -51 49273867;-1993389483263 -49 49273865;1666978398189 -50 49273864;-110705034414\
    3 -51 49273863;8569671334097 -51 49273862;-1963311534129 -47 49273861;-431209722597 -51 49\
    273860;12921921573779 -51 49273858;3847235746553 -51 49273857;107986421445 -47 49273856;-2\
    300918523245 -50 49272239;1808026226991 -51 49272175;-1077057761693 -51 49272111;-36539553\
    23411 -49 49272109;-4777975688951 -51 49272107;-1913670466967 -50 49272105;-1089596477472\
    7 -50 49272077;2118395587613 -51 49272075;3717711839351 -48 49272073;-2089166873665 -51 49\
    272047;-11032827522685 -51 49272045;-10697229803299 -51 49272043;15919573665313 -51 492720\
    41;-3277485978687 -51 49272040;-13689753980541 -51 49272039;-4996533390935 -50 49272015;14\
    48806686071 -49 49272009;6803736315839 -51 49272008;-7702250633711 -51 49272007;-114763450\
    62735 -51 49271983;9196472498031 -51 49271981;1025445706789 -51 49271979;1335415516187 -5\
    0 49271977;30167362872737 -51 49271976;-3118619134011 -50 49271975;14391721416543 -51 4927\
    1974;12877281192311 -51 49271973;2810190861693 -51 49271951"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 1316).take 465) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice003.rows).drop
        292).take 465 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.two 292 465 (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice003.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 2560).take 512) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice005.rows.drop 0).take
        512 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.one 0 512 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice005.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice011.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 977
    (certificateNumeral% "119846208990821059686326227861869125055930338611874319107153709431913\
    4718529277468352368425314446776235978905218267990991570248277466409988284788918944950804\
    4751210481104408558420471595269432898325169539296234285940169810060919296261226618235888\
    7982401139076994074599935233900629463874602950830466043608738474")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 1316).take 465)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 2560).take 512)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "8525642596547 -51 49271949;5207052971\
    727 -50 49271947;3759011244375 -51 49271945;-25256451937 -45 49271944;-602014076089 -50 49\
    271943;1464571453711 -50 49271942;-39180355703 -51 49271941;808354270571 -47 49271940;-459\
    3766053791 -50 49271887;-7600028965093 -51 49271885;-5389536762549 -50 49271883;-437942194\
    2313 -50 49271881;1288183881197 -50 49271880;-21990129110931 -51 49271879;-4863966931001 -\
    51 49271878;-3273884678283 -51 49271877;-789013571955 -51 49271876;-92221412767 -50 492718\
    74;-6164728202183 -50 49271823;-9734476157187 -51 49271821;-383188865919 -51 49271819;9599\
    622429911 -51 49271817;-4013089517073 -49 49271816;-559952108417 -48 49271815;118992682862\
    3 -50 49271814;751256365721 -46 49271813;5127213611345 -51 49271812;-1309458512305 -48 492\
    71810;-6850840269747 -50 49271808;-339419048923 -48 49216815;-1061681012717 -47 49216813;-\
    90412392279 -48 49216809;-1401933420995 -51 49216751;2179480741681 -50 49216749;-127850472\
    51529 -51 49216748;-1831121790835 -51 49216747;-10315890178263 -51 49216745;937981648579 -\
    51 49216744;2109477466587 -51 49216743;6250549809345 -50 49216687;-11001722869651 -50 4921\
    6681;-1404993977447 -50 49216679;-2515604029021 -51 49216677;147242995629 -45 49216655;-31\
    021420095 -43 49216649;-7104574558969 -50 49216647;-29725941807965 -51 49216645;5215033281\
    8177 -52 49216644;2753348179403 -48 49216591;2761292754483 -50 49216585;3379211433819 -49 \
    49216584;-16310183562361 -51 49216583;17575790837571 -49 49216581;4873644461977 -50 492165\
    80;-3382314932969 -49 49216579;-28335659804351 -51 49216578;7128720194419 -51 49216527;192\
    74718113071 -51 49216525;10352859684091 -51 49216523;270865009197 -48 49216521;93692851910\
    3 -49 49216519;3577297316731 -51 49216517;13935915709767 -50 49216516;5805402476141 -49 49\
    216514;2522545854703 -48 49216513;78417444362285 -52 49216512;3520219038427 -50 49214895;8\
    378490072311 -50 49214831;-2985640925455 -49 49214767;6086009694711 -51 49214765;222394948\
    12813 -51 49214763;6903302946027 -51 49214761;14727139387391 -51 49214703;44795876212113 -\
    51 49214701;10848984422423 -51 49214700;2902346903895 -51 49214699;-13528698217775 -51 492\
    14697;1207607589607 -49 49214696;-1659266629203 -48 49214695;-18984028094589 -51 49214639;\
    -1061918961945 -50 49214637;569186869079 -46 49214635;9144510371573 -51 49214633;210196685\
    71799 -51 49214631;1865277205323 -50 49214629;-545443836671 -48 49214607;12657713328201 -5\
    1 49214605;8731760063155 -51 49214603;-7048587740947 -50 49214601;9860156426977 -50 492145\
    99;8017179764493 -51 49214597;-6787803024989 -51 49214596;-99040841657 -50 49214543;745388\
    079243 -48 49214541;2282289731493 -51 49214540;-4013834500379 -50 49214539;1451113602979 -\
    50 49214537;1985794460217 -49 49214536;-6735784535363 -49 49214535;22098660100219 -50 4921\
    4533;3692609506031 -50 49214532;7082772360133 -51 49214531;4795982664549 -50 49214530;-436\
    7631940233 -51 49214479;1100926395881 -51 49214477;-8481417758581 -49 49214475;11492056498\
    33 -51 49214473;-2663522609969 -50 49214471;-12924571898353 -51 49214469;-696149862917 -4\
    9 49214468;580707237871 -45 49214466;4883207977843 -51 49214464;11685779708997 -51 4920862\
    3;4407311718219 -50 49208621;815288609625 -47 49208617;-939341561211 -47 49208589;-1552819\
    6286631 -50 49208585;8106954267287 -50 49208559;-54832776580369 -51 49208557;-823500870992\
    1 -51 49208556;2260714258543 -51 49208555;-24071226385691 -51 49208553;10241202349957 -51 \
    49208552;-2720306080601 -50 49208551;20544949933 -44 49208495;4216542118295 -50 49208489;-\
    28162893877387 -51 49208488;-4007644177541 -51 49208487;-23640532171967 -50 49208485;38095\
    65522109 -50 49208463;-146129990817 -47 49208457;1491153846677 -50 49208456;2568025876755\
    7 -50 49208455;2324698929693 -51 49208453;7266599171437 -50 49208452;7488081044893 -50 492\
    08399;-37018463427703 -51 49208393;17319574559605 -51 49208392;-7786676038479 -50 49208391\
    \x3b20372380713457 -51 49208389;893768691627 -47 49208388;-4855862415601 -51 49208386;3207\
    3561651627 -51 49208335;8567407411679 -51 49208333;-8850356653463 -49 49208332;48334857646\
    1 -46 49208331;2626113497745 -48 49208329;6207879421941 -48 49208328;1231505435637 -49 492\
    08327;421861193251 -45 49208325;2984383970199 -49 49208324;5572662763193 -51 49208322;-977\
    3204566335 -50 49208321;28569774742979 -51 49208320;5888152115049 -50 49206703;78475178590\
    5 -50 49206639;2413598918313 -49 49206575;6911313172455 -50 49206573;2160275880683 -49 492\
    06571;8897794659371 -50 49206569;16927451149867 -51 49206541;-3071302041643 -51 49206539;6\
    126969480145 -51 49206537;-13835442141083 -51 49206511;3063155484389 -51 49206509;-1325065\
    362353 -48 49206507;364737914621 -51 49206505;8822908142763 -51 49206504;6953519109047 -5\
    1 49206503;-869215572783 -51 49206447;24222957223483 -51 49206445;-18449280950997 -51 4920\
    6443;-1704625192301 -49 49206441;2717933287937 -50 49206440;-34211515258101 -51 49206439;1\
    1444175489839 -50 49206437;22022154827063 -51 49206415;-1411767201085 -51 49206413;-199250\
    69943019 -51 49206411;786077713055 -50 49206409;-1519918019419 -50 49206408;2106488810817\
    9 -51 49206407;528745202761 -46 49206405;3052686775473 -51 49206404;-4154461817651 -49 492\
    06351;12863133913323 -51 49206349;-5197721164361 -50 49206347;-490696293817 -50 49206345;-\
    3543582863205 -50 49206344;-5687424152867 -49 49206343;-11397391637737 -50 49206341;-48656\
    37012931 -50 49206340;-1443129422445 -49 49206338;26260655091161 -51 49206287;912241089872\
    3 -51 49206285;-1355800118939 -50 49206283;7084570064993 -51 49206281;-2063656285827 -50 4\
    9206280;97037606041 -50 49206279;-3854469380749 -48 49206277;-784475108125 -51 49206276;44\
    73349935177 -50 49206274;6926362065433 -50 49206272;11879056704021 -51 49204525;4095499146\
    1463 -51 49204521;420981786255 -48 49204461;-793116978987 -48 49204460;5760930890101 -51 4\
    9204457;152982899541707 -52 49204456;-48143211637459 -51 49204393;3609587336873 -47 492043\
    91;91762296800023 -52 49204389;-1499714052543 -50 49204361;-18472184227629 -51 49204359;63\
    15134590109 -51 49204357;20666647714997 -51 49204356;-22858958130015 -51 49204237;-8226788\
    536621 -50 49204235;-14221316459715 -51 49204233;5324510488231 -48 49204231;3980351958134\
    9 -51 49204229;-4911610209643 -51 49204228;-1746857286017 -50 49204225;55294288112153 -51 \
    49204224;-1303363198025 -51 49200431;998637405383 -48 49200367;3086363370771 -49 49200365;\
    11332423848289 -51 49200364;3414996977667 -51 49200363;-4859786215137 -49 49200361;8977668\
    706941 -51 49200360;-139923217375 -51 49200359;-662888231721 -51 49200303;-52924743325 -5\
    1 49200297;-6418785517629 -49 49200295;91633820431 -46 49200293;5608951142399 -50 49200207\
    \x3b-325923314595 -49 49200201;8274839571239 -50 49200200;-27560429967629 -51 49200199;-26\
    41608502353 -48 49200197;3526900027865 -51 49200195;1944773674223 -49 49200194;-5544774066\
    239 -50 49200143;-5045831623633 -49 49200141;42847808145727 -51 49200139;-4655365621853 -5\
    1 49200137;14042358416851 -51 49200135;-2703021213639 -48 49200133;1169181013831 -48 49200\
    130;1398411808565 -51 49200129;128137522985 -51 49200128;-2714568177383 -50 46136751;25353\
    45494245 -50 46136749;-11175686824197 -50 46136685;-1301085095239 -48 46136683;10230500843\
    89 -49 46136493;-2359582731097 -51 46136491;-3891437661721 -51 46136490;6834427175587 -50 \
    46136485;-2503113133157 -49 46136431;3318297051721 -49 46136429;16665885927681 -51 4613642\
    7;6526603978787 -51 46136426;17127525465479 -51 46136425;255634144797 -47 46136424;-270826\
    97196365 -51 46136421;5895724753291 -50 46136420;-840169416705 -49 46136419;-4306331380018\
    1 -51 46136367;4362626664845 -51 46136365;-15016484466815 -50 46136363;3779543840399 -51 4\
    6136362;-15553405641713 -50 46136361;21173548685561 -51 46136360;292790668883 -51 46136359\
    \x3b-3676627579997 -51 46136358;4215806727299 -49 46136357;-7617160910655 -49 46136356;924\
    6273636679 -51 46136355;-7022369272417 -51 46136354;6700604861639 -51 46136353;-2367301558\
    305 -48 46136333;-5422954243097 -50 46136331;7976942814125 -51 46136325;546832500809 -48 4\
    6136323;7344068605719 -50 46136321;3650635086749 -51 46135727;-2757256279153 -51 46135725;\
    6765026616217 -51 46135661;-5276934535379 -50 46135659;-1398790737355 -47 46135469;-257416\
    2724231 -51 46135467;3901966116673 -50 46135466;-8249572278439 -51 46135461;4772651910419 \
    -50 46135407;-7836112688645 -51 46135405;37827868772129 -51 46135403;-10901556776033 -51 4\
    6135402;2414874480129 -51 46135401;-999950465769 -49 46135400;19152476799197 -51 46135397;\
    -1879097797559 -50 46135396;503622053817 -50 46135395;-2668575715729 -50 46135343;-1717032\
    957237 -49 46135341;1322151356779 -50 46135339;-17612519928911 -50 46135338;3194939560053 \
    -48 46135337;3846259704217 -49 46135336;14344943787871 -51 46135335;7755661549083 -51 4613\
    5334;671474338847 -49 46135333;19756057673659 -51 46135332;-1279137381811 -48 46135331;-22\
    75454749665 -51 46135330;-466224477755 -48 46135329;-1382304249791 -51 46005743;3276216356\
    189 -51 46005679;-4358694850837 -51 46005677;-14641784539577 -51 46005615;-2636004444691 -\
    51 46005613;7258752584345 -50 46005611;-2966677707249 -51 46005583;5774529127133 -51 46005\
    581;234307612985 -48 46005579;-3497357727651 -51 46005551;-2536512829869 -50 46005549;-144\
    75720205613 -51 46005547;-3476860537567 -51 46005519;1813167618009 -51 46005517;-370199697\
    5521 -51 46005515;3569521373455 -49 46005455;-3605206821387 -51 46005453;-60654121575 -49 \
    46005451;42627937927709 -51 46005423;11531583312621 -50 46005421;30643660776543 -51 460054\
    19;-16274506434115 -51 46005418;-1454273059173 -49 46005417;2947698933005 -50 46005416;-45\
    8546852781 -47 46005414;10153427665337 -51 46005413;-13247646944587 -51 46005391;-31097973\
    97233 -51 46005389;-1563103021625 -50 46005387;353348343935 -49 46005386;-14222245981 -43 \
    46005385;4916462314759 -51 46005384;-5246629478723 -49 46005382;1714190123383 -50 46005381\
    \x3b-19699561276181 -51 46005380;7054927132407 -50 46005359;4010270628291 -50 46005357;-92\
    82380727329 -51 46005355;-8390034544197 -51 46005354;139852219749 -48 46005353;35276271829\
    19 -51 46005352;2196840854003 -51 46005350;-2185477883101 -49 46005349;19396991121 -46 460\
    05348;2250319059355 -49 46005347;-9566844612875 -51 46005327;807854763061 -51 46005325;-34\
    73026712889 -51 46005323;13463811088977 -51 46005322;1282684521295 -49 46005321;-164323239\
    5057 -50 46005320;-9903750849931 -51 46005318;-115608398177 -47 46005317;-9774829286715 -5\
    1 46005316;6165115162259 -50 46005315;-5145293261903 -50 46005314;5730691986947 -50 460052\
    95;-1083603601559 -50 46005293;-7689757267649 -50 46005291;-995123712525 -50 46005290;-217\
    3122778223 -50 46005289;-819565101659 -49 46005288;3037138666873 -50 46005286;-11841669678\
    419 -50 46005285;7300048156761 -50 46005284;5331159312857 -51 46005283;-5995945200197 -50 \
    46005282;-216427787011 -48 46005281;-9064736077 -45 46005263;6232491346825 -51 46005261;15\
    81216597087 -49 46005259;-18036817205695 -51 46005253;266246537329 -50 46005252;-297332284\
    5373 -51 46005251;-8041190128129 -51 46005250;8601830569215 -50 46005249;217950295767 -45 \
    46004719;1784407053713 -48 46004655;-9920074083925 -51 46004653;21488759898591 -50 4600459\
    1;-25070598145915 -51 46004589;-8357336199581 -51 46004587;10439325166705 -50 46004559;990\
    3787104791 -51 46004557;11075029020985 -51 46004555;4800418361175 -50 46004527;55899699363\
    71 -51 46004525;2854839140175 -50 46004523;16506003887187 -51 46004495;2395303634549 -50 4\
    6004493;11048728030111 -50 46004491;6968357430421 -50 46004431;-6687475006189 -51 46004429\
    \x3b2303475658277 -51 46004427;-16575541236025 -50 46004399;-23491280229 -42 46004397;-431\
    948441313 -48 46004395;20792378854827 -51 46004394;286794942391 -46 46004393;-860655082582\
    9 -51 46004392;7667859272251 -50 46004390;6597742160325 -50 46004389;-34737067110077 -51 4\
    6004367;7259049555521 -50 46004365;8523959333803 -51 46004363;-537999083005 -46 46004362;-\
    6632076143073 -51 46004361;-292880676993 -49 46004360;-1318310157715 -50 46004358;-9681154\
    167363 -51 46004357;119670581969 -50 46004356;-10821634667947 -49 46004335;2278532739515 -\
    51 46004333;20346045158091 -51 46004331;-12432844050707 -51 46004330;-1263761366125 -47 46\
    004329;-633615307 -41 46004328;955566759023 -49 46004326;7114336262193 -50 46004325;-29213\
    433451199 -51 46004324;293033532593 -50 46004323;2134639873589 -51 46004303;-554399222288\
    3 -49 46004301;-15890899354565 -50 46004299;-293567606285 -51 46004298;-5740385841303 -51 \
    46004297;3579169336493 -50 46004296;1291595436125 -49 46004294;8599869002705 -51 46004293;\
    -18402150246555 -50 46004292;3450875911567 -50 46004291;2030939947657 -50 46004290;-104768\
    27671363 -49 46004271;-11613402886431 -50 46004269;-3530162500065 -48 46004267;-1395815408\
    0179 -51 46004266;5807692452827 -51 46004265;1103633046991 -50 46004264;3488473223039 -51 \
    46004262;2319918616015 -47 46004261;25695504722097 -51 46004260;-517330883375 -50 46004259\
    \x3b-17680282021315 -51 46004258;1221887723491 -51 46004257;2239591194697 -49 46000559;-10\
    867181133 -41 46000557;13005039284511 -50 46000495;-5545728341053 -50 46000493;-3087285981\
    8435 -51 46000491;34422085480345 -51 46000303;5278825243755 -49 46000301;-37641127095943 -\
    51 46000299;207541487201 -47 46000271;22788761183993 -50 46000269;13610757915641 -49 46000\
    267;4258969702923 -49 46000266;3952631187065 -50 46000265;2695066874901 -50 46000261;-1126\
    310113721 -50 46000260;7766934735903 -51 46000237;6113112593063 -48 46000235;108515616398\
    9 -51 46000234;-1780265190443 -48 46000233;1553063930917 -49 46000229;-24087835792233 -51 \
    46000228;12914919604549 -51 46000175;16485640679169 -51 46000173;-24178609822165 -51 46000\
    171;-354816228903 -46 46000170;52876235707047 -51 46000169;6043015303613 -51 46000168;-404\
    3542470319 -50 46000166;-10890706808991 -51 46000165;-4196918535891 -50 46000164;261836823\
    3201 -48 46000163;16270008296817 -51 46000161;9737008919969 -51 45940143;-2796299799043 -5\
    1 45940141;-9800069947481 -51 45940077;157262847191 -48 45940075;261971044987 -48 45940045\
    \x3b8327442451083 -51 45940043;-2130984739029 -49 45939983;3108490413815 -51 45939981;-643\
    0437958631 -50 45939979;9963262426789 -51 45939885;4897427046103 -50 45939883;43074213061 \
    -50 45939882;1784807806045 -50 45939880;-3420332745121 -51 45939877;-352575715265 -50 4593\
    9823;5468021349867 -51 45939821;-12146686647731 -51 45939819;9925031373887 -50 45939818;-5\
    110295235663 -50 45939817"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 1781).take 339) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice004.rows).drop
        245).take 339 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.two 245 339 (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice003.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice004.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 3072).take 393) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice006.rows.drop 0).take
        393 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.one 0 393
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice006.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice011.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 732
    (certificateNumeral% "737512230935593221893327971766490413544630524175023926087195469378286\
    4932757355051886560166034877140215990100291399632619889818053034833298643767765757928966\
    4336401508770221216484480238155701396997155988810204262901839833153113030157849010306341\
    73410106051848512589434224788360918632629854922743872648275621")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 1781).take 339)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 3072).take 393)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-2180045309039 -51 45939816;-65230305\
    59133 -51 45939813;-2184347638095 -50 45939812;-3969984164961 -51 45939811;8373395500081 -\
    51 45939759;7778660274895 -51 45939757;-2851438186503 -49 45939755;2725980534379 -48 45939\
    754;3394987994725 -51 45939753;1796712221533 -51 45939752;-3929369229737 -51 45939749;-119\
    26397705 -41 45939748;-26682379640041 -51 45939747;2799703938059 -49 45939746;-58908167682\
    19 -51 45939745;-1448339891917 -50 45939725;-6628102734861 -51 45939723;461800557315 -50 4\
    5939717;-842240474773 -48 45939715;-125662657893 -46 45939713;669783594649 -47 45939119;17\
    524915570737 -51 45939117;5716744470707 -50 45939053;295646018169 -51 45939051;17229329693\
    35 -48 45939021;9481290932533 -51 45939019;1969297025177 -51 45938959;6811814433 -44 45938\
    957;-10451355561 -48 45938955;-2309992820447 -49 45938861;-10391855178429 -51 45938859;716\
    874119933 -49 45938858;-4272318813449 -49 45938856;3373302754375 -51 45938853;251469599445\
    9 -51 45938799;3323784230359 -51 45938797;-7058943947759 -51 45938795;-6305995325261 -49 4\
    5938794;10625293393813 -51 45938793;-7629482116041 -51 45938792;1254192260083 -49 45938789\
    \x3b2804033437667 -51 45938788;-5737937751945 -50 45938787;-12925274180375 -50 45938735;-6\
    431046207269 -50 45938733;-5259975208217 -51 45938731;12084292437637 -51 45938730;-8654238\
    559839 -51 45938729;3426235612273 -51 45938728;-5547670958153 -50 45938725;-5980475792267 \
    -51 45938724;10434671394701 -50 45938723;-95695944077 -50 45938722;3227073985277 -50 45938\
    721;14542236728501 -51 45612527;-29496374547369 -51 45612463;5329055005539 -50 45612461;-5\
    095783286327 -51 45612399;-871462673 -37 45612397;-27274663763239 -51 45612395;-3615017399\
    579 -51 45612367;-249074809227 -50 45612365;6310486613655 -50 45612363;4777960051265 -50 4\
    5612362;-22096455332033 -51 45612303;13274256202049 -50 45612301;25961451902679 -51 456122\
    99;-1934362670515 -47 45612298;22292154624483 -51 45612296;2823955451247 -50 45612271;1171\
    3662661789 -49 45612269;2972958853147 -48 45612267;37179066209685 -51 45612266;-1362940543\
    7815 -50 45612264;-8542125054203 -50 45612263;-14483614296945 -50 45612239;-6776271841485 \
    -51 45612237;12973875447199 -50 45612235;2048090610299 -49 45612234;-733782652531 -51 4561\
    2232;-15532799403609 -51 45612231;-974149326491 -50 45612230;4593318228145 -49 45612207;66\
    72245018053 -49 45612205;2987198315013 -49 45612203;-11235190823433 -50 45612202;347346584\
    41745 -51 45612200;-35047148556321 -51 45612199;3963468658947 -49 45612198;663688153383 -5\
    1 45612197;3630999073893 -50 45612175;-52145140870771 -51 45612173;5572566888387 -51 45612\
    171;29039825693447 -51 45612170;3135128166523 -49 45612168;3455682681839 -50 45612167;-203\
    84794369731 -51 45612166;-2706451631901 -49 45612165;-14454779022293 -51 45612164;-1437739\
    8899429 -51 45612143;33983635268915 -51 45612141;-1069582049795 -50 45612139;613945150565 \
    -48 45612138;52537183897033 -51 45612136;-11285290958667 -49 45612135;-1377263047913 -48 4\
    5612134;4612212548513 -51 45612133;7026683113243 -50 45612132;-271647689749 -46 45612131;1\
    075309322069 -49 45612111;-6789253282757 -51 45612109;677166379965 -47 45612107;-374074687\
    51907 -51 45612106;-9259970806091 -50 45612104;2856673878451 -51 45612103;-74082254841 -4\
    4 45612102;-55659382571 -45 45612101;12693376774717 -51 45612100;-35649530937541 -51 45612\
    099;15083233591465 -51 45612098;-54186671112991 -51 45612079;193399458797 -45 45612077;-41\
    519871113695 -51 45612075;2407119554491 -49 45612074;-663352810151 -47 45612072;1898577554\
    449 -49 45612071;9186644536043 -51 45612070;565665175813 -45 45612069;-19502640157597 -51 \
    45612068;-7072757609073 -49 45612067;-1579169524347 -48 45612066;3636679294857 -49 4561206\
    5;-32462955405619 -50 45612047;-1937446873751 -51 45612045;10584901064251 -51 45612043;316\
    0470254417 -49 45612042;-202352140123 -47 45612040;-579493233887 -49 45612039;384155533567\
    3 -51 45612038;-5529240766793 -49 45612037;-10646567418103 -49 45612036;-3770827185329 -5\
    1 45612035;1293438819585 -49 45612034;29669167881627 -51 45612033;-3926000554043 -50 45612\
    032;-14517207116487 -51 45611503;1959802177125 -48 45611439;10379031366465 -51 45611437;26\
    064070867787 -51 45611375;1811559654473 -50 45611373;482262334335 -48 45611371;-1058348943\
    7949 -51 45611343;-2474090000049 -48 45611341;-4386918782357 -50 45611339;1964627809007 -5\
    0 45611338;-3948221880617 -49 45611279;9385513937373 -50 45611277;9047992944841 -50 456112\
    75;1558723116897 -48 45611274;2250918912079 -50 45611272;-160988447151 -44 45611247;228705\
    56652425 -51 45611245;-2657195070595 -50 45611243;-3732697373159 -51 45611242;-71230861462\
    9 -51 45611240;-4185392951849 -50 45611239;891853908311 -48 45611215;-32046897018173 -51 4\
    5611213;-797719498559 -50 45611211;-38666016729 -44 45611210;1611730208119 -48 45611208;16\
    043043902855 -50 45611207;2884745815805 -50 45611206;2874433884791 -48 45611183;6846717677\
    31 -49 45611181;-6368965659009 -51 45611179;-568332928389 -49 45611178;701242625803 -49 45\
    611176;-4042025412903 -51 45611175;-14359671908397 -51 45611174;-4174034876549 -49 4561117\
    3;-27221554601149 -51 45611151;165010109059 -47 45611149;2910442796037 -49 45611147;-83588\
    48861037 -51 45611146;2414874480129 -51 45611144;5961924532931 -51 45611143;1929160511319 \
    -51 45611142;13705200585051 -51 45611141;108365712115 -49 45611140;10872305179529 -51 4561\
    1119;13373213335047 -51 45611117;-18444473927989 -51 45611115;-21547955109443 -50 45611114\
    \x3b1366820903963 -50 45611112;3076990715241 -51 45611111;-33237662985025 -51 45611110;986\
    7922329339 -50 45611109;-1834205932529 -49 45611108;503622053817 -50 45611107;-72351100506\
    09 -50 45611087;2997762115071 -51 45611085;8733994639647 -51 45611083;2638181288225 -48 45\
    611082;-6801342185265 -51 45611080;-17249709823449 -50 45611079;-12450434172719 -51 456110\
    78;9209597733167 -51 45611077;1719170769089 -49 45611076;32775862767383 -51 45611075;11835\
    918548813 -51 45611074;-17152307522491 -50 45611055;-2624922656053 -49 45611053;3293552437\
    899 -51 45611051;-18056628044893 -51 45611050;-9631562263181 -51 45611048;15211196347719 -\
    50 45611047;108296320539 -43 45611046;-1779186249345 -51 45611045;2486694786351 -49 456110\
    44;-22961751809517 -51 45611043;-12061140532915 -51 45611042;6937362268797 -51 45611041;-5\
    611202267215 -50 45610479;1336466817275 -50 45610415;2997789896961 -48 45610351;-848646759\
    571 -50 45610349;-775731374227 -50 45610347;28892166171471 -50 45610319;-13422084427339 -5\
    1 45610317;-10319543732529 -50 45610315;34382000138923 -51 45610314;-1176579131513 -51 456\
    10255;-4120097786117 -50 45610253;1096603931059 -47 45610251;5058767931769 -51 45610250;-2\
    228972146661 -51 45610248;-529071133071 -51 45610223;-21886909929891 -51 45610221;57345817\
    66787 -49 45610219;18452060646703 -51 45610218;5634340694363 -50 45610216;5295558863577 -5\
    1 45610215;-4108127063175 -49 45610191;-14626635242893 -50 45610189;-7112796448619 -51 456\
    10187;-11936690287089 -51 45610186;-2150563576627 -48 45610184;18388630987419 -51 45610183\
    \x3b5580279324481 -50 45610182;-34575323353149 -51 45610159;-13960240703169 -51 45610157;4\
    364552765865 -51 45610155;-7236177052657 -51 45610154;-15446897860203 -51 45610152;2540368\
    144869 -51 45610151;17886889357611 -51 45610150;-22228839628769 -51 45610149;-195261429062\
    3 -51 45610127;194911740441 -49 45610125;3583925623749 -50 45610123;7244049588135 -51 4561\
    0122;2734294713761 -48 45610120;15416908793565 -49 45610119;8548593820487 -51 45610118;280\
    36282295705 -51 45610117;14025767639559 -51 45610116;4361557210593 -51 45610095;-719606451\
    6609 -49 45610093;4233078509713 -49 45610091;3208386708547 -51 45610090;8127103129283 -51 \
    45610088;10306276293797 -50 45610087;-1945701910981 -51 45610086;-2227840793637 -51 456100\
    85;-313443445727 -45 45610084;6640584009541 -50 45610083;-2697842077131 -51 45610063;-7381\
    518730319 -51 45610061;-3116425288393 -49 45610059;-42323326826305 -51 45610058;-168064923\
    793 -47 45610056;2563946926419 -48 45610055;-13526215299327 -51 45610054;10239089547299 -5\
    0 45610053;4373051971681 -50 45610052;-7876120873737 -51 45610051;-1983554933635 -51 45610\
    050;662855457545 -51 45609999;-19681763381993 -51 45609997;-2854794045547 -48 45609995;-21\
    53096135941 -49 45609994;4746713269387 -51 45609992;3863619619205 -50 45609991;12493111857\
    93 -49 45609990;-217519594653 -49 45609989;-2687225554969 -48 45609988;-13222818704367 -5\
    1 45609987;-8791937472905 -50 45609986;-18262648536853 -50 45609984;-3306471612075 -51 456\
    09455;3755051453423 -49 45609391;71566349219 -48 45609327;11552917656115 -50 45609325;1397\
    1150687481 -51 45609323;-16657141408171 -51 45609295;-17565055762445 -51 45609293;23120819\
    594715 -51 45609291;6817833201367 -51 45609290;-6075919078855 -51 45609231;-5673557795713 \
    -50 45609229;-1874135497089 -48 45609227;-35742464872935 -51 45609226;55485473245 -47 4560\
    9224;-7758929845049 -50 45609199;4958799045259 -51 45609197;313434376057 -45 45609195;1830\
    7685069007 -51 45609194;-3583080926419 -50 45609192;2041719372685 -51 45609191;-1846555358\
    6123 -51 45609167;-12281446981327 -51 45609165;1976322885979 -50 45609163;27508008698013 -\
    51 45609162;-3837551148737 -50 45609160;38383803471693 -51 45609159;11843174476867 -50 456\
    09158;5056997758185 -50 45609135;-2375533579273 -51 45609133;-5601213119257 -51 45609131;-\
    199931279221 -47 45609130;2689683721177 -50 45609128;2187618633289 -51 45609127;5933298992\
    425 -50 45609126;-12377379364481 -51 45609071;-13673246810609 -51 45609069;-5123283018855 \
    -51 45609067;-2991118098035 -48 45609066;-6532606424099 -50 45609064;-12012221935451 -51 4\
    5609063;-4165964017673 -50 45609062;2197505249655 -50 45609039;-302139291975 -46 45609037;\
    -2172612832735 -49 45609035;-7896043179 -48 45609034;7733064725983 -51 45609032;-225170564\
    5347 -50 45609031;-11843426466473 -51 45609030;-6681619550899 -51 45608431;-3133009360964\
    9 -50 45608367;-7525532440177 -50 45608303;628224979013 -51 45608301;-1035911164711 -48 45\
    608299;18561812049399 -51 45608271;-14642185620659 -51 45608269;-2691662990983 -48 4560826\
    7;-377734554191 -50 45608266;-8331487044357 -50 45608207;30148050960259 -51 45608205;18451\
    42131119 -50 45608203;11285286425425 -50 45608202;11254431108061 -51 45608200;-22347476907\
    31 -51 45608175;-20405924379361 -51 45608173;-863158100275 -48 45608171;4710246897081 -51 \
    45608170;-616029898627 -48 45608168;5370812646909 -51 45608167;-7055961044455 -51 45608143\
    \x3b9799496962211 -51 45608141;-3101964603611 -49 45608139;8034486725305 -51 45608138;1945\
    0790077649 -51 45608136;16495127108701 -50 45608135;-11637042033949 -51 45608134;-61041207\
    5489 -48 45608111;3638272583775 -49 45608109;3896343998901 -49 45608107;-6140630526637 -4\
    9 45608106;-22817660549163 -51 45608104;-6878619907791 -50 45608103;-29644101359865 -51 45\
    608102;5311367979677 -51 45608101;2930943647047 -51 45608079;-6053996935047 -51 45608077;-\
    6156863257119 -51 45608074;13545095271437 -51 45608072;-16817197125233 -51 45608071;284874\
    9406359 -50 45608070;344317452869 -48 45608069;-1848302468205 -49 45608068;8222897140777 -\
    50 45608047;88308924299 -43 45608045;-5253752553157 -50 45608043;3502544025151 -51 4560804\
    2;28058713842501 -51 45608040;-1393287932725 -49 45608039;814727198663 -48 45608038;638954\
    0176477 -51 45608037;-4798599957725 -51 45608036;-4356971321181 -51 45608035;-23324040668\
    3 -49 45607983;962550679981 -49 45607981;8492128129601 -51 45607979;-3648826371817 -50 456\
    07978;2451585191639 -50 45607976;-9077295459531 -51 45607975;1121039784863 -48 45607974;71\
    85777544341 -51 45607973;3676393442641 -51 45607972;4538940979343 -51 45607971;-3728347790\
    041 -49 45607951;-263124309249 -45 45607949;6004247034095 -51 45607947;14922732604347 -51 \
    45607946;-2765342697119 -49 45607944;11027389906341 -51 45607943;3186175050127 -49 4560794\
    2;712533749353 -50 45607941;-442228618367 -51 45607940;6089038685015 -50 45607939;15954141\
    3895 -49 45607937;-2458956889091 -51 45607936;7258430680849 -49 45607407;-17638355915161 -\
    51 45607343;1444488811117 -51 45607279;-7921706005581 -50 45607277;-15078469125197 -51 456\
    07275;-106315586048069 -51 45607247;9990666980265 -50 45607245;-6159415773233 -49 45607243\
    \x3b24739154566199 -51 45607242;-1945118011171 -48 45607183;149533168869 -45 45607181;1551\
    235804195 -51 45607179;-16525881765847 -51 45607178;-9952996819631 -51 45607176;-128693874\
    46429 -51 45607151;-2828761110375 -51 45607149;-3848827147317 -50 45607147;-9081967746081 \
    -51 45607146;-13889095035383 -51 45607144;-239887737571 -50 45607143;-19638493867225 -51 4\
    5607119;-8056798200647 -51 45607117;1321549277247 -50 45607115;-13541521775129 -51 4560711\
    4;-4361984490245 -50 45607112;6343256081339 -51 45607111;13033983941321 -50 45607110;13444\
    336464945 -51 45607087;-559648934797 -51 45607085;3505211050727 -50 45607083;-293317701893\
    99 -51 45607082;-8354789308773 -51 45607080;2322623531629 -50 45607079;-18081751644697 -5\
    1 45607078;10431608904023 -50 45607023;2949135938887 -49 45607021;2901701048051 -48 456070\
    19;-9970991916809 -51 45607018;-9473992837105 -51 45607016;4951758377913 -50 45607015;-152\
    53990649405 -50 45607014;9596162021727 -50 45606959;9698304212383 -51 45606957;30870642942\
    83 -51 45606955;-3420582443069 -51 45606954;14241339025133 -51 45606952;713564431275 -51 4\
    5606951;984430228495 -51 45606950;-513831720873 -46 45606383;-30315603092051 -51 45606319;\
    -1407981422029 -48 45606255;-458840024741 -51 45606253;-7365278969951 -51 45606251;2536205\
    7752731 -51 45606223;433314152009 -49 45606221;1198486447777 -51 45606219;3779713221689 -5\
    1 45606218;-9864346246643 -51 45606159;9141591044911 -50 45606157;-5717321239469 -50 45606\
    155;-23669366720377 -51 45606154;-2248850366191 -49 45606152;5436608736697 -51 45606127;-3\
    912317443607 -50 45606125;-663884768775 -49 45606123;1106585178087 -48 45606122;-410460017\
    61139 -51 45606120;-538459118173 -50 45606119;13639575708055 -50 45606095;-3486169253191 -\
    51 45606093;-981354695581 -50 45606091;-6154824704639 -49 45606090;-1177234108333 -47 4560\
    6088;-20309029667475 -51 45606087;-489359877961 -51 45606086;-23649060019949 -51 45606063;\
    2940373744437 -50 45606061;2848024162229 -50 45606059;4961881969217 -50 45606058;-12242581\
    34859 -51 45606056;7064471488743 -51 45606055;6130299850773 -50 45606054;736875536743 -51 \
    45606053;8856217389467 -51 45606031;-4326870889179 -49 45606029;6605312003721 -50 45606026\
    \x3b-19623699982655 -51 45606024;-305857089601 -50 45606023;2015839273033 -49 45606022"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 2120).take 489) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice005.rows).drop
        72).take 489 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.two 72 489
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice004.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice005.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 3465).take 299) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice006.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice007.rows).drop
        393).take 299 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.two 393 299 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice006.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice007.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice011.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 788
    (certificateNumeral% "119835214976009120274579151544185926360897444608258898191370229237563\
    2799867336578551397281272588123758808871279816242471501612492873133406835630918943053683\
    5892607111023745349730214777687352492373402081727247117398773579091487981720463814812383\
    0388052847650343126089132534738999199360112420874939516248402432")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 2120).take 489)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 3465).take 299)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice008



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-8916131127449 -51 45606021;894111628438\
    9 -51 45606020;-6533871956197 -51 45605999;108626673511 -47 45605997;-115905598139 -44 4560599\
    5;-910374610023 -51 45605994;5913958706721 -49 45605992;-14515849169853 -51 45605991;-98699959\
    5725 -48 45605990;-13354707222717 -51 45605989;-3600340961763 -50 45605988;7789359208525 -51 4\
    5605987;-8466868115861 -50 45605903;-20879837256101 -51 45605901;2104569590079 -51 45605899;-2\
    2802795961913 -51 45605898;-6337592161255 -51 45605896;5050355321053 -51 45605895;-63196391741\
    83 -51 45605894;-2382437348011 -51 45605893;1896656269451 -51 45605892;-837721141465 -48 45605\
    891;-758893865811 -49 45605888;18806294653349 -51 45605359;7601910017139 -49 45605295;-4656025\
    35533 -46 45605231;-9142290741307 -51 45605229;6509316114437 -51 45605227;-2118075097161 -50 4\
    5605199;1520103204565 -51 45605197;17564478465335 -51 45605195;23216083669387 -51 45605194;-63\
    60246666475 -51 45605135;-6754701201489 -50 45605133;-4604120151425 -50 45605131;1082326188456\
    7 -51 45605130;-1856890946261 -51 45605128;-24933667559065 -51 45605103;-19813164110577 -51 45\
    605101;-1441808024691 -51 45605099;20182868927279 -51 45605098;304497207569 -48 45605096;64704\
    10963521 -51 45605095;1190936552157 -50 45605071;2046707904675 -50 45605069;8723495151019 -51 \
    45605067;32534395130991 -51 45605066;-18461737072949 -51 45605064;9057302219579 -50 45605063;5\
    314312714623 -50 45605062;-1548850910779 -51 45605039;-1189466873213 -48 45605037;159005743454\
    01 -51 45605035;-1112494202775 -47 45605034;-1888544730759 -48 45605032;-3624623361 -44 456050\
    31;-2432399668083 -50 45605030;157151518363 -45 45604975;2080515972145 -49 45604973;-208492169\
    529 -48 45604971;3241481077557 -50 45604970;-4802034238053 -51 45604968;275952348535 -49 45604\
    967;-2800906170889 -51 45604966;7358327800865 -51 45604271;9257056316099 -51 45604269;61285154\
    72183 -50 45604205;1252065567167 -51 45604203;671050899815 -47 45604015;12295039434325 -51 456\
    04013;-4046383802243 -49 45604011;26035063313185 -51 45604010;2415326702555 -50 45604005;91889\
    2881179 -46 45603983;-1388395143047 -51 45603981;-23110527360559 -51 45603979;3115034560653 -4\
    9 45603978;10960030222349 -51 45603976;-2056371033219 -50 45603973;1574370612521 -49 45603972;\
    -17573006373497 -51 45603919;-5215726701657 -49 45603917;15263733959759 -51 45603915;-42796851\
    82219 -48 45603914;-32225444261543 -51 45603912;4208514258315 -50 45603910;52429686742773 -51 \
    45603909;-1123583925157 -49 45603908;-39015236308459 -51 45603906;30316681170545 -51 45603887;\
    3745501845445 -49 45603885;-9521599374497 -51 45603883;-9916566248191 -50 45603882;19104872990\
    331 -51 45603880;-843182051439 -47 45603879;10435022198707 -51 45603878;-15569655141657 -51 45\
    603877;642311417509 -48 45603876;12617979815739 -51 45603874;-105181880529 -46 45603873;135477\
    37133097 -51 45603853;-2747991556409 -51 45603851;-28795459853081 -51 45603845;-5064290700873 \
    -49 45603844;3314448256259 -51 45603842;6676481398325 -49 45603841;8465531914963 -51 45603840;\
    -2015691244237 -50 45603247;3096435307543 -49 45603245;-411773761835 -48 45603181;133369306670\
    51 -51 45603179;21417765271603 -51 45602991;-444734789167 -49 45602989;2156741235387 -49 45602\
    987;-17567134595629 -51 45602986;1329732571487 -48 45602981;-13570229292967 -50 45602959;17336\
    68671567 -50 45602957;-25501062180333 -51 45602955;-7593638533967 -50 45602954;8766481540211 -\
    51 45602949;-3818312986821 -51 45602948;-4436709011711 -49 45602895;-3773608576789 -49 4560289\
    3;8958323269387 -50 45602891;-19119284330235 -51 45602890;-14788774072427 -51 45602888;-205857\
    79603109 -51 45602886;7487358204895 -50 45602885;-306325352635 -46 45602884;-71062927619 -51 4\
    5602882;396440328073 -51 45602863;-278173924649 -48 45602861;-2893611557829 -50 45602859;-1070\
    1452672561 -51 45602858;1109955264699 -49 45602856;4947599924943 -51 45602855;4208835449453 -5\
    0 45602854;-15826319644649 -50 45602853;-1036246842877 -50 45602852;31164480492495 -51 4560285\
    0;14914876451943 -51 45602849;9471545740011 -51 45596143;4712363709091 -50 45596079;-456077164\
    229 -50 45596015;2056059163587 -51 45596013;2892247663599 -51 45596011;9834703149029 -51 45595\
    823;2053363354953 -50 45595821;-174982818063 -46 45595819;-7665625983631 -51 45595818;87543785\
    48351 -51 45595813;1690706072923 -51 45595759;216121906707 -44 45595757;154595674751 -45 45595\
    755;6199072757107 -49 45595754;8175761718949 -50 45595752;-16209364935377 -51 45595749;1487129\
    247169 -48 45595747;3886840287899 -51 45595727;5194478750913 -50 45595725;-145951115839 -48 45\
    595723;-9351669364575 -49 45595722;-5251894993115 -50 45595720;-4581515621857 -50 45595719;-17\
    50143112011 -51 45595717;-15339044371769 -51 45595715;-13197255841393 -51 45595714;-1369682198\
    601 -51 45595695;-6512887750193 -51 45595693;3079284184107 -48 45595691;1057569537069 -49 4559\
    5690;-15190477113113 -50 45595688;10084693413677 -51 45595687;-1744266664837 -50 45595686;-808\
    900867717 -50 45595685;-3791648931987 -50 45595683;-16553047247661 -51 45595682;-974149326491 \
    -50 45595681;-6210190717705 -51 45595663;-13132562213569 -51 45595661;5471910946319 -51 455956\
    59;5210939556159 -50 45595653;8189878311907 -51 45595651;-1287230038167 -50 45595650;107815763\
    4467 -49 45595649;-5879975418667 -50 45595119;3508604183905 -50 45595055;-3054353440093 -50 45\
    595053;190395562809 -48 45594991;-9995558055899 -50 45594989;-7714008816793 -51 45594987;69281\
    47578983 -50 45594799;-19099543701745 -51 45594797;-2830314248085 -48 45594795;-2292799966205\
    5 -51 45594794;1964627809007 -50 45594789;-14465886163777 -51 45594735;2649181906065 -48 45594\
    733;-8505905559669 -51 45594731;-4230642196377 -50 45594730;3366721835501 -50 45594728;-796657\
    968725 -49 45594725;2250918912079 -50 45594723;-9176926498593 -51 45594703;5420878014621 -48 4\
    5594701;739391042529 -50 45594699;23525969649163 -51 45594698;-8089277300137 -50 45594696;-140\
    24252156561 -51 45594695;23082810174113 -51 45594693;-172037339659 -51 45594691;-670972552857 \
    -50 45594690;-12479832020885 -51 45594671;-20654970868959 -51 45594669;574539161511 -51 455946\
    67;9660745284579 -51 45594666;-20740837395715 -50 45594664;1852951680055 -49 45594663;74365076\
    47979 -50 45594662;-1091205085337 -49 45594661;10367927563009 -50 45594659;51468219840589 -51 \
    45594658;17199267527701 -51 45594657;-4358694850837 -51 45546991;9725774127495 -51 45546927;-5\
    194126520661 -50 45546925;13450332134643 -51 45546863;-20588201388125 -51 45546861;16971966805\
    75 -48 45546859;-14824083836841 -50 45546831;34349256684189 -51 45546829;-18762198777871 -51 4\
    5546827;-2822955401185 -50 45546826;-10970853200251 -51 45546767;-220049021109 -51 45546765;-1\
    489107185175 -48 45546763;20925040667037 -51 45546762;8417373547507 -51 45546760;1099361816874\
    5 -51 45546735;1249717802749 -47 45546733;-32446171406285 -51 45546731;2103818741815 -51 45546\
    730;18311736838323 -51 45546728;4485482164105 -51 45546727;16023509182885 -50 45546671;9359197\
    66023 -46 45546669;39015273290995 -50 45546667;-3369351084117 -51 45546666;20158211337515 -51 \
    45546664;3558699431561 -49 45546663;-658712114501 -50 45546661;11912122628187 -50 45546639;782\
    720859161 -49 45546637;1217189704657 -49 45546635;17392854905225 -50 45546634;14092355278001 -\
    50 45546632;-168125103793 -49 45546631;21897921872977 -51 45546629;6240193395933 -51 45546628;\
    8016822515983 -51 45546607;-1057969046925 -46 45546605;-190570135607 -49 45546603;428462941803\
    01 -51 45546602;23077256192925 -51 45546600;-11487466905325 -51 45546599;-2009941054131 -49 45\
    546597;132564055621 -46 45546596;-13925060855231 -51 45546595;-760050743543 -50 45546575;-3764\
    829695391 -51 45546573;-1892923546437 -50 45546571;4848730346591 -50 45546570;-1732674641863 -\
    48 45546568;-15194459657807 -51 45546567;12837114060061 -51 45546565;38652968102047 -51 455465\
    64;-25272778148697 -51 45546563;14325410163677 -51 45546562;24255044864839 -51 45546543;-13891\
    256840361 -51 45546541;-12304090911147 -51 45546539;9141618673477 -50 45546538;10576784036093 \
    -50 45546536;8096189290131 -51 45546535;26904896120881 -51 45546533;-11888922621133 -51 455465\
    32;-20298240265079 -51 45546531;-31858755842493 -51 45546530;-4725649420753 -50 45546529;18591\
    441233161 -51 45546511;29580991102371 -51 45546509;5316298543103 -51 45546507;7408081415021 -5\
    1 45546506;8918025365623 -51 45546504;-6757686619877 -51 45546503;7772763936139 -50 45546501;-\
    13758053738339 -51 45546500;-12979569768585 -50 45546499;6517256464119 -50 45546498;-220738982\
    48183 -51 45546497;1900160381393 -51 45546496;-9920074083925 -51 45545967;312407988711 -46 455\
    45903;-21682852669611 -51 45545901;-22594079181055 -50 45545839;-7792717148883 -51 45545837;-7\
    422158066987 -50 45545835;2214032175451 -49 45545807;175103171727 -46 45545805;9667779557179 -\
    50 45545803;5589969936371 -51 45545743;4800418361175 -50 45545741;2854839140175 -50 45545739;-\
    1945447805039 -50 45545711;18067351202843 -51 45545709;575913559491 -46 45545707;-574290342965\
    7 -50 45545647;-2048786825993 -50 45545645;-10982774953543 -50 45545643;14221342126271 -51 455\
    45642;286794942391 -46 45545640;5845124297047 -51 45545639;5686632764481 -51 45545637;-6167750\
    52811 -47 45545615;-971043135495 -48 45545613;-19246674587693 -51 45545611;3631504101767 -51 4\
    5545610;-1263761366125 -47 45545608;-4661356657209 -51 45545607;-2597174466229 -48 45545605;-2\
    8621903553 -46 45545604;7259049555521 -50 45545583;-1105742214521 -48 45545581;6949114110273 -\
    50 45545579;1540767675757 -51 45545578;-6632076143073 -51 45545576;-15797269120753 -50 4554557\
    5;-18198172251379 -51 45545573;-463093784817 -49 45545572;119670581969 -50 45545571;-588114239\
    4997 -49 45545551;853770694261 -48 45545549;-974604385223 -50 45545547;-1195607462399 -50 4554\
    5546;5807692452827 -51 45545544;-3396756910089 -51 45545543;1494192077177 -49 45545541;-326497\
    95615565 -51 45545540;8784292364519 -51 45545539;-17499897458001 -51 45545538;-23543411685289 \
    -51 45545519;-43695655823 -48 45545517;-5205675840757 -49 45545515;3171312736029 -51 45545514;\
    -5740385841303 -51 45545512;12376510564007 -50 45545511;7594771597487 -51 45545509;19190408499\
    55 -50 45545508;-15408432609019 -50 45545507;-3294887624505 -50 45545506;11544740176811 -51 45\
    545505;902833426951 -51 45544879;-8808274913207 -51 45544815;-1699416722103 -51 45544783;-3283\
    066664125 -51 45544781;-5159456505521 -51 45544779;555131688943 -51 45544778;117135173417 -47 \
    45544719;-13571530868583 -51 45544717;-264208627273 -49 45544715;3443831536011 -51 45544714;87\
    1786319141 -48 45544712;19149203488705 -51 45544687;14915022913935 -51 45544685;-887038087819\
    1 -51 45544683;-2135090834349 -50 45544682;-5128075659657 -49 45544680;2177628893303 -51 45544\
    679;-2260648745467 -51 45544623;10356090997807 -49 45544621;35534473833035 -51 45544619;-35381\
    251038661 -51 45544618;-35636880891709 -51 45544616;30191880188475 -51 45544615;-748440487493 \
    -48 45544613;27438639166939 -51 45544591;-22181626086789 -51 45544589;-13187331090441 -51 4554\
    4587;15680831201019 -51 45544586;20233137874629 -51 45544584;24488528304863 -51 45544583;-1164\
    0181575299 -50 45544581;-627596285675 -50 45544580;17527823862917 -51 45544559;-4240632982139 \
    -48 45544557;-11643650607439 -51 45544555;-5754177653777 -50 45544554;13781700470057 -50 45544\
    552;-5278135273525 -51 45544551;-2489372462191 -50 45544549;-4066321301865 -51 45544548;-27272\
    78424549 -51 45544547;-6803375385291 -51 45544527;10045598429245 -51 45544525;797766615909 -5\
    1 45544523;-2682189956157 -51 45544522;-2127472248227 -49 45544520;-788541350995 -47 45544519;\
    -20310025226777 -51 45544517;-37743053753 -44 45544516;30038679227873 -51 45544515;-5235806908\
    805 -51 45544514;-8758451292159 -51 45544463;-2896905529069 -49 45544461;1687919139151 -50 455\
    44459;-3503626729559 -49 45544458;742854040139 -50 45544456;5204833687415 -50 45544455;1090071\
    062945 -48 45544453;-22534716460501 -51 45544452;-18949632702433 -51 45544451;2605246151239 -5\
    0 45544450;387350969671 -50 45544448;-1793487632193 -51 45543919;-3472891501745 -51 45543855;5\
    534700127049 -50 45543791;28426578892843 -51 45543789;-5990030009609 -51 45543787;-26388761677\
    915 -51 45543759;17366608689937 -50 45543757;-3219354555321 -51 45543755;3327279645739 -51 455\
    43695;1030951489989 -48 45543693;-12853682700511 -50 45543691;-3085013253447 -49 45543690;1540\
    914187451 -51 45543688;-9043601018933 -51 45543663;26029323912745 -51 45543661;-1304307815257\
    5 -50 45543659;-3634085577897 -51 45543658;-5510411180525 -50 45543656;-513404662701 -51 45543\
    655;2410329041349 -49 45543599;-8693741419235 -50 45543597;4337960353299 -50 45543595;14159179\
    1873 -46 45543592;-4102457798969 -49 45543591;-12047319882789 -50 45543567;36208275831851 -51 \
    45543563;15091647229851 -50 45543562;254629098771 -51 45543560;12288448506403 -51 45543559;348\
    4572676735 -51 45543557;-14859521918515 -51 45543535;-10414951405497 -51 45543533;242222153167\
    3 -48 45543531;10805440001 -40 45543530;5670620507495 -51 45543528;-629058909643 -50 45543527;\
    12982281376687 -51 45543525;1767721003151 -50 45543524;6704880776959 -50 45543523;-73521447446\
    03 -51 45543503;-8370413774595 -49 45543501;7194135058849 -50 45543499;-7929159846443 -51 4554\
    3498;6187185608289 -51 45543496;-9512425175303 -50 45543495;3341162216257 -49 45543493;-114235\
    1176181 -51 45543492;9401090122393 -51 45543491;5327047499321 -50 45543490;1435213488853 -48 4\
    5542831;898626633929 -50 45542735;949276203859 -51 45542733;-978969396481 -50 45542730;1417377\
    690971 -51 45542671;-812999413353 -50 45542669;576946600545 -47 45542666;12645342035 -51 45542\
    664;21765807877583 -50 45542637;7395309469549 -50 45542634;-3690937169765 -51 45542632;-229276\
    80222727 -51 45542575;-12514654676725 -50 45542573;-10784617889557 -50 45542570;-3386385006352\
    7 -51 45542568;-879986475159 -51 45542567;-6307406819529 -51 45542565;-11984699281291 -50 4554\
    2543;-2615416377847 -50 45542541;6976759302831 -50 45542538;2582420810195 -50 45542536;-246762\
    9921865 -51 45542535;-24857975099477 -51 45542533;5646726763607 -51 45542532;-9831913804723 -5\
    1 45542511;2186870774229 -50 45542509;-1446560949175 -50 45542506;25468915890757 -51 45542504;\
    -1906266151251 -49 45542503;3844996866053 -49 45542501;22062963692215 -51 45542500;23495915404\
    61 -51 45542499;9084245100269 -50 45542447;-4621703124611 -51 45542442;-9444714099057 -50 4554\
    2440;21735591036665 -51 45542439;7291614459681 -51 45542437;6201222631383 -51 45542436;-258606\
    4838869 -49 45542435"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 2609).take 430) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice005.rows.drop 49).take
        430 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.one 49 430
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice005.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 3764).take 351) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice007.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice008.rows).drop
        180).take 351 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.two 180 351 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice007.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice008.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice011.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 781
    (certificateNumeral% "271497415513759057296667081264310200699177099182514264556523088575561\
    4662692280989940702951063434343545552632613870253077759283985009842997713382237091750509\
    8969800353056765563950115551095021493606425280775883422167404100979960370901006470544259\
    410913882643011642736099326380098335647058010467494647006931114")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 2609).take 430)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 3764).take 351)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice009



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "13162852270985 -51 45542415;381474521\
    2875 -51 45542413;12701659390917 -51 45542410;13173558988229 -51 45542408;43743966183735 -\
    51 45542407;-24505335920645 -51 45542405;-1404167047831 -51 45542404;-2526447363135 -49 45\
    542403;-5531961886917 -50 45542401;2624738252249 -49 45542400;-10390541849985 -51 45540783\
    \x3b10875764702913 -51 45540687;20429723074951 -51 45540685;9032651425579 -50 45540682;237\
    0439145485 -51 45540623;-37013292127 -46 45540621;-313731461955 -51 45540618;199235979966\
    5 -51 45540616;-4078230360157 -51 45540589;25813506491511 -51 45540586;-1517858910297 -51 \
    45540584;22190331672793 -51 45540527;1842416007589 -50 45540525;9886045855715 -51 45540522\
    \x3b19821143541209 -50 45540520;-5626113905049 -49 45540519;10698625503359 -49 45540517;-4\
    685038116475 -51 45540495;-11121597455929 -50 45540493;10577523768887 -51 45540490;-968818\
    349139 -48 45540488;9115194909799 -51 45540487;8878439080477 -50 45540485;-11572375956099 \
    -51 45540484;-5634834033281 -48 45540463;3566813668007 -49 45540461;-8826494681195 -51 455\
    40458;-26768765259531 -50 45540456;-15225459639229 -51 45540455;-25149732290263 -51 455404\
    53;-10243353633271 -51 45540452;170528591513 -48 45540451;-6594237266899 -51 45540367;-161\
    7526111405 -51 45540365;235658174571 -47 45540362;10779071979593 -50 45540360;287532507802\
    9 -49 45540359;-19717004759503 -50 45540357;5905664127165 -50 45540356;3915988446463 -50 4\
    5540355;849186147077 -51 45540352;-12419135893759 -50 45538735;-1473285149543 -49 45538733\
    \x3b9618725724409 -50 45538671;3315795437139 -49 45538669;1788184414365 -48 45538667;-8448\
    597246773 -51 45538639;-990893199577 -49 45538637;8860439435669 -50 45538635;477272885513 \
    -51 45538634;1232628837877 -47 45538573;-15669355444227 -51 45538571;-6103852742547 -50 45\
    538570;12520007369729 -51 45538543;-10817635705315 -50 45538541;-7106545810439 -51 4553853\
    9;19094625597629 -51 45538538;2028307286255 -49 45538536;-10628119955093 -51 45538535;-698\
    6717152115 -51 45538479;-21514762482453 -50 45538477;26084411441811 -51 45538475;310537073\
    88453 -51 45538474;-3907192625473 -51 45538472;-8832068054793 -51 45538471;-1570943187502\
    3 -51 45538469;-337288674651 -50 45538447;408978183283 -47 45538445;-23162902573113 -51 45\
    538443;6224448388407 -51 45538442;18024350839853 -51 45538440;-34866553080523 -50 45538439\
    \x3b-38733171445413 -51 45538437;5334704807437 -51 45538436;532166325795 -48 45538383;-116\
    88668261811 -51 45538381;19665512280555 -51 45538379;-950048579191 -49 45538378;-590353496\
    1347 -50 45538376;-7248842077807 -49 45538375;386040695963 -46 45538373;-4637173382629 -5\
    0 45538372;-8124797284611 -50 45538370;1715972022419 -51 45538351;-352594778449 -50 455383\
    49;9742046831529 -51 45538347;24143373764059 -51 45538346;7065884060663 -51 45538344;31781\
    31349081 -49 45538343;5123025684421 -49 45538341;958025963891 -49 45538340;-125169859571 -\
    51 45538338;478797581051 -46 45538337;11125997509433 -51 45538319;-1027280851697 -50 45538\
    317;-1308425241083 -51 45538315;3044669982733 -51 45538314;-2653459312739 -49 45538312;-25\
    37095006215 -49 45538311;11129573819027 -51 45538309;-11757458403335 -51 45538308;-4093470\
    182041 -51 45538306;-11384489906549 -51 45538305;2191936466241 -51 45538304;-774414871321\
    7 -51 45537711;-8392068757321 -51 45537709;6074701245165 -51 45537647;-5508955608137 -51 4\
    5537645;9907730977501 -51 45537643;15749824480787 -50 45537615;1178469026665 -49 45537613;\
    -4765599608465 -51 45537611;25556401425019 -51 45537519;7525485803885 -51 45537517;3825018\
    70057 -51 45537515;-3167124072329 -51 45537455;10167003022203 -51 45537453;11887182820605 \
    -51 45537451;2989237937253 -51 45537450;-21327883449813 -51 45537447;5599156943303 -50 455\
    37445;22468564072093 -51 45537423;17959494389 -50 45537421;-13857999394691 -50 45537419;49\
    25450463703 -51 45537418;-2942077635787 -48 45537415;2751012266765 -51 45537413;3966527536\
    027 -50 45537412;987116148525 -48 45537359;-1512252242423 -51 45537357;5418970152465 -51 4\
    5537355;-3706824801559 -48 45537354;-23909266713507 -51 45537351;-8589712766013 -51 455373\
    49;-22148611349915 -51 45537348;991356287621 -49 45537346;-3853799094117 -51 45537327;3985\
    802569393 -49 45537325;-11360747081133 -50 45537323;-2458823237975 -51 45537322;-414672476\
    8847 -49 45537319;-2161224397175 -50 45537317;-6160691534513 -50 45537316;-489787410565 -4\
    9 45537314;-1427711966961 -49 45537313;-5611202267215 -50 45530607;-10992915596339 -51 455\
    30543;13313426523527 -51 45530479;-848646759571 -50 45530477;-775731374227 -50 45530475;-6\
    65574243065 -48 45530447;-24242328961793 -51 45530445;633061821041 -49 45530443;-323512366\
    4033 -51 45530383;-7219032285185 -50 45530381;5636701812175 -51 45530379;-59886199735 -46 \
    45530351;-7138426184421 -50 45530349;271204307285 -49 45530347;22897253979843 -51 45530287\
    \x3b2704913629767 -51 45530285;-6301267089863 -50 45530283;-1017934133851 -50 45530282;778\
    7055077279 -50 45530280;-16437468856657 -50 45530279;8335763878037 -50 45530277;3528568402\
    751 -51 45530223;57773878125 -51 45530221;57478399377 -50 45530219;-4190774114659 -49 4553\
    0218;-9331088279459 -51 45530216;3705146848725 -51 45530215;-1506666752847 -48 45530213;-4\
    11410970175 -49 45530211;7640743846471 -51 45530191;-9519987559755 -51 45530189;9080875497\
    757 -51 45530187;5172128938821 -51 45530186;3743080486073 -51 45530184;-34975782427 -44 45\
    530183;1553058733219 -51 45530181;16038688310403 -51 45530179;-5085545546507 -51 45530178;\
    43319782271 -49 45530159;-14626635242893 -50 45530157;-7112796448619 -51 45530155;79124060\
    58129 -51 45530154;-3242429110697 -51 45530152;-2173293319995 -48 45530151;245841174573 -4\
    9 45530149;-2555752064273 -50 45530147;27528245434439 -51 45530146;5580279324481 -50 45530\
    145;429402393651 -51 45530127;2630826409241 -51 45530125;-15103311266673 -51 45530123;-639\
    1434032647 -51 45530117;1964888203271 -50 45530115;-10126686458421 -51 45530114;1603297861\
    8429 -51 45530113;-3306471612075 -51 45529583;3755051453423 -49 45529519;71566349219 -48 4\
    5529455;11552917656115 -50 45529453;13971150687481 -51 45529451;5056997758185 -50 45529423\
    \x3b-2375533579273 -51 45529421;-5601213119257 -51 45529419;-12377379364481 -51 45529359;-\
    13673246810609 -51 45529357;-5123283018855 -51 45529355;2197505249655 -50 45529327;-302139\
    291975 -46 45529325;-2172612832735 -49 45529323;-16657141408171 -51 45529263;-175650557624\
    45 -51 45529261;23120819594715 -51 45529259;-199931279221 -47 45529258;-2991118098035 -48 \
    45529256;-7896043179 -48 45529255;6817833201367 -51 45529253;-6075919078855 -51 45529199;-\
    5673557795713 -50 45529197;-1874135497089 -48 45529195;2689683721177 -50 45529194;-6532606\
    424099 -50 45529192;7733064725983 -51 45529191;-35742464872935 -51 45529189;55485473245 -4\
    7 45529187;-7758929845049 -50 45529167;4958799045259 -51 45529165;313434376057 -45 4552916\
    3;2187618633289 -51 45529162;-12012221935451 -51 45529160;-2251705645347 -50 45529159;1830\
    7685069007 -51 45529157;-3583080926419 -50 45529155;2041719372685 -51 45529154;-1846555358\
    6123 -51 45529135;-12281446981327 -51 45529133;1976322885979 -50 45529131;5933298992425 -5\
    0 45529130;-4165964017673 -50 45529128;-11843426466473 -51 45529127;27508008698013 -51 455\
    29125;-3837551148737 -50 45529123;38383803471693 -51 45529122;11843174476867 -50 45529121;\
    -1661581518917 -50 45527535;10869790597639 -51 45527471;10955889500481 -51 45527407;-18476\
    157564445 -51 45527405;-12913999846825 -51 45527403;421757083415 -50 45527215;-30592039301\
    51 -50 45527213;-255111227599 -50 45527211;-836097657313 -47 45527151;12235386892917 -51 4\
    5527149;2457964350257 -50 45527147;-9847491554025 -51 45527146;298171779751 -47 45527144;7\
    795960536437 -49 45527141;6608827546653 -51 45527139;2154298903841 -48 45527119;-131674478\
    5507 -46 45527117;-57550243177511 -51 45527115;-19625867706007 -50 45527114;-604913671517\
    1 -50 45527112;-35358984883687 -51 45527111;10605396537179 -50 45527109;6255184781929 -51 \
    45527107;14714105369773 -50 45527106;-1382304249791 -51 45481455;14428985515215 -51 454812\
    95;-1144421151565 -48 45481293;-2706275795437 -50 45481290;-1732294796747 -50 45481231;-29\
    84428539 -45 45481229;-3701996975521 -51 45481227;2816439998423 -50 45481226;409515359396\
    3 -51 45481224;6328177785263 -51 45481167;715137378383 -51 45481162;15938807719717 -51 454\
    81160;-18667340386525 -51 45481103;-381114684235 -50 45481101;-5226797466861 -51 45481099;\
    5739559033269 -51 45481098;-9711909462203 -51 45481096;-247253816249 -49 45481094;15737884\
    81101 -49 45481093;2017168983941 -49 45481092;840030615469 -51 45481039;-6779017422475 -5\
    1 45481037;26341312800773 -51 45481035;19494067171469 -51 45481034;610042787125 -50 454810\
    32;-2646635127663 -50 45481030;-752648151567 -46 45481029;-2329153360697 -50 45481028;1213\
    452627543 -49 45481027;8556018376433 -51 45481026;19077195533219 -51 45480975;23310110471\
    9 -48 45480973;-3671740147117 -51 45480971;-7741644298611 -51 45480970;2409859260363 -51 4\
    5480968;1501173658191 -51 45480966;1160154689993 -50 45480965;-9723044930005 -50 45480964;\
    146723736237 -48 45480963;-27712092289487 -51 45480962;-936467593907 -51 45480961;-3547620\
    084533 -51 45480960;217950295767 -45 45479407;3165128863541 -50 45479343;16506003887187 -5\
    1 45479279;2901510205785 -50 45479247;-6198931608285 -50 45479245;2395303634549 -50 454792\
    43;3923914316851 -50 45479242;30024741176143 -51 45479183;-31063421075 -43 45479181;110487\
    28030111 -50 45479179;7478695484159 -50 45479178;5661318279579 -51 45479176;1466056693070\
    1 -51 45479119;3654581238473 -51 45479114;10394551718243 -50 45479112;-55213306072431 -51 \
    45479087;-22249214133863 -51 45479085;-292880676993 -49 45479083;9091751647955 -51 4547908\
    2;-24523243546751 -51 45479080;11758809076873 -50 45479078;-11095099033081 -51 45479077;-2\
    1726834569121 -51 45479055;4987910214831 -50 45479053;-8606550825829 -51 45479051;-5376914\
    26529 -47 45479050;10176403505019 -50 45479048;446886071305 -51 45479046;32639843223331 -5\
    1 45479045;11958249677297 -51 45479044;13951517794711 -50 45479023;-6318150966759 -51 4547\
    9021;3579169336493 -50 45479019;2662384508821 -51 45479018;-13223306756091 -50 45479016;24\
    27774730725 -50 45479014;-19861436501827 -51 45479013;-2500202470083 -50 45479012;-1334627\
    127969 -51 45479011;-10821634667947 -49 45478991;-1920076539961 -49 45478989;-633615307 -4\
    1 45478987;24309447021795 -51 45478986;8364131426601 -50 45478984;5810240485869 -49 454789\
    82;-4179585749323 -49 45478981;3578660492009 -49 45478980;4672688863775 -51 45478979;29303\
    3532593 -50 45478978;-513337256251 -45 45478927;-13487879063065 -51 45478925;110363304699\
    1 -50 45478923;-9498577251069 -50 45478922;-9147255789499 -51 45478920;9845057992171 -51 4\
    5478918;25445176355197 -51 45478917;5445381563627 -49 45478916;-3619940390813 -51 45478915\
    \x3b658447407579 -46 45478914;1474409407909 -50 45478912;-5043131114013 -50 45473199;-4772\
    624270955 -50 45473197;-23154018550191 -51 45473135;-3168835061683 -51 45473133;3256206900\
    027 -50 45473131;-32032714410801 -51 45473103;8898676622383 -51 45473101;-133342201357 -4\
    5 45473099;3834523946277 -51 45473098;-3162771763451 -49 45473039;-2837953271287 -51 45473\
    037;8804276136797 -51 45473035;-12968877349269 -51 45473034;-2455689745035 -50 45473032;73\
    08774413523 -50 45472975;-27520238286735 -51 45472973;1024465360559 -47 45472971;-94317769\
    52193 -50 45472970;-11643499647307 -51 45472968;4522859152801 -51 45472966;-9358537750685 \
    -50 45472943;3286397933587 -49 45472941;1291154949545 -48 45472939;-40562581963447 -51 454\
    72938;-32661918046073 -51 45472936;-2046245504137 -49 45472934;2379618205303 -48 45472933;\
    -2474196006861 -48 45472911;-158334631589 -49 45472909;7643488669239 -51 45472907;-1632176\
    5773127 -51 45472906;-3726613875739 -51 45472904;700290271785 -49 45472902;-41798581905 -4\
    5 45472901;-7357653659703 -51 45472900;3841325441427 -51 45472847;8446524064655 -51 454728\
    45;2657287610135 -51 45472843;-2279578461013 -49 45472842;-8839900124931 -50 45472840;2590\
    8263249865 -51 45472838;-542786191837 -51 45472837;-6749448195565 -49 45472836;66632387612\
    3 -49 45472834;4343480254153 -51 45472815;-10483117042199 -51 45472813;-2312610686619 -49 \
    45472811;23961331700521 -51 45472810;12188112746353 -51 45472808;-3710813204247 -51 454728\
    06;-3346617100899 -50 45472805;-36205864703 -42 45472804;-867481177913 -47 45472802;-13162\
    42263947 -51 45472801;2436606525261 -50 45472783;-3541660708943 -49 45472781;359225368701\
    3 -50 45472779;-2807265452051 -50 45472778;-406165650541 -45 45472776;7585677367349 -51 45\
    472774;-5527447140747 -50 45472773;7313240754535 -50 45472772;-7509838868737 -49 45472770;\
    7674434122365 -51 45472769;3494249321073 -50 45472768;5008186029983 -49 45472175;787952793\
    8071 -51 45472173;-17201331999345 -51 45472111;4156699041317 -49 45472109;3263158800817 -5\
    1 45472107;3459361107539 -49 45472079;-3997187265839 -51 45472077;4270324078795 -51 454720\
    75;7360381771049 -51 45471951;1023208444771 -49 45471949;586615422877 -48 45471947;1758360\
    2414993 -51 45471919;92644587291 -46 45471917;-6098324330753 -51 45471915;14986347456277 -\
    50 45471914;20283867604395 -51 45471910;9718455912369 -51 45471909;-14698770372415 -51 454\
    71887;8001738417263 -50 45471885;-356966490775 -48 45471883;6024782237353 -51 45471882;990\
    5406569525 -50 45471878;-24413647187423 -51 45471877;-1431907100967 -51 45471876;-59573070\
    01843 -50 45471823;1102908336273 -47 45471821;-5059929139797 -50 45471819;8821174387615 -5\
    1 45471818;-6632555954737 -50 45471814;-4072587844461 -50 45471813;6230833405741 -49 45471\
    812;-16691199291 -43 45471810;4750289598673 -51 45471791;-13806798469975 -51 45471789;8338\
    668792479 -51 45471787;-1834418838999 -51 45471786;2841658391833 -50 45471782;186795160125\
    85 -50 45471781;14609674624207 -51 45471780;-3674429983299 -51 45471778;-2979991160087 -5\
    1 45471777;6000130623961 -49 45469007;2817977590699 -49 45469005;2284426394797 -49 4546900\
    2;41249915431581 -51 45468943;35485990522089 -51 45468941;3252268443847 -48 45468939;20600\
    156918589 -51 45468938;-719959356133 -46 45468936;-17957884019185 -51 45468879;14363841094\
    791 -51 45468874;-1026085512837 -50 45468872;-218732138079 -50 45468870;10440897326389 -5\
    1 45468815;8919143873515 -50 45468813;-418442941649 -48 45468811;-10140958328453 -51 45468\
    810;-6245120021009 -50 45468808;7861484929115 -50 45468806;-2327702400041 -49 45468805;-57\
    1390438653 -49 45468804;545267426361 -51 45468687;17606541523761 -51 45468685"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 3039).take 437) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice006.rows).drop
        479).take 437 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.two 479 437 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice005.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice006.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 4115).take 268) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice008.rows.drop 19).take
        268 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.one 19 268 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice008.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice011.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 705
    (certificateNumeral% "119846165460613581866763469765572687041325710376170759185330147189868\
    6720448561008145507956448689821403644958911987680785152611534599723591098857423000495101\
    8258547159032454062395701636980389117400270959780412787574249969289189745931961899746241\
    3783030692741926132516232303816135216728298465766773592695334566")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 3039).take 437)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 4115).take 268)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice010



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "4554323941717 -50 45468683;-305230440\
    3413 -48 45468682;-3119728166901 -50 45468680;-6050614458147 -49 45468678;-33735103922473 \
    -51 45468677;4181260107355 -51 45468676;-5359944742499 -51 45468673;-21785211196269 -51 45\
    468672;-2796299799043 -51 45415919;31354266891523 -51 45415759;1622101341953 -48 45415757;\
    2493802353245 -51 45415754;-278956418227 -51 45415695;2565055316949 -50 45415693;-64304379\
    58631 -50 45415691;977735238493 -47 45415690;9220566283105 -51 45415688;792519189383 -48 4\
    5415567;-18223758238475 -51 45415565;-5058270951717 -50 45415563;19766007682597 -51 454155\
    62;-1942109349961 -50 45415560;-2153830470181 -50 45415557;3564199569939 -51 45415556;4615\
    274517051 -49 45415503;19324425977293 -50 45415501;9435035371835 -51 45415499;575977251578\
    1 -50 45415498;-9397298904825 -51 45415496;-33293504487955 -51 45415493;2726776795589 -48 \
    45415492;16380348508101 -51 45415491;1608050795031 -50 45415490;5556195795217 -49 45415439\
    \x3b18370377011129 -51 45415437;14407784330583 -51 45415435;22286429101865 -51 45415434;-1\
    0553307321185 -51 45415432;-6417437481339 -49 45415429;-2094277206703 -50 45415428;7819368\
    341191 -51 45415427;10948350285209 -51 45415426;-10626809196445 -51 45415425;-547362498840\
    5 -50 45415424;17524915570737 -51 45413871;10068404846827 -51 45413807;1969297025177 -51 4\
    5413743;2724246772019 -49 45413711;1871761815129 -48 45413709;6811814433 -44 45413707;-353\
    436179697 -51 45413706;13760879548111 -51 45413647;2485143090283 -49 45413645;-1045135556\
    1 -48 45413643;1685016550859 -49 45413642;2546578573553 -49 45413640;2067700990025 -51 454\
    13551;-224287706233 -48 45413549;10625293393813 -51 45413547;-631722439325 -47 45413546;-3\
    808980229957 -51 45413544;4917205506055 -51 45413541;3069396385063 -49 45413519;1540497016\
    649 -48 45413517;-4272318813449 -49 45413515;-16775789280697 -51 45413514;1437356606379 -5\
    1 45413512;1955377786551 -47 45413509;10371222349735 -51 45413508;-21413698983823 -51 4541\
    3487;1973480117121 -49 45413485;-8654238559839 -51 45413483;-6000396880983 -50 45413482;-1\
    7465873688831 -51 45413480;424949450669 -50 45413477;34245403844581 -51 45413476;124574293\
    8597 -47 45413475;2514695994459 -51 45413455;-14505467922963 -50 45413453;-7629482116041 -\
    51 45413451;4769198168425 -49 45413450;-3249928259949 -51 45413448;-9397235271593 -51 4541\
    3445;-8022611719549 -51 45413444;-1103793412443 -50 45413443;-5737937751945 -50 45413442;-\
    8956620162781 -50 45413391;161767162209 -51 45413389;3426235612273 -51 45413387;2291504980\
    853 -49 45413386;-40601868963 -47 45413384;20942069792179 -51 45413381;-9623894713609 -51 \
    45413380;-13396905320153 -50 45413379;12570976406507 -50 45413378;5124486967873 -51 454133\
    76;-11273581352855 -51 45407663;641250726413 -49 45407661;-25669212985291 -51 45407599;389\
    1151881345 -51 45407597;7713350457157 -51 45407595;-1689635610183 -51 45407567;-3651881549\
    021 -50 45407565;-240980694229 -48 45407563;546076904241 -47 45407407;342496159229 -49 454\
    07405;1900509387945 -51 45407403;1593490633917 -47 45407402;-6374177340697 -50 45407397;-1\
    123424847115 -49 45407375;-915794331905 -48 45407373;8959449968307 -51 45407371;1360473995\
    9039 -51 45407370;9963716584881 -51 45407365;-20422525977019 -51 45407364;12300878820339 -\
    50 45407311;-7782330485361 -50 45407309;-13631191673141 -51 45407307;879324638081 -48 4540\
    7306;35212097853815 -51 45407301;16412374699801 -51 45407300;3170539894127 -49 45407298;-6\
    816746027459 -50 45407279;859052059209 -49 45407277;-3860538907555 -51 45407275;-324082398\
    8895 -51 45407274;-7653379670845 -50 45407269;11324847488353 -51 45407268;-6963076934389 -\
    49 45407266;242782790929 -46 45407265;5550480921909 -50 45407247;-845575113741 -50 4540724\
    5;15773514158073 -51 45407243;41497355873271 -51 45407237;-2528570306327 -51 45407236;-852\
    1694494833 -51 45407234;-6365151475995 -50 45407233;-1372874272825 -50 45406639;3957616639\
    677 -51 45406637;-5917110402323 -50 45406575;-1589904803919 -48 45406573;-3028002576695 -5\
    1 45406571;13729376837093 -51 45406543;1188701553291 -50 45406541;9412694380327 -51 454065\
    39;279571312285 -50 45406383;-1077076377891 -48 45406381;-1999768595369 -50 45406379;64027\
    6644039 -50 45406378;4631074747221 -48 45406373;22106875420109 -50 45406351;-337673556218\
    9 -51 45406349;-198487344443 -51 45406347;-19835329893 -49 45406346;343774961195 -50 45406\
    341;-7418791475641 -51 45406340;-4066320345477 -49 45406287;19680218209527 -51 45406285;-2\
    179717557653 -51 45406283;-2163064758171 -51 45406282;13067094234301 -50 45406277;-4904538\
    220219 -50 45406276;26607841318571 -51 45406274;-13944868196889 -51 45406255;-392537396458\
    9 -50 45406253;344529843193 -51 45406251;-12862285714659 -51 45406250;-30433529827179 -51 \
    45406245;-12863450745421 -50 45406244;18455852795999 -51 45406242;2296941521339 -51 454062\
    41;-705305021809 -46 45350221;5329055005539 -50 45350218;27370720979991 -51 45350095;-2014\
    186781369 -48 45350090;2022386091421 -48 45350087;-9879115332463 -50 45350086;-18163589103\
    643 -50 45349999;-1728455353059 -50 45349994;-4309621385017 -49 45349991;7840754917787 -5\
    1 45349990;10157432778925 -50 45349988;-12610440071 -49 45349987;-7749962229241 -50 453499\
    01;3399177550009 -50 45349899;9821179949833 -50 45349898;4734249078233 -51 45349894;-70392\
    0609479 -48 45349893;-7755662677015 -51 45349891;-1462471200779 -51 45349889;570302776877\
    5 -49 45349888;1708917186177 -49 45346127;1269879400539 -51 45346125;10379031366465 -51 45\
    346122;16548886020719 -51 45346029;-1661955313537 -49 45346026;-15114892976671 -51 4534599\
    9;12100822081947 -51 45345994;-7648583705973 -51 45345991;6137182695061 -50 45345990;-1580\
    0513698581 -50 45345935;165010109059 -47 45345933;-14101460562945 -51 45345931;-6553776631\
    957 -50 45345930;-9992934755269 -50 45345927;-7091704101109 -49 45345926;-1789314067499 -5\
    0 45345925;108365712115 -49 45345924;12850735715153 -51 45345903;5394554735931 -50 4534589\
    8;3605162060707 -51 45345895;3752022467129 -51 45345894;3572142111133 -49 45345892;-844656\
    7227757 -51 45345891;-8454509260599 -51 45345807;-32880690509403 -51 45345805;-15395106100\
    29 -51 45345803;-12118057878021 -50 45345802;-5785982504765 -51 45345799;1339332537277 -4\
    8 45345798;2870823029891 -48 45345797;-5851969678673 -51 45345796;2372257064217 -50 453457\
    95;-4892842891625 -50 45345793;11251538319825 -50 45345792;-5968928295729 -51 45088175;-46\
    41656265367 -50 45088173;46664339535 -50 45088109;-1061999193257 -51 45088107;-37830304719\
    7 -48 45088015;385183136179 -47 45088013;-5092547303515 -51 45088011;-14368261906641 -51 4\
    5088009;6502602224981 -50 45088008;-11602491587657 -50 45087951;-3217039562809 -50 4508794\
    9;4961922190975 -51 45087947;2343192752827 -51 45087945;2264446806611 -49 45087944;-171751\
    5482071 -51 45087943;-1013155535439 -48 45087942;9503093538683 -51 45087917;2900506164759\
    7 -51 45087915;9948140504257 -50 45087912;-785257970915 -51 45087910;2335079022623 -49 450\
    87909;-13247652098883 -50 45087855;20275320108765 -51 45087853;-16092493883957 -51 4508785\
    1;33860641137671 -51 45087849;-3823721535011 -50 45087848;5325888041467 -51 45087847;25955\
    0734161 -47 45087846;-7489564112759 -50 45087845;956250696491 -47 45087844;-2443436909561 \
    -51 45087843;3748324961469 -49 45087791;-16865295526319 -51 45087789;-5654148808319 -50 45\
    087787;-889715612369 -47 45087785;2765718791371 -51 45087784;25177502805939 -51 45087783;-\
    413579898279 -47 45087782;619309432037 -48 45087781;-892866211623 -49 45087780;20817724346\
    481 -51 45087779;-4797783316417 -49 45087778;352398489827 -49 45087777;11409533158707 -50 \
    45087757;127977299147 -48 45087755;3628317994255 -51 45087752;-4326749199083 -51 45087750;\
    -1338772537633 -46 45087749;-13696080043057 -50 45087747;-5202891917677 -49 45087745;85931\
    54284071 -51 45087744;65142296789 -49 45087151;-14079282045861 -51 45087149;2373373539151\
    5 -51 45087085;731100896255 -48 45087083;-2293819008707 -51 45086991;-6789483269005 -51 45\
    086989;-1990070354879 -51 45086987;-1089216646273 -51 45086927;-1122170754247 -49 45086925\
    \x3b947688004651 -50 45086923;15226815658535 -51 45086893;769114492153 -46 45086891;-92042\
    34785435 -51 45086888;-6601477460669 -51 45086886;-14186491225067 -51 45086885;12779190721\
    17 -51 45086831;-149971542833 -47 45086829;5561022331911 -51 45086827;4785246903519 -51 45\
    086825;-592174627179 -50 45086824;-4220794788285 -51 45086823;1413721818145 -50 45086822;1\
    061230866643 -47 45086821;-2550056913263 -49 45086820;-13769592209307 -51 45086819;2337551\
    9293941 -50 45086767;-22648884348377 -50 45086765;-4545974230115 -49 45086763;14599339137\
    7 -49 45086761;997252389393 -50 45086760;1492747233551 -48 45086759;173048489033 -46 45086\
    758;3821444859677 -50 45086757;-18406491666207 -51 45086756;6612379311209 -51 45086755;583\
    2305196473 -51 45086754;-7682803538623 -51 45086753;16436567698229 -51 45084079;-140398532\
    36395 -51 45084013;-22492236832693 -51 45083951;-2483595712667 -50 45083949;-177112025640\
    7 -50 45083947;11235971268095 -51 45083945;-8010258431857 -51 45083919;5449429596503 -50 4\
    5083917;-39542583951 -48 45083915;-142693650319 -50 45083913;8504278982013 -51 45083912;13\
    3453404051 -50 45083885;9609693000133 -51 45083881;7051728224867 -51 45083880;-32904612696\
    57 -49 45083855;6909883212531 -50 45083853;-2124081766459 -51 45083851;13862715301065 -51 \
    45083849;-2505391876409 -51 45083848;-5873604749143 -51 45083847;18739914733891 -51 450838\
    46;15280564230881 -51 45083823;-2565194946851 -48 45083821;4346234250331 -51 45083819;-249\
    77359979109 -51 45083817;21006604319 -50 45083816;8598446101957 -51 45083815;694624265571\
    3 -50 45083814;-21635630270429 -51 45083813;38248853679 -45 45083791;4219342878289 -51 450\
    83789;4222169544083 -50 45083787;-5036834901885 -51 45083785;-5315440475719 -49 45083784;-\
    1828986682105 -51 45083783;-1617090863277 -49 45083782;-31325104096429 -51 45083781;367727\
    888221 -51 45083780;-13995164129239 -50 45083759;7563745745429 -51 45083757;-768293389699\
    1 -50 45083755;8072128447023 -49 45083753;-588508300123 -51 45083752;24845577133377 -51 45\
    083751;24769986311485 -51 45083750;12853149054199 -50 45083749;-3692981529503 -51 45083748\
    \x3b-191450847737 -47 45083747;4297822569077 -49 45083695;-5394102708819 -51 45083693;-382\
    6909976073 -50 45083691;-3460031811511 -51 45083689;-4629451044887 -50 45083688;-220874878\
    78037 -51 45083687;7094619556671 -51 45083686;12370498664191 -50 45083685;-35356769681 -5\
    0 45083684;6095352389255 -49 45083683;12418561432029 -51 45083681;-432184197577 -51 450836\
    63;-11079378653655 -51 45083661;-6165406568889 -51 45083659;-21632286055451 -51 45083657;-\
    5707390080011 -50 45083656;3581899563879 -49 45083655;-5852408484971 -49 45083654;31174737\
    97149 -48 45083653;-637822938171 -50 45083652;-26667748894357 -50 45083651;-1146296669773 \
    -48 45083649;15730533585181 -51 45083648;983151021951 -48 45082031;-10224755628381 -51 450\
    81871;-5218438770503 -49 45081869;-21080078029005 -51 45081865;334172985373 -50 45081864;8\
    786783029209 -51 45081807;11715554166691 -51 45081801;-5573576493699 -50 45081800;27344272\
    47611 -49 45081799;-22588748773631 -51 45081773;-8202288057893 -51 45081768;-90828438865 -\
    50 45081766;604785494471 -47 45081765;-6274738498541 -49 45081711;-3597289610267 -51 45081\
    709;1022429427429 -51 45081705;-13644793009025 -51 45081704;-7729882688899 -49 45081703;43\
    31997103039 -51 45081702;-3242613018665 -48 45081701;11089630734045 -51 45081613;191479470\
    8695 -49 45081608;4699030345155 -50 45081606;1201959144049 -51 45081605;-619435062879 -47 \
    45071855;-22636017994749 -51 45071791;-312737382797 -50 45071727;371892095459 -50 45071725\
    \x3b-9996983581921 -51 45071723;-46652371435 -42 45071663;-2257967236243 -48 45071659;-176\
    91704365549 -51 45071631;-4169692536189 -50 45071629;-212363453449 -47 45071627;-215117795\
    7015 -51 45071625;-1559315562023 -51 45071624;-233479431449 -49 45071599;8385530048261 -5\
    1 45071597;2460173146599 -50 45071595;6119199203623 -51 45071593;-2486619340737 -51 450715\
    92;1267123877095 -51 45071567;-4641433017735 -51 45071565;-461644896935 -47 45071563;-6320\
    150232369 -50 45071561;-7835611158507 -51 45071560;-4718474768755 -49 45071559;12278145034\
    211 -51 45071558;-96131169233 -46 45071535;10811586148455 -51 45071533;2432161914195 -49 4\
    5071531;5345689060231 -51 45071529;6398369314963 -50 45071528;-705791041791 -51 45071527;1\
    2633784883521 -50 45071526;527472955381 -48 45071525;-2483872699231 -50 45071471;-23677263\
    414181 -51 45071469;13573849505523 -51 45071467;9849232854687 -51 45071465;-2252317625297 \
    -49 45071464;-1762400874439 -50 45071463;-10217756415055 -50 45071462;16122538024045 -51 4\
    5071461;11074894818155 -51 45071459;-2078026141315 -49 45071439;19158066008027 -50 4507143\
    7;-24316568572143 -51 45071435;16879650906207 -51 45071433;-509594402663 -48 45071432;8700\
    225198741 -51 45071431;-8704356431757 -50 45071430;-635694819365 -50 45071429;301996599555\
    47 -51 45071427;-264876622245 -49 45071426;-4415757451157 -49 45071407;-13443221875797 -5\
    1 45071405;-810732285381 -49 45071403;1850385670851 -51 45071401;9189585916879 -50 4507140\
    0;-2233969225787 -50 45071399;8527264011143 -49 45071398;-38223575669633 -51 45071397;-299\
    5370167917 -51 45071395;4082516763705 -51 45071394;3586256016157 -49 45071393;-18245598170\
    33 -50 45071375;4498814655405 -49 45071373;-21758994396421 -51 45071371;1666978398189 -50 \
    45071369;-1993389483263 -49 45071368;8569671334097 -51 45071367;-1107050344143 -51 4507136\
    6;96035094307 -46 45071365;-1889264927717 -50 45071363;7064841606271 -51 45071362;23170663\
    285865 -51 45071361;107986421445 -47 45071360;-7967260454961 -50 45070831;10906765823727 -\
    51 45070767;15385119811605 -51 45070703;3758300794369 -50 45070701;1216148025695 -48 45070\
    699;-162110154365 -49 45070607;451733617515 -48 45070605;1846179601889 -51 45070603;-22604\
    66813303 -50 45070575;1548505740839 -49 45070573;-832934935607 -49 45070571;1743241227659 \
    -49 45070543;10952645186397 -51 45070541;887428972345 -49 45070539;-4466861265865 -50 4507\
    0511;5515471119427 -49 45070509;7289715435501 -50 45070507;308569026551 -45 45070504;-4183\
    99275583 -51 45070503;6038522064887 -51 45070502;11292257783737 -50 45070501;-271033012562\
    31 -51 45070447;-3019911217635 -50 45070445;8970730450003 -51 45070443;-6161235525563 -50 \
    45070440;-12368750465113 -51 45070439;-398558426475 -49 45070438;-4803325956299 -49 450704\
    37;-15574232657013 -51 45070435;-18380312461909 -51 45070415"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 3476).take 462) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice006.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice007.rows).drop
        404).take 462 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.two 404 462 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice006.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice007.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 4383).take 290) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice008.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice009.rows).drop
        287).take 290 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.two 287 290
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice008.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice009.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice011.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 752
    (certificateNumeral% "649592431677846237438512261320502058686130676942886904049290972286154\
    2918833956710318788764350686271230026532604340052279885729203244788396718645148723777021\
    6018860110602728679108091693875659842000701885430877486197120606854048041039281552395531\
    654394558170746383572389420168481508613794474")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 3476).take 462)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 4383).take 290)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "4753681513863 -50 45070413;-130774190\
    3609 -50 45070411;334623060691 -51 45070408;-2064630076233 -49 45070407;12344092318641 -5\
    1 45070406;-7483763557883 -50 45070405;-9382316696107 -51 45070403;28058726329 -46 4507040\
    2;5874502111895 -49 45070383;-100534367717 -47 45070381;13198691377309 -51 45070379;-21902\
    19332421 -51 45070376;1501083352565 -50 45070375;-1749401617063 -51 45070374;-670211080572\
    3 -50 45070373;-8314977621457 -49 45070371;-7600211212687 -50 45070370;950849631257 -49 45\
    070369;-6681619550899 -51 45067759;-347983470537 -47 45067695;7209697626353 -51 45067631;1\
    808026226991 -51 45067629;-9187042685717 -50 45067567;-3391733414971 -51 45067565;-2350106\
    89963 -51 45067563;-8341931212291 -51 45067561;-16850568984375 -51 45067535;-1358216576660\
    7 -51 45067533;-3360332071025 -50 45067531;22926111083953 -51 45067529;1543471712975 -51 4\
    5067528;-924056485935 -49 45067503;-24359949772451 -51 45067501;12802575653625 -51 4506749\
    9;13814872317759 -50 45067497;-239502450693 -49 45067496;-2945032060403 -51 45067495;-1678\
    3388824877 -51 45067471;-2089166873665 -51 45067469;-10697229803299 -51 45067467;316077047\
    4453 -51 45067465;8115001735753 -50 45067464;-1268068876969 -49 45067463;-13689753980541 -\
    51 45067462;-5010021317809 -51 45067439;13617811342039 -51 45067437;584722208447 -46 45067\
    435;7126022783659 -50 45067433;3648959313095 -50 45067432;15272701710229 -50 45067431;-864\
    3822980817 -51 45067430;12877281192311 -51 45067429;-6525422283807 -51 45067375;1839556685\
    7297 -51 45067373;-23349790715 -49 45067371;-2893714606479 -48 45067369;-3146253557825 -5\
    1 45067368;1654856792415 -49 45067367;4800218881917 -51 45067366;294522311655 -50 45067365\
    \x3b580797376431 -48 45067363;-13700524846625 -51 45067311;-4593766053791 -50 45067309;-53\
    89536762549 -50 45067307;-2161161302003 -49 45067305;-5810218800637 -50 45067304;-37559132\
    40155 -49 45067303;-21990129110931 -51 45067302;576318041641 -51 45067301;3851557278823 -5\
    0 45067299;-92221412767 -50 45067297;-1956316079315 -50 45067279;-22569587703641 -51 45067\
    277;515079420263 -51 45067275;-7328307217639 -50 45067273;13781809603761 -51 45067272;4446\
    532601129 -50 45067271;1349393487535 -50 45067270;33839700665283 -51 45067269;-72806448030\
    99 -51 45067267;-94209363721 -47 45067265;-25338722573443 -51 45067264;-513831720873 -46 4\
    5065711;-6568732316915 -49 45065647;-6120461178505 -51 45065583;6039115475211 -51 45065519\
    \x3b24585408863407 -51 45065517;-812535952213 -51 45065515;148962768667 -51 45065513;54366\
    08736697 -51 45065487;-2133721204121 -49 45065485;458177780691 -48 45065483;489546122685 -\
    50 45065481;-538459118173 -50 45065480;7040429726167 -51 45065455;-4991269821679 -50 45065\
    453;-3536332311223 -51 45065451;-1618411632821 -47 45065449;-3385344348665 -48 45065448;-4\
    727156485949 -51 45065447;-10719152225591 -50 45065423;-22372284532477 -51 45065417;355992\
    064691 -49 45065416;-3671070478219 -50 45065415;-6377874646489 -49 45065391;-1099225252284\
    9 -51 45065389;-8098499519137 -51 45065387;824360816729 -47 45065385;2625595204585 -51 450\
    65384;1065545468841 -48 45065383;-13572409149547 -51 45065382;-1407981422029 -48 45065327;\
    2848024162229 -50 45065325;-115905598139 -44 45065323;1198486447777 -51 45065321;-66388476\
    8775 -49 45065320;-5717321239469 -50 45065319;2104569590079 -51 45065318;-458840024741 -5\
    1 45065317;-7365278969951 -51 45065315;21663087441947 -51 45065231;16060837733899 -51 4506\
    5229;-8101311937 -44 45065227;-545535321709 -46 45065225;-9195614595105 -50 45065224;-1285\
    1990335113 -51 45065223;-2456958790203 -50 45065222;-3486169253191 -51 45065221;-981354695\
    581 -50 45065219;-489359877961 -51 45065216;-11654642908057 -51 45063599;9257056316099 -5\
    1 45063597;-14104190228097 -51 45063533;-5631729967709 -51 45063439;-6368305154263 -49 450\
    63437;-7092528488659 -49 45063435;1432595735223 -50 45063433;111733879855 -47 45063432;265\
    7725147995 -50 45063375;2172895935077 -51 45063373;3590270864311 -51 45063371;-12374216185\
    197 -50 45063369;-6573467161017 -51 45063368;5134190242853 -51 45063367;-303267877387 -49 \
    45063366;2309009826365 -51 45063341;4821004833317 -50 45063339;13042811563163 -51 45063336\
    \x3b-9432025598011 -50 45063334;5974075828601 -50 45063215;-3095112993151 -51 45063213;-17\
    44846588281 -51 45063211;-28013724990595 -51 45063209;10409899789047 -51 45063208;-1441136\
    7657805 -51 45063207;-299979032567 -47 45063206;683412922197 -46 45063205;-883995660567 -5\
    0 45063202;1252065567167 -51 45063201;2995908931531 -51 45063181;1067798510765 -50 4506317\
    9;16997639466353 -51 45063176;3738053706765 -49 45063174;-554609944037 -47 45063173;329017\
    67988653 -51 45063169;-3479988491 -38 45063168;8992763192439 -51 44957167;2619436111981 -5\
    1 44956975;3699267680601 -49 44956973;-10226174402113 -51 44956969;5959892077819 -51 44956\
    943;-9656386388915 -51 44956941;6115625503437 -50 44956939;14494746348135 -51 44956937;-40\
    99935655759 -51 44956936;-5320245264565 -49 44956879;-6906745913451 -50 44956873;-94800723\
    3341 -46 44956872;2109477466587 -51 44956870;-10683279002885 -50 44956847;1475498087223 -4\
    7 44956841;-33075977045633 -50 44956840;-866385894273 -51 44956838;-5861517676423 -50 4495\
    6837;372460066275 -50 44956815;198058412423 -50 44956809;13202308499137 -50 44956808;20925\
    493632973 -51 44956806;-2096237800195 -51 44956805;290420697665 -48 44956804;1377077330937\
    7 -51 44956751;20955385972951 -51 44956749;16981226223899 -49 44956747;-23127194749987 -5\
    1 44956745;-27338243495083 -51 44956744;-505359554451 -49 44956742;-4805363008509 -50 4495\
    6741;-11024708876213 -51 44956740;-5071262092711 -49 44956739;10564973086063 -51 44956738;\
    41505168829489 -51 44956687;6388461199033 -50 44956685;-976647192953 -48 44956683;93336028\
    97349 -50 44956681;968817384873 -48 44956680;-8667543691007 -51 44956678;40139639509839 -5\
    1 44956677;-756844276193 -48 44956676;13300210559363 -50 44956675;21535101309455 -51 44956\
    674;656295888917 -48 44956673;-9130803395977 -51 44956672;2474193846381 -50 44955119;39313\
    65048043 -51 44955055;14748044998389 -50 44954991;-3652800026977 -48 44954927;124124290836\
    59 -51 44954925;-2218548895865 -51 44954923;4292467127499 -51 44954921;-22327586459917 -5\
    1 44954895;334306630243 -49 44954893;2016715414679 -51 44954891;7218524168711 -51 44954889\
    \x3b-12748511703591 -51 44954888;39748800057687 -51 44954831;18467535391687 -50 44954825;2\
    1360983645485 -50 44954824;38966737324079 -51 44954799;-811153267329 -51 44954797;-1255783\
    4869897 -51 44954795;12678769016931 -50 44954793;27722080560963 -50 44954792;-60001834449 \
    -42 44954790;-1270995202415 -47 44954789;-1000319355129 -47 44954767;-3110119758935 -50 44\
    954765;1956050705199 -50 44954763;-426400966149 -49 44954761;-2435445806879 -49 44954760;-\
    2390524344261 -50 44954758;-972963655045 -48 44954757;-2609021522711 -51 44954735;-4130878\
    433947 -51 44954733;2366855891211 -51 44954731;368494837513 -47 44954729;-545806850821 -4\
    9 44954728;-1752447338951 -50 44954726;16969700533969 -51 44954725;-30026464255 -43 449547\
    24;-4303414893977 -51 44954723;1595973908625 -48 44954703;1708076397375 -48 44954701;16404\
    46803337 -49 44954699;4482720118737 -51 44954697;-2837169643735 -49 44954696;2353634659109\
    1 -51 44954694;-22209737199515 -51 44954693;4569954651537 -49 44954692;-1873596186239 -51 \
    44954691;6923291623633 -51 44954690;978862437183 -50 44954639;-16504255930509 -51 44954637\
    \x3b-2007009915635 -51 44954635;-1898915026503 -48 44954633;12285253295723 -50 44954632;-1\
    426379604493 -48 44954630;11454365281 -48 44954629;106360210023 -48 44954628;1947395045791\
    3 -51 44954627;-6330929946925 -49 44954626;-9892445402053 -51 44954624;-4527337801889 -51 \
    44948911;-2697055880759 -51 44948909;2988111657019 -50 44948847;15537042411853 -51 4494884\
    5;24473954180365 -51 44948843;10662338528409 -51 44948783;5735493056375 -50 44948781;-2775\
    5025212839 -51 44948779;10848984422423 -51 44948749;22239494812813 -51 44948747;8378490072\
    311 -50 44948745;26631521775903 -51 44948687;-1497121229767 -51 44948685;-32469928071369 -\
    51 44948683;14727139387391 -51 44948681;2902346903895 -51 44948680;-1659266629203 -48 4494\
    8678;-309147619339 -51 44948655;-7912147232933 -50 44948653;37046941108479 -51 44948651;-1\
    3701290233293 -50 44948649;569186869079 -46 44948648;10198128557173 -50 44948646;-85115387\
    91667 -50 44948645;-8382069381953 -51 44948623;-16741698654037 -51 44948621;5456516691013 \
    -51 44948619;22822869765 -48 44948617;2282289731493 -51 44948616;-6684452679703 -51 449486\
    14;-14633820348517 -51 44948613;-411478063773 -48 44948612;3533811000305 -48 44948559;-213\
    1093528825 -50 44948557;-12293824786417 -51 44948555;7883368104161 -51 44948553;8731760063\
    155 -51 44948552;2247432458653 -47 44948550;2277639861787 -51 44948549;-16299735257837 -5\
    1 44948548;-10939767708389 -51 44948546;-1694566342979 -51 44948527;-98633529329 -49 44948\
    525;-13824927893653 -51 44948523;-2064030146387 -49 44948521;-8481417758581 -49 44948520;-\
    14953063751003 -51 44948518;-7525690959589 -49 44948517;10686919992439 -50 44948516;-22565\
    24428911 -48 44948514;-1640453159227 -51 44948513;6548484035641 -50 44948495;1163255902841\
    9 -51 44948493;323359148597 -50 44948491;-99040841657 -50 44948489;-4013834500379 -50 4494\
    8488;-6735784535363 -49 44948486;34396978550471 -51 44948485;782750001385 -48 44948484;400\
    0154175269 -51 44948482;12582561633797 -50 44948481;4795982664549 -50 44948480;-2353510373\
    2725 -51 44947887;9462764485675 -51 44947885;-329459476627 -48 44947823;3711483219423 -50 \
    44947821;1701051945615 -51 44947819;-17043203973035 -50 44947759;9946282282261 -51 4494775\
    7;-4260313001649 -50 44947755;-8222052392419 -51 44947663;-13293626729209 -51 44947661;298\
    4973737965 -49 44947659;3129225031503 -50 44947631;14282423251347 -51 44947629;-1334653170\
    143 -48 44947627;-961296660597 -51 44947625;6018681916803 -50 44947622;-35502569716525 -5\
    1 44947621;2449559405093 -50 44947597;2055708684135 -51 44947595;4734833364939 -49 4494759\
    3;1731454423657 -48 44947590;-5968177250335 -51 44947589;8475490203117 -51 44947533;-27830\
    76550507 -51 44947531;-802473502051 -49 44947529;-62983698695 -49 44947526;-6276370893415 \
    -51 44947525;9348506886877 -50 44947501;882052891659 -50 44947499;4886102467969 -49 449474\
    97;-3739849764337 -50 44947494;-488519281863 -49 44947493;13444336464945 -51 44946863;7258\
    430680849 -49 44946861;10431608904023 -50 44946797;2322623531629 -50 44946735;-12869387446\
    429 -51 44946733;4951758377913 -50 44946731;-239887737571 -50 44946729;-29331770189399 -5\
    1 44946703;-106315586048069 -51 44946701;-9970991916809 -51 44946699;-9081967746081 -51 44\
    946697;24739154566199 -51 44946696;-8354789308773 -51 44946639;-1945118011171 -48 44946637\
    \x3b-9473992837105 -51 44946635;-13889095035383 -51 44946633;-16525881765847 -51 44946632;\
    -9952996819631 -51 44946630;-559648934797 -51 44946607;-17638355915161 -51 44946605;294913\
    5938887 -49 44946603;-2828761110375 -51 44946601;9990666980265 -50 44946600;149533168869 -\
    45 44946598;3505211050727 -50 44946575;1444488811117 -51 44946573;2901701048051 -48 449465\
    71;-3848827147317 -50 44946569;-6159415773233 -49 44946568;1551235804195 -51 44946566;-792\
    1706005581 -50 44946565;-15078469125197 -51 44946564;9596162021727 -50 44946509;7135644312\
    75 -51 44946505;-3420582443069 -51 44946504;14241339025133 -51 44946502;9698304212383 -51 \
    44946501;3087064294283 -51 44946500;-18081751644697 -51 44946447;-19638493867225 -51 44946\
    445;-15253990649405 -50 44946443;6343256081339 -51 44946441;-13541521775129 -51 44946440;-\
    4361984490245 -50 44946438;-8056798200647 -51 44946437;1321549277247 -50 44946436;98443022\
    8495 -51 44946434;13033983941321 -50 44946432;-1548850910779 -51 44942767;18806294653349 -\
    51 44942765;157151518363 -45 44942701;-3624623361 -44 44942639;-24933667559065 -51 4494263\
    7;275952348535 -49 44942635;6470410963521 -51 44942633;-1112494202775 -47 44942607;-211807\
    5097161 -50 44942605;3241481077557 -50 44942603;20182868927279 -51 44942601;2321608366938\
    7 -51 44942600;-1888544730759 -48 44942543;-6360246666475 -51 44942541;-4802034238053 -51 \
    44942539;304497207569 -48 44942537;10823261884567 -51 44942536;-1856890946261 -51 44942534\
    \x3b-1189466873213 -48 44942511;7601910017139 -49 44942509;2080515972145 -49 44942507;-198\
    13164110577 -51 44942505;1520103204565 -51 44942504;-6754701201489 -50 44942502;1590057434\
    5401 -51 44942479;-465602535533 -46 44942477;-208492169529 -48 44942475;-1441808024691 -5\
    1 44942473;17564478465335 -51 44942472;-4604120151425 -50 44942470;-9142290741307 -51 4494\
    2469;6509316114437 -51 44942468;-2432399668083 -50 44942351;1190936552157 -50 44942349;-28\
    00906170889 -51 44942347;9057302219579 -50 44942345;32534395130991 -51 44942344;-184617370\
    72949 -51 44942342;2046707904675 -50 44942341;8723495151019 -51 44942340;5314312714623 -5\
    0 44942336;1759768719025 -50 44940783;-17193733880283 -51 44940591;3374887202621 -50 44940\
    559;4923028398413 -51 44940557;-1084625576251 -48 44940555;-4493726279731 -51 44940553;-66\
    62498520187 -50 44940552;-2749964985701 -51 44940495;21911768632617 -51 44940489;-51422183\
    2065 -46 44940488;-2720306080601 -50 44940486;-2221836241963 -50 44940463;-58069218425 -4\
    2 44940457;6100583777729 -51 44940456;22179883449261 -51 44940454;-10611522035335 -49 4494\
    0453;-650849382977 -47 44940367;39442561677829 -51 44940365;1049086955995 -49 44940363;-36\
    25809581215 -50 44940361;-1081691486419 -51 44940360;22784305812661 -50 44940358;-46640066\
    08525 -49 44940357;-28161227338567 -51 44940355;2925583966603 -51 44940354;13860457238135 \
    -51 44940303;9519675010665 -50 44940301;-5455884429967 -50 44940299;3261377680777 -48 4494\
    0297;3971233075853 -49 44940296;-18640453717769 -51 44940294;19611289424743 -51 44940293;3\
    1820434983245 -51 44940291;5989769951551 -50 44940290;-7904982929235 -50 44940289;-6397144\
    09011 -48 44940288;-10743411667041 -51 44938735;4720409288605 -51 44938607;4648406825009 -\
    51 44938543;-2325255365037 -49 44938539;-5147217151847 -48 44938511;1650854778073 -50 4493\
    8507;-13899093680433 -51 44938505;-3743219532519 -51 44938504;8169130188101 -51 44938447;-\
    4290473435939 -51 44938441;5232200593739 -51 44938440;26364943283451 -50 44938415;98016407\
    45237 -51 44938411;-4184782326017 -51 44938409;12339505164429 -50 44938408;-812142648027 -\
    48 44938406;-12530081933837 -50 44938405;1056880433489 -51 44938351;-721483641513 -49 4493\
    8347;-19695488388757 -51 44938345;10183875077023 -51 44938344;11411280057 -42 44938342"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 3938).take 505) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice007.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice008.rows).drop
        354).take 505 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.two 354 505
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice007.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice008.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 4673).take 214) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice009.rows.drop 65).take
        214 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.one 65 214
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice009.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice011.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 719
    (certificateNumeral% "681246825654517695711464847543365781257940914559564693627455805779249\
    9380900367672374861172068741059791147039615940958349432742559248083226635216781895033658\
    3404025957472893327356070964253836214542644128926493342339716253054596863989234499057136\
    46237891843746326588813118042259361038297244631040")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 3938).take 505)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 4673).take 214)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "14648233213983 -51 44938341;206697448\
    3955 -49 44938339;-11373710917263 -50 44938319;-3421866082789 -51 44938315;9126581570431 -\
    51 44938313;-24744274669881 -51 44938312;-14186896457989 -50 44938310;-6830246921781 -51 4\
    4938309;1229932505109 -48 44938307;2819782743913 -50 44938306;12505475286529 -49 44938255;\
    351316497 -45 44938251;-10042286810441 -50 44938249;224356468445 -51 44938248;331312124796\
    1 -50 44938246;-81029791257999 -51 44938245;5105905842381 -50 44938243;4957682002099 -51 4\
    4938242;-835279768195 -47 44938240;4335831352459 -48 44932527;3096435307543 -49 44932525;6\
    911313172455 -50 44932463;12017966939495 -51 44932461;8897794659371 -50 44932459;-85274320\
    9459 -49 44932399;1733668671567 -50 44932397;-5134378399175 -51 44932395;-3818312986821 -5\
    1 44932393;-17567134595629 -51 44932367;16667688847533 -51 44932365;-7966348601253 -50 449\
    32363;10335985112021 -51 44932361;1329732571487 -48 44932360;98559348623 -49 44932303;7353\
    357841603 -51 44932301;5132322665355 -51 44932299;-15907935826837 -51 44932297;-2112658109\
    4061 -50 44932296;10934197780495 -50 44932294;2705027177639 -51 44932271;175560510925 -48 \
    44932269;-11497540614359 -50 44932267;-28009674158717 -51 44932265;-14790715349199 -51 449\
    32264;-20798663363925 -50 44932262;11444175489839 -50 44932261;-1411767201085 -51 44932175\
    \x3b592801969873 -48 44932173;786077713055 -50 44932171;26461975885859 -51 44932169;-27957\
    604525683 -51 44932168;13006244016561 -50 44932166;252562584255 -45 44932165;305268677547\
    3 -51 44932162;2145795625115 -49 44932143;1248354129899 -50 44932141;9029983543297 -50 449\
    32139;189898227707 -49 44932137;6454593101933 -51 44932136;-8491840855679 -51 44932134;-10\
    188491493031 -49 44932133;1057108921989 -50 44932130;27189654797917 -51 44932129;915882515\
    4163 -50 44932111;-1501254893513 -49 44932109;-21567172190743 -51 44932107;-6605064638731 \
    -49 44932105;1144818520267 -49 44932104;8414783881027 -51 44932102;-11608154195417 -49 449\
    32101;-3040593938845 -50 44932098;15887949387527 -51 44932097;-5843580617399 -51 44932096;\
    -6344756217137 -50 43515311;-8403348461201 -51 43515215;-6342475057139 -51 43515213;782017\
    3914703 -51 43515210;-15229092748767 -51 43515119;2680504192435 -49 43515117;580895744988\
    5 -50 43515114;-5267247833133 -51 43515112;10395120647131 -51 43515111;-1223762855649 -50 \
    43515087;7322992160641 -50 43515082;17217108305999 -51 43515079;50105371899 -46 43515055;4\
    306659936411 -49 43515053;131991939049 -46 43515050;4752763499341 -51 43515047;67911817657\
    59 -51 43515046;26090163419 -44 43515045;-710860722029 -50 43515023;-5356726478071 -49 435\
    15021;-19097554552035 -51 43515018;-19842778122495 -51 43515015;-2881306014701 -49 4351501\
    4;3006505171717 -50 43515013;780018111879 -50 43515012;-6461507511495 -50 43514959;1931018\
    203665 -48 43514957;446687468607 -48 43514954;-4734468416271 -51 43514952;32095514142383 -\
    51 43514951;8053690211731 -51 43514950;4099569710211 -51 43514949;-2460242362815 -51 43514\
    948;-1450069199219 -51 43514947;-1333012101287 -49 43514946;3828856238911 -51 43514927;-88\
    08853037413 -51 43514922;-20181422859349 -51 43514919;15532928965185 -51 43514917;-7131798\
    26761 -48 43514916;-16038761799047 -50 43514914;-877533072537 -48 43514895;-1198303708551\
    9 -51 43514893;-13077405819905 -51 43514890;-22006046719675 -51 43514887;-609671676375 -5\
    0 43514886;-1675172029239 -51 43514885;-16906439156799 -51 43514884;-566466051095 -51 4351\
    4882;1827141735507 -50 43514881;-93979883001 -47 43514880;1708988710669 -49 43513263;29088\
    52312371 -51 43513007;-8432909962577 -51 43513005;-883554382223 -49 43513002;-813287339364\
    5 -51 43512997;-7225502478049 -51 43512975;689872396439 -50 43512973;-24373218791099 -51 4\
    3512970;-5151507125469 -51 43512966;-1366909381483 -50 43512965;2538077291253 -49 43512964\
    \x3b1445766670181 -50 43512911;-2854894515429 -47 43512909;-5433663631499 -49 43512906;131\
    13233147853 -51 43512904;8729095704371 -50 43512903;26166133796785 -51 43512902;1273752116\
    3377 -49 43512901;-1477632537799 -48 43512900;-13501161970849 -50 43512899;12697839753121 \
    -51 43512898;2179341564519 -49 43512847;-6885456796043 -50 43512845;-2245367254831 -49 435\
    12837;-7909223094171 -51 43512836;-11382441059765 -51 43512834;-5301524654129 -49 43512832\
    \x3b-24226846701729 -50 43507119;-1322133218525 -50 43506863;4602901801705 -51 43506861;-2\
    1170788691577 -51 43506858;6448915041793 -50 43506853;-11051034163065 -50 43506831;-605399\
    6935047 -51 43506829;-7408995067787 -51 43506826;-16817197125233 -51 43506824;178504626886\
    1 -48 43506821;-1848302468205 -49 43506820;9236096655201 -51 43506767;-7956385385983 -51 4\
    3506765;-13548019757863 -51 43506762;2067035534917 -51 43506760;2809774651561 -50 43506758\
    \x3b407133852149 -46 43506757;24009467085827 -51 43506756;-4356971321181 -51 43506754;2395\
    237901393 -48 43506735;-6483374072487 -50 43506733;-2263708665905 -50 43506730;36646967642\
    77 -50 43506728;15062856412897 -51 43506727;3814034547219 -49 43506726;1116292759439 -48 4\
    3506725;5501390800681 -51 43506724;4369129877995 -49 43506722;887466448029 -47 43506721;-2\
    3596200937113 -51 43506701;9909543649913 -51 43506693;10274731481781 -51 43506692;44360934\
    32033 -49 43506690;-13053180258731 -51 43506689;-2458956889091 -51 43506688;3696334448461 \
    -50 43449775;-12410103799315 -51 43449679;21640233560945 -51 43449677;4626680404467 -50 43\
    449674;-5897827540513 -51 43449583;-89913966369 -50 43449581;5926886656925 -49 43449578;35\
    09524708313 -50 43449576;8417373547507 -51 43449575;532218294415 -51 43449519;567510305397\
    1 -51 43449517;15032560596655 -51 43449514;838569193467 -48 43449511;3482259451747 -51 434\
    49509;10865839759 -41 43449423;-7185519583281 -50 43449421;29883735852259 -51 43449418;259\
    6002385561 -49 43449416;26718151164061 -51 43449415;1479317963557 -49 43449413;-9891833151\
    321 -50 43449411;2887250210475 -50 43449410;22421518981 -46 43449391;-11776190753051 -51 4\
    3449389;9970877022795 -50 43449386;20469407001341 -51 43449383;29944059436019 -51 43449381\
    \x3b-20686627905615 -51 43449380;6421479056219 -51 43449378;5321397681821 -50 43449377;165\
    5443462885 -49 43449359;23477852319643 -51 43449357;2131026269783 -48 43449354;89480477779\
    45 -51 43449351;14561068697599 -51 43449349;-8046350266683 -49 43449346;-11212372321489 -5\
    0 43449345;-1300484727627 -51 43449344;1435213488853 -48 43441583;898626633929 -50 4344148\
    7;949276203859 -51 43441485;-978969396481 -50 43441482;21765807877583 -50 43441421;7395309\
    469549 -50 43441418;1417377690971 -51 43441391;-812999413353 -50 43441389;576946600545 -4\
    7 43441386;-3690937169765 -51 43441384;12645342035 -51 43441383;-22927680222727 -51 434413\
    27;-12514654676725 -50 43441325;-10784617889557 -50 43441322;-879986475159 -51 43441320;-3\
    3863850063527 -51 43441319;-6307406819529 -51 43441317;-9831913804723 -51 43441231;2186870\
    774229 -50 43441229;-1446560949175 -50 43441226;-1906266151251 -49 43441224;2546891589075\
    7 -51 43441223;3844996866053 -49 43441221;2349591540461 -51 43441218;-1450227090511 -49 43\
    441199;-2615416377847 -50 43441197;9331815481051 -51 43441194;1204247569675 -47 43441192;-\
    3431146644431 -49 43441191;-4391590159949 -49 43441189;6201222631383 -51 43441188;11718704\
    336739 -51 43441186;5646726763607 -51 43441185;13162852270985 -51 43441167;3814745212875 -\
    51 43441165;12701659390917 -51 43441162;43743966183735 -51 43441160;13173558988229 -51 434\
    41159;-24505335920645 -51 43441157;-2526447363135 -49 43441154;-12468090821665 -51 4344115\
    3;2624738252249 -49 43441152;2721076571029 -48 43433391;8733713675861 -51 43433295;-119066\
    3416185 -50 43433293;-1173384800603 -50 43433290;117135173417 -47 43433199;-1689596354573 \
    -51 43433197;25214385550037 -51 43433194;-8240977878709 -51 43433192;871786319141 -48 4343\
    3191;-4337565674425 -51 43433135;13228093107529 -50 43433133;-1594493300365 -50 43433130;-\
    22047848934663 -51 43433127;152592235995 -51 43433125;17527823862917 -51 43433039;-8918991\
    879879 -50 43433037;-7343208209853 -50 43433034;-7923550645767 -51 43433032;1378170047005\
    7 -50 43433031;-10050530650533 -50 43433029;20464167219099 -51 43433027;-2727278424549 -5\
    1 43433026;2515967942221 -50 43433007;5558508820745 -51 43433005;13916923242035 -51 434330\
    02;14800062768841 -50 43432999;-2722192692579 -50 43432997;-11072479715103 -51 43432994;-1\
    2586148134817 -51 43432993;-7759945718637 -51 43432975;-2896726886641 -48 43432973;8323666\
    69227 -47 43432970;7579358840567 -51 43432967;9018021303371 -51 43432965;-405620053505 -4\
    6 43432962;553103715813 -50 43432961;347554871437 -50 43432960;43190711883 -46 43253167;-5\
    194126520661 -50 43253165;-8383274380305 -50 43253069;-2706275795437 -50 43253066;-9247777\
    516327 -51 43252943;-5934145904475 -51 43252941;7471638830897 -49 43252938;8074790086265 -\
    51 43252935;3155221869873 -51 43252934;-21573006631567 -51 43252909;-11208338701439 -51 43\
    252906;-20556345523781 -51 43252902;-4092582217065 -51 43252901;13636479774707 -51 4325284\
    7;-391325125231 -48 43252845;28059740190913 -51 43252842;24617078844147 -51 43252839;26749\
    357964615 -51 43252838;-1173447018003 -50 43252837;14097581889589 -51 43252836;-7788074119\
    893 -51 43252835;5423195022289 -49 43252783;-17594235876831 -51 43252781;1296661964307 -5\
    1 43252778;-1486788654623 -49 43252775;3495655354899 -49 43252774;-5243075689983 -50 43252\
    773;-10406614107487 -51 43252772;-671146711925 -46 43252771;-13969954209053 -51 43252770;3\
    94029821313 -51 43252769;-8030843966167 -51 43252749;-244162227113 -45 43252746;1850063335\
    3739 -51 43252742;-4383810219789 -50 43252741;2701042795261 -48 43252739;-9379393606649 -5\
    1 43252737;5906609785787 -51 43252736;-13749195617159 -51 43249071;-21682852669611 -51 432\
    49069;1713739196083 -50 43248975;4150688868329 -51 43248973;8584704170445 -51 43248970;-43\
    26870889179 -49 43248879;27647420662169 -51 43248877;-2464970492865 -51 43248874;894111628\
    4389 -51 43248871;5072410296743 -50 43248847;-10579453273807 -50 43248845;-9257438235297 -\
    50 43248842;29714179758395 -51 43248839;6963697553711 -51 43248838;-7474496130787 -50 4324\
    8815;-4999617200501 -50 43248813;-2784946638509 -50 43248810;971290529389 -48 43248807;-96\
    23406658909 -50 43248806;-7464348580059 -51 43248805;-2066188099169 -51 43248783;-97104313\
    5495 -48 43248781;27761869742531 -51 43248778;14145624070973 -51 43248775;-41045728307963 \
    -51 43248774;18516304493965 -51 43248773;-28621903553 -46 43248772;1702391850553 -50 43248\
    751;6471369112553 -50 43248749;-11861572238883 -51 43248746;-490175542009 -50 43248743;-62\
    7023025551 -48 43248742;16960656615447 -51 43248741;-22609226763447 -51 43248740;556174765\
    141 -48 43248739;6905547714649 -51 43248687;8514054496439 -51 43248685;10053223223563 -51 \
    43248682;4818488862309 -51 43248679;11704648972027 -51 43248678;-2912195455499 -49 4324867\
    7;-3088557057817 -49 43248676;-11989257743599 -51 43248675;1879988174713 -51 43248673;-461\
    4184007119 -50 43248655;2548557507367 -48 43248653;-21677355657275 -51 43248650;2428242064\
    247 -50 43248647;10443066308855 -51 43248646;8103452568183 -51 43248645;-3459214871999 -5\
    0 43248644;-10766124886801 -51 43248643;8475115176675 -51 43248641;-9404270914459 -50 4324\
    8640;-8316992684477 -50 43236783;-398145011993 -50 43236687;-586751976907 -48 43236685;-47\
    72624270955 -50 43236682;7046032541507 -51 43236589;-14381375396723 -51 43236586;-29491678\
    52793 -51 43236559;-23154018550191 -51 43236557;-467906344619 -48 43236554;833625954425 -4\
    8 43236551;3256206900027 -50 43236550;-7818958628915 -51 43236527;-5262752615789 -50 43236\
    525;-158334631589 -49 43236522;-3587023262011 -51 43236519;3034286916067 -50 43236518;-735\
    7653659703 -51 43236517;-17558074531553 -51 43236463;-2553304344787 -49 43236461;899901453\
    3979 -50 43236458;-2071327900421 -49 43236455;-8175584821853 -51 43236454;6628481078769 -5\
    0 43236453;6393537320301 -50 43236451;2152554871557 -50 43236429;-1805205965707 -50 432364\
    26;307547461173 -49 43236422;3309511645193 -49 43236421;-2140581596111 -50 43236419;-66450\
    34340387 -51 43236399;3841325441427 -51 43236397;6286620624097 -50 43236394;1055990172044\
    9 -50 43236391;2657287610135 -51 43236390;-2084994677101 -50 43236389;5505557388697 -51 43\
    236387;-24771150266237 -51 43236386;666323876123 -49 43236385;296783387511 -49 43236367;43\
    60703654529 -50 43236365;8720783240023 -51 43236362;173676576027 -51 43236359;57280321459\
    1 -47 43236358;500745407171 -47 43236357;-1968486006343 -50 43236355;-1614363546245 -50 43\
    236354;1532289397 -46 43236353;1709133148115 -49 43236352;-10390541849985 -51 43234735;221\
    90331672793 -51 43234639;1842416007589 -50 43234637;10698625503359 -49 43234634;-563483403\
    3281 -48 43234543;3566813668007 -49 43234541;-25149732290263 -51 43234538;170528591513 -4\
    8 43234535;-4685038116475 -51 43234511;-11121597455929 -50 43234509;8878439080477 -50 4323\
    4506;-10243353633271 -51 43234503;-11572375956099 -51 43234502;10875764702913 -51 43234479\
    \x3b20429723074951 -51 43234477;9886045855715 -51 43234474;-8826494681195 -51 43234471;105\
    77523768887 -51 43234470;9032651425579 -50 43234469;-4078230360157 -51 43234413;-562611390\
    5049 -49 43234410;-15225459639229 -51 43234407;9115194909799 -51 43234406;25813506491511 -\
    51 43234405;2370439145485 -51 43234383;-37013292127 -46 43234381;19821143541209 -50 432343\
    78;-26768765259531 -50 43234375;-968818349139 -48 43234374;-313731461955 -51 43234373;-151\
    7858910297 -51 43234371;1992359799665 -51 43234370;-6594237266899 -51 43234319;-1617526111\
    405 -51 43234317;-19717004759503 -50 43234314;3915988446463 -50 43234311;5905664127165 -5\
    0 43234310;235658174571 -47 43234309;2875325078029 -49 43234307;10779071979593 -50 4323430\
    6;849186147077 -51 43234304;3459361107539 -49 43232687;1013797485757 -50 43232431;53339737\
    47517 -51 43232429;8001738417263 -50 43232426;402976302319 -47 43232421;14986347456277 -5\
    0 43232367;12471992093021 -50 43232365;11387719966181 -50 43232362;20283867604395 -51 4323\
    2359;-20320813408339 -51 43232357;9718455912369 -51 43232355;6545749233205 -50 43232303;-2\
    9115946003031 -51 43232301;1848850181771 -48 43232298;-19363436240227 -51 43232295;-505992\
    9139797 -50 43232294;5193766223529 -48 43232293;-1726126152953 -50 43232291;-100978821767\
    9 -51 43232289;-1834418838999 -51 43232271;4750289598673 -51 43232269;100359519279 -48 432\
    32261;10760587202209 -49 43232259;1166059702295 -49 43232257;-2979991160087 -51 43232256;2\
    5551078315699 -51 43121999;6947222031583 -51 43121997;2493802353245 -51 43121994"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 4443).take 470) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice008.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice009.rows).drop
        347).take 470 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.more (PrefixCheck326337.two 347 470 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice008.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice009.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 4887).take 399) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice009.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice010.rows).drop
        279).take 399 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.two 279 399 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice009.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice010.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice011.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 869
    (certificateNumeral% "103870074092600224571866474753516871448283912665889779345859775437678\
    9381552446202445651860931631150184398850542906041092152238795897566392425965764559470358\
    0282732972251746144766445256923885414213871473526536508282251081956820940385895813436148\
    56896422830276041130855893629729999980641386496")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 4443).take 470)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 4887).take 399)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-788227778875 -48 43121871;1684440815\
    0629 -50 43121866;7962463505577 -51 43121862;13427720282207 -50 43121807;-2778045045051 -4\
    9 43121805;-1229429563783 -48 43121802;-14331757767343 -51 43121798;-10529000166335 -51 43\
    121797;6271570067251 -50 43121796;-7197726484393 -51 43121743;20671450055817 -50 43121738;\
    15780692523109 -51 43121734;6465821960403 -50 43121732;-11365305557481 -51 43121731;-27793\
    03909721 -50 43121730;731228312471 -51 43121679;-2395160309079 -50 43121677;4209252290713 \
    -48 43121674;12467526105701 -51 43121670;3341233568879 -49 43121669;9739615128171 -49 4312\
    1668;-745267791 -43 43121666;-5970561978045 -50 43121665;16637910519 -44 43121664;11259035\
    613179 -51 43113807;45112393423 -49 43113805;-353436179697 -51 43113802;459281428599 -51 4\
    3113679;9067456810133 -51 43113674;9890668276043 -51 43113670;-2790628097373 -50 43113615;\
    -631722439325 -47 43113613;8910354716683 -50 43113610;35457853 -51 43113606;-305031717731\
    5 -49 43113605;4917205506055 -51 43113604;2364119913365 -49 43113551;4741767541343 -51 431\
    13546;1478651473101 -48 43113542;18246663824935 -51 43113540;218684987355 -46 43113538;-12\
    5893900217 -46 43113487;-2031742863389 -50 43113485;614413354127 -51 43113482;-64277641920\
    11 -50 43113478;3089369844945 -48 43113477;2561254462475 -50 43113476;17858425523639 -50 4\
    3113474;-3325302344019 -48 43113473;18602226014871 -51 43113472;-1368921192857 -51 4299102\
    3;-791030382671 -51 42990799;5525804812255 -50 42990797;-2958748149841 -51 42990793;-14595\
    01890919 -49 42990791;17754028287835 -51 42990790;-774683442767 -48 42990765;177641630373\
    3 -50 42990758;-29602482719 -50 42990757;-2857427823225 -51 42990639;1941634758751 -49 429\
    90637;-11307574448905 -51 42990633;4375877018261 -48 42990631;1017296149865 -49 42990630;-\
    2542691907255 -50 42990629;-1309620613853 -48 42990628;15307025010299 -51 42990626;-705857\
    3522679 -51 42990625;464369439749 -49 42990605;-7564254491403 -51 42990598;-1092224565247\
    5 -51 42990597;-2232854247165 -48 42990593;1875192630421 -50 42990592;14017785219007 -51 4\
    2974639;2624062033853 -50 42974511;-2483595712667 -50 42974447;-2958867772203 -49 42974445\
    \x3b2476995065507 -50 42974441;-1450531763359 -50 42974440;11235971268095 -51 42974439;924\
    1810963569 -51 42974415;1890865775459 -51 42974413;6147086236693 -50 42974409;-24468542600\
    1 -51 42974407;395626845969 -48 42974406;-16993708764437 -51 42974383;668103865387 -50 429\
    74381;2441072992013 -50 42974377;-3372301358027 -49 42974375;5330261776277 -49 42974374;52\
    81529790361 -51 42974373;4219342878289 -51 42974287;217715321933 -46 42974285;-18482129110\
    767 -51 42974281;2728638961925 -50 42974280;-5036834901885 -51 42974279;-9263989705267 -5\
    1 42974278;-1910338912613 -50 42974277;-2042262588225 -50 42974275;367727888221 -51 429742\
    74;914714115861 -49 42974255;-9319640810841 -50 42974253;5799809039841 -49 42974249;204132\
    54916997 -51 42974247;-4598060494989 -51 42974246;1473260908501 -51 42974245;820563647028\
    5 -51 42974242;-12038452573623 -51 42974241;8709169695819 -51 42974223;7590274019999 -51 4\
    2974221;4489765762555 -50 42974217;-4429204102633 -51 42974215;-28196298985 -44 42974214;1\
    304876347751 -49 42974213;-20371844836525 -51 42974210;-10752988110953 -51 42974209;463388\
    814625 -51 42974208;10258568496081 -51 42966447;-1473285149543 -49 42966445;2937802138814\
    9 -51 42966287;-1185684006769 -49 42966285;-10431485033323 -51 42966281;23628411209151 -5\
    1 42966280;-2023505228905 -50 42966223;-10929945185279 -51 42966221;-5541758851587 -51 429\
    66217;6794935106167 -51 42966216;-13556128800449 -50 42966215;7994934282189 -50 42966214;-\
    17875958101503 -50 42966189;-16483532002571 -51 42966184;-3872830050137 -50 42966182;60478\
    5494471 -47 42966181;347741569467 -50 42966063;-1479471530701 -48 42966061;-1258147484015\
    3 -50 42966057;19179962696427 -51 42966056;1545129907239 -50 42966055;-487843272187 -48 42\
    966054;-1180180305445 -50 42966053;7928990867611 -51 42966050;1788184414365 -48 42966049;2\
    625490722123 -50 42966029;6163122608967 -50 42966024;17430319970485 -51 42966022;794332968\
    3467 -51 42966021;2054835249499 -49 42966017;-1405624329023 -51 42966016;-3651881549021 -5\
    0 42962351;641250726413 -49 42962349;13604739959039 -51 42962223;-915794331905 -48 4296222\
    1;-20422525977019 -51 42962217;1593490633917 -47 42962159;-160582795283 -50 42962157;37175\
    73139277 -50 42962153;41497355873271 -51 42962152;-6374177340697 -50 42962151;-32408239888\
    95 -51 42962127;859052059209 -49 42962125;11324847488353 -51 42962121;-1752316393355 -47 4\
    2962119;242782790929 -46 42962118;-1689635610183 -51 42962095;-11273581352855 -51 42962093\
    \x3b-1123424847115 -49 42962089;9919096155837 -50 42962087;-6816746027459 -50 42962086;-24\
    0980694229 -48 42961967;3891151881345 -51 42961965;8959449968307 -51 42961961;883701177300\
    9 -50 42961959;-3860538907555 -51 42961958;-25669212985291 -51 42961957;7713350457157 -51 \
    42961953;879324638081 -48 42961935;-7782330485361 -50 42961933;16412374699801 -51 42961929\
    \x3b13345201679491 -50 42961927;-6963076934389 -49 42961926;12300878820339 -50 42961925;-1\
    3631191673141 -51 42961921;3170539894127 -49 42961920;64534507974203 -52 40893804;-7097271\
    641569 -51 40893739;4687353231337 -49 40893737;4399225668255 -50 40893647;1620792159583 -5\
    1 40893643;4788284375421 -51 40893641;9920885117433 -50 40893639;73908349515641 -52 408936\
    38;-563983573763 -51 40893611;6291097694053 -51 40893609;-5405272336795 -51 40893606;76051\
    026374709 -52 40893605;-1113433313885 -49 40893579;-1825712837055 -51 40893577;24055098010\
    59 -49 40893574;-1281102024133 -49 40893573;9502408200441 -49 40893572;-11918720796193 -5\
    1 40893487;-4011754674473 -49 40893483;-2892964456059 -51 40893481;-11258304568477 -51 408\
    93479;5080700574107 -51 40893478;2884031580315 -50 40893477;-16937651527609 -51 40893476;1\
    2508872303841 -52 40893474;58117604877873 -52 40893473;-4346593960447 -49 40893451;1340767\
    034011 -51 40893449;-8182726126297 -50 40893446;-20668420625 -42 40893445;-5094167882639 -\
    51 40893444;3140126680173 -50 40893441;38421352186505 -51 40893440;10791201038953 -51 4088\
    5612;45329622985 -49 40885548;-1076279888973 -51 40885547;-252589474503 -51 40885545;-4824\
    102209657 -50 40885515;11603162528187 -50 40885513;3464048290493 -49 40885455;-99921599961\
    3 -49 40885452;-6778191180593 -51 40885451;729388146649 -47 40885449;1600933993463 -51 408\
    85448;3847551883491 -49 40885447;6686515003753 -51 40885446;-2347888031701 -50 40885420;-1\
    568520492305 -50 40885419;5442543409621 -51 40885417;-17265020414775 -51 40885416;-1595271\
    4449301 -51 40885414;7957739199751 -51 40885413;-17330975397823 -51 40885388;-624051612490\
    1 -51 40885387;-1682736572269 -51 40885385;12256633931109 -51 40885384;-2408922297757 -48 \
    40885382;1697854206229 -48 40885381;1536612155193 -51 40885380;-2502167869355 -50 40885295\
    \x3b-13158802094001 -51 40885292;19831600155 -46 40885291;-9182611167767 -51 40885289;-150\
    81786161189 -51 40885288;-1219835511947 -48 40885287;8236181210781 -51 40885286;-104203035\
    75869 -51 40885285;-3616758845727 -51 40885284;5705774598049 -51 40885282;1292458239693 -4\
    9 40885281;10580064975097 -51 40885260;-7104439739041 -50 40885259;39427435719 -46 4088525\
    7;22980209637945 -51 40885256;3130904168355 -51 40885254;14182362769041 -51 40885253;18262\
    25152937 -50 40885252;2259753323143 -50 40885249;13243358258623 -51 40885248;8707866037634\
    5 -52 40881516;3342961309759 -50 40881451;44388555233639 -52 40881449;16944941672575 -51 4\
    0881388;2664829556163 -50 40881385;95750938831331 -52 40881384;10326795527015 -51 40881355\
    \x3b6182704089677 -50 40881353;9783690816025 -51 40881351;50816317887093 -51 40881350;1456\
    955732257 -48 40881323;3804522311839 -51 40881321;16553935611957 -51 40881319;-55049440976\
    63 -51 40881318;86110767876115 -52 40881317;10987039277847 -51 40881291;666712462451 -48 4\
    0881289;-11095646677585 -51 40881287;3085285888365 -51 40881286;14448307810621 -51 4088128\
    5;17407606146851 -50 40881284;-9245228519779 -51 40881195;54176695813 -44 40881193;-920718\
    4506049 -51 40881191;4244160858765 -50 40881190;-9250552085749 -50 40881189;-773661602748\
    1 -50 40881188;31859230134875 -52 40881185;1572142519849 -49 40881163;5286273477715 -51 40\
    881161;5889532716711 -51 40881159;1950781607713 -51 40881158;-18052541498569 -51 40881157;\
    -3042060719155 -51 40881156;6616054705447 -51 40881153;3631253086585 -49 40881152;-1433243\
    3931161 -51 40631695;-4641656265367 -50 40631692;1393383740637 -50 40631660;-166135699052\
    5 -48 40631596;214037772863 -49 40631595;5218873034691 -51 40631593;3327271057827 -51 4063\
    1503;-2227157425181 -48 40631500;6244705972041 -50 40631499;50441487459059 -51 40631497;-1\
    6340116645601 -51 40631495;7646159907107 -51 40631494;150496299117 -46 40631468;-298795965\
    2593 -51 40631467;3205796146301 -51 40631465;125276590401 -44 40631462;3991212190081 -51 4\
    0631461;360069873525 -46 40631436;-2444886934195 -50 40631435;9408540951177 -50 40631433;3\
    1587497642807 -51 40631430;-5644207448701 -49 40631429;-1886856883435 -50 40631428;-673907\
    7010923 -51 40631404;11465770119755 -50 40631403;-275271000509 -49 40631401;1005564380263 \
    -51 40631398;-3527059711159 -49 40631397;2259202531379 -50 40631396;-2783394331707 -51 406\
    31395;-2531427745975 -50 40631343;7987374451855 -51 40631340;11249377454331 -51 40631339;-\
    15924524143927 -51 40631337;-17835870663 -50 40631335;-802406782285 -49 40631334;-14958742\
    150927 -51 40631333;13042764677885 -51 40631332;1818722463425 -49 40631331;-306549923189 -\
    46 40631330;-5486442190153 -51 40631329;2397673031177 -50 40631308;-2122624382831 -50 4063\
    1307;-471269664019 -46 40631305;-3734290633347 -49 40631302;8592640716291 -50 40631301;-65\
    2087752991 -47 40631300;2128165263215 -49 40631299;-5276812698565 -50 40631297;47151065316\
    81 -51 40631296;-2293819008707 -51 40627599;-14079282045861 -51 40627596;1373085547479 -4\
    9 40627564;-6789483269005 -51 40627503;1850761519603 -49 40627500;15263588420361 -51 40627\
    499;5824771673621 -50 40627497;-8526885136419 -50 40627436;-7593420699733 -51 40627433;-19\
    90070354879 -51 40627407;11042359250829 -50 40627404;2023840502919 -49 40627403;2119140966\
    2657 -51 40627401;1392804132645 -51 40627399;-658267349483 -49 40627398;-9204234785435 -5\
    1 40627375;5853218169467 -51 40627372;-7520928939467 -51 40627371;14317127985643 -51 40627\
    369;-8407336509983 -51 40627367;42537319102273 -51 40627366;-26859379479955 -51 40627365;4\
    785246903519 -51 40627343;-3931087672197 -49 40627340;8405369867691 -51 40627339;-11142700\
    24489 -48 40627337;1307417278879 -51 40627335;6302871985615 -51 40627334;1541547749245 -4\
    9 40627333;-736243157133 -48 40627332;-592174627179 -50 40627311;1277919072117 -51 4062730\
    8;441326324515 -49 40627307;-8705150728181 -51 40627305;20123674571271 -51 40627303;552888\
    9013837 -51 40627302;27402427534527 -51 40627301;-20600063286969 -50 40627300;-13769592209\
    307 -51 40627299;145993391377 -49 40627247;-3297812461175 -48 40627244;-484215119433 -51 4\
    0627243;-614271516633 -51 40627241;14438906024535 -51 40627239;-12716420179525 -49 4062723\
    8;3859959302919 -49 40627237;-576172553341 -50 40627236;-3018136956235 -51 40627235;-96397\
    6237777 -49 40627233;997252389393 -50 40627215;35937203796611 -51 40627212;-1009158048805 \
    -51 40627211;3110604729235 -51 40627209;11974920199 -49 40627207;5437714294905 -49 4062720\
    6;730527308681 -50 40627205;6238700725035 -51 40627204;-8625861253835 -51 40627203;-481421\
    43429 -47 40627201;-5071155133593 -51 40627200;19975214257 -42 40623468;-1660495217487 -4\
    9 40623404;1909033451613 -51 40623403;-4867082648999 -51 40623401;-4277839612037 -51 40623\
    311;-3564289627159 -51 40623308;1124178086527 -51 40623307;2291039254881 -50 40623305;-201\
    7607495243 -50 40623303;6231381004573 -51 40623302;-1227995438325 -48 40623276;27957173507\
    569 -51 40623275;72826301325 -44 40623273;13507747267131 -51 40623270;-2035055450733 -51 4\
    0623269;3654325802267 -51 40623244;846467270555 -49 40623243;2022453328045 -49 40623241;20\
    542407854893 -51 40623238;-7473222048915 -49 40623237;-1398045485367 -48 40623236;-8549330\
    078507 -51 40623151;-1500437051705 -48 40623148;7062149039845 -51 40623147;5260200730719 -\
    49 40623145;10000404465251 -50 40623143;5749828785727 -50 40623142;-3189620341875 -48 4062\
    3141;-3274240473893 -48 40623140;18906595688265 -51 40623138;-7050276858277 -51 40623137;2\
    820521442131 -51 40623116;-2693293149067 -49 40623115;-200052423791 -49 40623113;-27127056\
    159837 -51 40623110;1336947753299 -51 40623109;1278523986183 -51 40623108;4730012046901 -5\
    0 40623105;1908058280389 -49 40623104;16904694072489 -51 40619372;446466892155 -49 4061930\
    8;-987027399235 -49 40619307;-4099269011131 -50 40619305;4582183211331 -51 40619244;-39511\
    67857543 -50 40619241;37055230677 -48 40619212;500500379163 -51 40619211;-10610248175519 -\
    50 40619209;-5648822201629 -50 40619207;-2987035149727 -48 40619206;34993141134427 -51 406\
    19180;8063053565869 -49 40619179;-1122717886073 -51 40619177;266965148767 -51 40619175;-13\
    883307604749 -50 40619174;18070610569545 -51 40619173;17299918571763 -50 40619148;97402048\
    03241 -51 40619147;134431645531 -50 40619145;6687407396311 -51 40619143;10209019464729 -5\
    1 40619142;3690639920995 -50 40619141;-21957127795669 -51 40619140;-7599473541873 -50 4061\
    9052;1341820122841 -49 40619051;229628434267 -50 40619049;2587465350063 -49 40619047;17017\
    564358539 -51 40619046;-12902783850479 -51 40619045;4147790099415 -50 40619044;24410214675\
    21 -49 40619041;-9922616338529 -51 40619020;2455746472265 -51 40619019;-3565230780459 -50 \
    40619017;2707527341897 -51 40619015;-12767739441919 -50 40619014;-11812514767299 -50 40619\
    013;-1476368862981 -51 40619012;1588338637569 -50 40619009;6789034316787 -50 40619008;-818\
    0624049291 -51 40615311;-619435062879 -47 40615308;-233479431449 -49 40615276;165434841205\
    5 -51 40615212;-1616883011497 -50 40615211;-1186520229639 -50 40615119;-312737382797 -50 4\
    0615116;2460173146599 -50 40615115;16797163827495 -51 40615113;-863646014771 -47 40615111;\
    -9996983581921 -51 40615110;-641205037483 -50 40615084;4791216076777 -50 40615083;32051673\
    38011 -50 40615081;1476687401053 -50 40615078;-75411867579 -44 40615077;-8161314701089 -5\
    0 40615020;-4885201944813 -51 40615019;-3456036931473 -51 40615017;-1308502557073 -48 4061\
    5014;8404520476641 -51 40615013;9778382412479 -51 40615011;-6534026532447 -51 40614959;-20\
    78026141315 -49 40614956"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 4913).take 445) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice009.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice010.rows).drop
        305).take 445 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.more
    (PrefixCheck326337.two 305 445 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice009.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice010.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 5286).take 199) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice010.rows.drop
        166).take 199 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.one 166 199 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice010.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice011.rows
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 644
    (certificateNumeral% "227546209527621716657411914620826156682739709417088755096601167018071\
    9671612412967258430474184476461550636958373881208346943194728359620784063129978858302250\
    34479779088069669930970214310287785689678348193123299284533222525553547375019923876373")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 4913).take 445)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 5286).take 199)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice014



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "8700225198741 -51 40614955;3951244234\
    049 -51 40614953;-3407909973323 -48 40614951;-24316568572143 -51 40614950;16607358962579 -\
    50 40614949;13426169911355 -50 40614947;1608802929859 -50 40614946;-264876622245 -49 40614\
    945;8887357279 -51 40614924;685380696307 -51 40614923;-6397017468891 -51 40614921;32828250\
    35781 -50 40614918;-764497703795 -47 40614917;-6338492365269 -50 40614915;14331258475791 -\
    51 40614913;273139543093 -48 40614912;-162110154365 -49 40611183;-2260466813303 -50 406111\
    80;-7967260454961 -50 40611179;2920285829923 -48 40610991;-1369849784187 -50 40610988;6555\
    22909259 -47 40610987;5515471119427 -49 40610985;11292257783737 -50 40610981;-616123552556\
    3 -50 40610927;-27103301256231 -51 40610924;-5395785554477 -51 40610923;-1300370383 -51 40\
    610921;-398558426475 -49 40610919;-8260658638799 -51 40610917;-15574232657013 -51 40610915\
    \x3b545200665645 -49 40610863;-21712052204337 -51 40610860;7126599506673 -51 40610859;3010\
    849237341 -48 40610857;5328705692161 -49 40610855;-1307741903609 -50 40610854;-18627313817\
    57 -49 40610853;-5832600806727 -51 40610851;1328382931011 -48 40610849;-2190219332421 -51 \
    40610831;13250087576355 -50 40610827;-7506385747459 -50 40610821;-35009312102891 -51 40610\
    819;-2001731048065 -51 40610817;950849631257 -49 40610816;3699267680601 -49 40500591;61930\
    039000093 -52 40500588;-10226174402113 -51 40500587;-8109578831609 -51 40500527;-720310558\
    6731 -51 40500523;55269887381689 -52 40500521;-261730575067 -48 40500431;15868409570567 -5\
    1 40500427;30882634344865 -51 40500425;26193220273253 -51 40500422;2594473833621 -51 40500\
    399;11256398881563 -51 40500395;-20213129675013 -51 40500393;-36426022532477 -51 40500390;\
    38539728003597 -52 40500389;-2168666964713 -49 40500367;-2596846608483 -48 40500363;202843\
    9723335 -51 40500361;23609334752099 -51 40500358;-2391515488579 -50 40500357;1969982360790\
    5 -51 40500356;2344825359365 -49 40500303;5026507359865 -51 40500300;-4491592306307 -50 40\
    500299;20022843576649 -51 40500297;4386589131951 -51 40500294;-22081647824473 -51 40500293\
    \x3b133650979133 -46 40500292;9559117921893 -50 40500291;290420697665 -48 40500290;-325961\
    1560921 -51 40500271;393159538133 -46 40500267;-2302045329477 -49 40500265;-4162630664931 \
    -51 40500262;-1108927505657 -49 40500261;17325778936907 -51 40500260;3245072434215 -49 405\
    00258;8439041912549 -50 40500257;-14764516646645 -51 40500239;-6946204804667 -51 40500235;\
    5976557613567 -51 40500233;43159888164469 -51 40500230;-1402309447731 -51 40500229;-134259\
    83691785 -51 40500228;-1650909396627 -51 40500226;-3846211437491 -50 40500225;161456539818\
    31 -51 40500224;12412429083659 -51 40492399;18166109718855 -50 40492396;4292467127499 -51 \
    40492395;3931365048043 -51 40492335;3263951928105 -49 40492332;-10135225499427 -50 4049233\
    1;18105319541111 -51 40492329;334306630243 -49 40492239;32669449043575 -51 40492236;151470\
    95870841 -51 40492235;935348875765 -50 40492233;6213710109257 -51 40492230;-811153267329 -\
    51 40492207;-33645762051269 -51 40492204;10000071839661 -50 40492203;-17992299673933 -51 4\
    0492201;1260522576297 -48 40492198;-386904834631 -46 40492197;1708076397375 -48 40492175;1\
    7747542949385 -50 40492172;6171013381269 -50 40492171;-5475859987443 -51 40492169;47625032\
    60467 -51 40492166;4967144259155 -48 40492165;1728638394155 -49 40492164;-3110119758935 -5\
    0 40492111;8750114040583 -51 40492108;-426400966149 -49 40492107;-489637047131 -50 4049210\
    5;-506982055801 -48 40492102;16900744396159 -51 40492101;34204328304141 -51 40492100;-1650\
    4255930509 -51 40492079;-3588608165919 -50 40492076;-1583541027385 -47 40492075;-678812628\
    899 -47 40492073;4714880793677 -51 40492070;43686102913941 -51 40492069;5614929542323 -51 \
    40492068;-204324365819 -48 40492066;-24323296439 -51 40492065;-4130878433947 -51 40492047;\
    1681526029547 -50 40492044;-13137134626151 -50 40492043;-5974678202583 -50 40492041;-75132\
    50900341 -50 40492038;-4485107195755 -49 40492037;-12769602341 -46 40492036;-405521533684\
    1 -51 40492034;-12499946315703 -51 40492033;577240051491 -51 40492032;-8392068757321 -51 4\
    0491503;17959494389 -50 40491407;3966527536027 -50 40491404;3985802569393 -49 40491375;-61\
    60691534513 -50 40491372;-1427711966961 -49 40491371;1178469026665 -49 40491311;4925450463\
    703 -51 40491308;-2458823237975 -51 40491307;10167003022203 -51 40491215;2751012266765 -5\
    1 40491212;-2161224397175 -50 40491211;2989237937253 -51 40491209;5599156943303 -50 404912\
    06;-7744148713217 -51 40491183;22468564072093 -51 40491180;-3853799094117 -51 40491179;157\
    49824480787 -50 40491177;-3167124072329 -51 40491174;7525485803885 -51 40491151;-294207763\
    5787 -48 40491148;-4146724768847 -49 40491147;-21327883449813 -51 40491142;25556401425019 \
    -51 40491141;-5508955608137 -51 40491087;-13857999394691 -50 40491084;-11360747081133 -50 \
    40491083;-4765599608465 -51 40491081;11887182820605 -51 40491078;6074701245165 -51 4049107\
    7;382501870057 -51 40491076;9907730977501 -51 40491074;-1512252242423 -51 40491055;-221486\
    11349915 -51 40491052;-489787410565 -49 40491051;-3706824801559 -48 40491049;-858971276601\
    3 -51 40491046;987116148525 -48 40491045;-23909266713507 -51 40491044;5418970152465 -51 40\
    491042;991356287621 -49 40491041;18968063687135 -50 40488300;5740079712425 -51 40488235;47\
    523764190887 -52 40488233;10755251064605 -51 40488139;7839846043 -50 40488137;476070714857\
    95 -52 40488134;3327212777317 -48 40488107;-25254559574143 -51 40488105;19317682734271 -5\
    1 40488102;140800830670703 -52 40488101;-231685623279 -46 40488075;63890353589 -51 4048807\
    3;-828596784527 -47 40488070;788696679995 -47 40488069;14173498008665 -50 40488068;1605349\
    35567 -50 40487979;-6560137225555 -50 40487977;-10089893434957 -51 40487974;1419992252171\
    7 -50 40487973;-4882322293625 -51 40487972;61022505726097 -52 40487969;-1754181531331 -48 \
    40487947;4163791583089 -51 40487945;9230327414595 -51 40487942;5783583260211 -51 40487941;\
    50568117449 -46 40487940;-422825647395 -48 40487937;43585432808789 -52 40487936;5735493056\
    375 -50 40484207;-6327551588195 -51 40484204;-2697055880759 -51 40484203;3621900451555 -5\
    1 40484143;-22691692238099 -51 40484139;-15812461511019 -51 40484047;-3404187441741 -51 40\
    484043;-109786380673 -51 40484041;8785325617169 -50 40484038;-8418552371997 -51 40484015;-\
    16447705923319 -51 40484011;1814690304551 -51 40484009;13951215368453 -50 40484006;-518840\
    7998495 -49 40484005;22822869765 -48 40483919;-374383936519 -48 40483916;-16741698654037 -\
    51 40483915;-1248205944615 -51 40483913;3201007782249 -51 40483910;-6108540499621 -49 4048\
    3909;-820772349053 -51 40483907;-411478063773 -48 40483906;-3888488645315 -51 40483887;-10\
    020552648381 -51 40483883;-698873184715 -49 40483881;-7487066771743 -50 40483878;-17178191\
    940003 -51 40483877;1171712503591 -48 40483874;-3261830568535 -50 40483873;12246918797529 \
    -51 40483855;2994104856711 -49 40483851;15612774674239 -51 40483849;1803350695477 -51 4048\
    3846;-2869769951353 -50 40483845;-9842400047315 -50 40483842;-3816898994905 -49 40483841;-\
    518995585425 -48 40483840;9946282282261 -51 40476015;-13293626729209 -51 40476012;94627644\
    85675 -51 40476011;-17043203973035 -50 40475951;-8222052392419 -51 40475948;-2353510373272\
    5 -51 40475947;-4260313001649 -50 40475855;2984973737965 -49 40475852;3711483219423 -50 40\
    475851;-329459476627 -48 40475849;1701051945615 -51 40475846;-961296660597 -51 40475823;60\
    18681916803 -50 40475820;14282423251347 -51 40475819;3129225031503 -50 40475817;-133465317\
    0143 -48 40475814;-35502569716525 -51 40475813;4734833364939 -49 40475727;1731454423657 -4\
    8 40475724;2449559405093 -50 40475723;2055708684135 -51 40475718;-5968177250335 -51 404757\
    17;4886102467969 -49 40475695;-3739849764337 -50 40475692;9348506886877 -50 40475691;88205\
    2891659 -50 40475686;-488519281863 -49 40475685;-802473502051 -49 40475663;-62983698695 -4\
    9 40475660;8475490203117 -51 40475659;-2783076550507 -51 40475654;-6276370893415 -51 40475\
    653;3957616639677 -51 40475119;-3376735562189 -51 40475023;-7418791475641 -51 40475020;-39\
    25373964589 -50 40474991;-12863450745421 -50 40474988;2296941521339 -51 40474987;118870155\
    3291 -50 40474927;-19835329893 -49 40474924;-12862285714659 -51 40474923;-1077076377891 -4\
    8 40474831;343774961195 -50 40474828;-30433529827179 -51 40474827;640276644039 -50 4047482\
    5;4631074747221 -48 40474822;-1372874272825 -50 40474799;22106875420109 -50 40474796;-1394\
    4868196889 -51 40474795;13729376837093 -51 40474793;279571312285 -50 40474790;-15899048039\
    19 -48 40474703;-198487344443 -51 40474700;344529843193 -51 40474699;9412694380327 -51 404\
    74697;-1999768595369 -50 40474694;-5917110402323 -50 40474693;-3028002576695 -51 40474690;\
    19680218209527 -51 40474671;-4904538220219 -50 40474668;18455852795999 -51 40474667;-21630\
    64758171 -51 40474665;13067094234301 -50 40474662;-4066320345477 -49 40474661;-21797175576\
    53 -51 40474658;26607841318571 -51 40474657;2628948144585 -49 15662247;1510291284343 -47 1\
    5662245;-3259755737181 -49 15662152;-329912164531 -49 15662151;-15936202033713 -51 1566214\
    9;2885722790879 -51 15662147;34734657409119 -52 15662146;20908713200347 -51 15662091;-6008\
    771618549 -50 15662087;-1880682461171 -47 15662085;21942764308287 -51 15662082;18086773560\
    53 -51 15662081;80285107950259 -52 15662080;7477265288345 -51 15645933;-11443139640237 -5\
    0 15645932;5378832866335 -51 15645931;-1737514219471 -47 15645929;-15614034641875 -51 1564\
    5928;8524163700367 -50 15645927;-3516638764169 -49 15645865;14204256800175 -50 15645863;-1\
    7001168207989 -51 15645861;458806246067 -48 15645769;-8200685178465 -50 15645768;110387747\
    5381 -48 15645767;6682622803485 -49 15645765;2994789310033 -49 15645763;8548628449025 -51 \
    15645762;-832006518859 -47 15645709;22509333735699 -51 15645707;10229551219779 -49 1564570\
    5;5846146823025 -51 15645703;8019865497989 -49 15645701;2608547423065 -51 15645698;-236255\
    35176195 -51 15645697;10840650360413 -51 15645696;91762296800023 -52 8116620;631513459010\
    9 -51 8116588;20666647714997 -51 8116587;3609587336873 -47 8116364;-18472184227629 -51 811\
    6363;-793116978987 -48 8116362;152982899541707 -52 8116357;-48143211637459 -51 8116300;-14\
    99714052543 -50 8116299;420981786255 -48 8116297;11879056704021 -51 8116295;5760930890101 \
    -51 8116292;40954991461463 -51 8116290;39803519581349 -51 8116268;-4911610209643 -51 81162\
    67;-8226788536621 -50 8116265;-22858958130015 -51 8116263;-1746857286017 -50 8116262;53245\
    10488231 -48 8116260;-14221316459715 -51 8116258;55294288112153 -51 8116257;6453450797420\
    3 -52 7339372;-7097271641569 -51 7339307;4687353231337 -49 7339305;4399225668255 -50 73392\
    44;-1370953619805 -51 7339241;11191967972759 -50 7339240;1620792159583 -51 7339211;3079618\
    997613 -50 7339209;-635541427663 -49 7339207;73908349515641 -52 7339206;-563983573763 -51 \
    7339179;6291097694053 -51 7339177;-2687231911015 -51 7339175;-679510106445 -49 7339174;760\
    51026374709 -52 7339173;-1113433313885 -49 7339147;-1825712837055 -51 7339145;-12146429628\
    81 -49 7339143;905038190985 -47 7339142;-1281102024133 -49 7339141;9502408200441 -49 73391\
    40;-11918720796193 -51 7339084;-3080330604373 -50 7339081;-957699859133 -51 7339080;-23519\
    93974849 -50 7339078;8311734435747 -50 7339077;-25465183902635 -51 7339076;55298170206437 \
    -52 7339075;-4011754674473 -49 7339051;3267696752687 -51 7339049;-2798308379823 -50 733904\
    7;5080700574107 -51 7339046;-678462856929 -47 7339045;4263766187513 -50 7339044;-106973244\
    75649 -50 7339042;58117604877873 -52 7339041;-4346593960447 -49 7339019;1340767034011 -51 \
    7339017;-3050638561579 -51 7339015;-13314813691015 -51 7339014;-20668420625 -42 7339013;-5\
    094167882639 -51 7339012;-518790112367 -50 7339010;914729198135 -48 7339009;3842135218650\
    5 -51 7339008;10791201038953 -51 7331180;45329622985 -49 7331116;-1076279888973 -51 733111\
    5;-252589474503 -51 7331113;-4824102209657 -50 7331083;11603162528187 -50 7331081;34640482\
    90493 -49 7331052;5266880935413 -49 7331049;-5380969988143 -51 7331048;-999215999613 -49 7\
    331020;-6778191180593 -51 7331019;-2349328348817 -49 7331017;3490951990803 -50 7331016;384\
    7551883491 -49 7331015;6686515003753 -51 7331014;-2347888031701 -50 7330988;-156852049230\
    5 -50 7330987;5442543409621 -51 7330985;-17265020414775 -51 7330984;-3192675990531 -51 733\
    0983;-6380019229385 -50 7330982;7957739199751 -51 7330981;-17330975397823 -51 7330956;-624\
    0516124901 -51 7330955;-1682736572269 -51 7330953;12256633931109 -51 7330952;-207580689411\
    9 -50 7330951;-7559882296909 -50 7330950;1697854206229 -48 7330949;1536612155193 -51 73309\
    48;-2502167869355 -50 7330892;12186503494801 -51 7330889;-1150154763841 -50 7330888;-14328\
    563014793 -51 7330886;-14698549376507 -51 7330885;-11217210827877 -51 7330884;-13158802094\
    001 -51 7330860;19831600155 -46 7330859;-2671139332821 -48 7330857;-12781476633507 -51 733\
    0856;4569878919217 -51 7330855;8236181210781 -51 7330854;2139122900319 -50 7330853;3800225\
    991075 -50 7330852;5705774598049 -51 7330850;1292458239693 -49 7330849;10580064975097 -51 \
    7330828;-7104439739041 -50 7330827;39427435719 -46 7330825;22980209637945 -51 7330824;1145\
    058774391 -50 7330823;840786619573 -51 7330822;14182362769041 -51 7330821;1826225152937 -5\
    0 7330820;10286134859689 -51 7330818;-5766628213403 -51 7330817;13243358258623 -51 7330816\
    \x3b87078660376345 -52 7327084;3342961309759 -50 7327019;44388555233639 -52 7327017;169449\
    41672575 -51 7326956;2664829556163 -50 7326953;95750938831331 -52 7326952;10326795527015 -\
    51 7326923;6182704089677 -50 7326921;9783690816025 -51 7326919;50816317887093 -51 7326918;\
    1456955732257 -48 7326891;3804522311839 -51 7326889;16553935611957 -51 7326887;-5504944097\
    663 -51 7326886;86110767876115 -52 7326885;10987039277847 -51 7326859;666712462451 -48 732\
    6857;-11095646677585 -51 7326855;3085285888365 -51 7326854;14448307810621 -51 7326853;1740\
    7606146851 -50 7326852;-9245228519779 -51 7326763;54176695813 -44 7326761;-9207184506049 -\
    51 7326759;4244160858765 -50 7326758;-9250552085749 -50 7326757;-7736616027481 -50 7326756\
    \x3b31859230134875 -52 7326753;1572142519849 -49 7326731;5286273477715 -51 7326729;5889532\
    716711 -51 7326727;1950781607713 -51 7326726;-18052541498569 -51 7326725;-3042060719155 -5\
    1 7326724;6616054705447 -51 7326721;3631253086585 -49 7326720;2825069467903 -49 7273836"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 5358).take 417) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice010.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice011.rows).drop
        238).take 417 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.more (PrefixCheck326337.two 238 417
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice010.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice011.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 5485).take 202) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice010.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice011.rows).drop
        365).take 202 := by
  have h := PrefixCheck326337.two 365 202 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice010.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice011.prefixPageLength
      (by decide)
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 619
    (certificateNumeral% "681246825338467533951300385258313346469546807833705658240775240193545\
    3629032505315806214550524103801938882026248295904568164908531727896543844938612183401335\
    5627519234351047763393243057286075096859269320230578589121257560854628183465478931926295\
    45325733223914805577419429836952493728874914381824")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 5358).take 417)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 5485).take 202)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice014
end
end

/- ENReplay.Coefficients.Block332UpperMerge05Part0001Slice015 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice015



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "8992763192439 -51 7273835;20842171441\
    115 -51 7273771;-3654879340841 -51 7273708;1876848927265 -50 7273707;-19542590375257 -51 7\
    273705;-187408639871 -45 7273704;-5244288687973 -51 7273703;-7920490937155 -50 7273643;363\
    62541953 -46 7273641;-2747727603977 -49 7273639;1074143014367 -49 7273637;9910399628715 -5\
    1 7273611;14803097004121 -51 7273607;1494305805567 -50 7273605;1796645385401 -51 7273548;2\
    031666980699 -50 7273547;22206096731095 -51 7273545;-9462547503909 -51 7273544;69752818457\
    95 -49 7273543;7944204439069 -51 7273541;-11122254337949 -51 7273540;-11939816432089 -51 7\
    273539;244278207703 -50 7273538;18996149693853 -51 7273515;1224737143121 -49 7273513;-1717\
    2897006073 -51 7273511;-1397651764657 -51 7273509;631342176563 -49 7273508;-84777500331 -4\
    9 7273506;-4127147474219 -51 7273505;544616371421 -50 7273483;1669143999641 -51 7273481;49\
    8692076095 -47 7273479;-1458698005647 -50 7273477;-2711951255015 -50 7273476;-168949901073\
    3 -51 7273474;1458235022201 -50 7273473;4068701428231 -49 7273472;14748044998389 -50 72656\
    44;2474193846381 -50 7265643;-2218548895865 -51 7265580;-5653528400361 -50 7265579;2162896\
    5820075 -51 7265547;3527743569461 -50 7265545;2016715414679 -51 7265516;-24768447586753 -5\
    1 7265515;4439508276023 -51 7265513;22425193243459 -51 7265512;-9798142469989 -51 7265511;\
    -12557834869897 -51 7265452;34663214045201 -51 7265451;13663758711097 -51 7265449;-4504209\
    291751 -50 7265448;39963683620207 -51 7265447;-13787072912747 -51 7265445;1956050705199 -5\
    0 7265420;-1000319355129 -47 7265419;-7652591865529 -50 7265416;-45575013711 -43 7265415;-\
    868852265113 -51 7265413;2366855891211 -51 7265356;-2609021522711 -51 7265355;158408307159\
    91 -51 7265353;-3150133663955 -50 7265352;2016274512831 -50 7265351;23032017962981 -51 726\
    5349;-30026464255 -43 7265348;-4303414893977 -51 7265346;1640446803337 -49 7265324;1595973\
    908625 -48 7265323;-142988264915 -51 7265321;3061249494367 -50 7265320;-13518050340545 -5\
    1 7265319;-24176169061625 -51 7265317;4569954651537 -49 7265316;-1873596186239 -51 7265314\
    \x3b6923291623633 -51 7265313;-2007009915635 -51 7265292;978862437183 -50 7265291;-2264273\
    221011 -49 7265289;-2739035602247 -50 7265288;28261634270931 -51 7265287;-791103835735 -4\
    9 7265285;106360210023 -48 7265284;19473950457913 -51 7265282;-6330929946925 -49 7265281;-\
    9892445402053 -51 7265280;20164697140469 -51 7257452;1759768719025 -50 7257451;67852537867\
    75 -51 7257387;10259763852093 -50 7257324;-8425356652665 -50 7257323;-5780903469919 -51 72\
    57321;-10258621140807 -51 7257320;-1165160924205 -48 7257319;22880336469913 -51 7257259;-2\
    239816813919 -48 7257257;2351211124973 -50 7257255;-7617877834479 -50 7257253;226538068325\
    71 -51 7257164;-1833339543029 -48 7257163;2233564927757 -48 7257161;6987243471121 -50 7257\
    160;12635780218245 -51 7257159;-5082925411677 -51 7257157;3576838207815 -50 7257155;-67698\
    16222287 -51 7257154;6982793478455 -51 7257131;-229610162957 -48 7257129;6844491366621 -5\
    1 7257127;1654053909311 -50 7257125;-5851212133923 -50 7257122;3710830295041 -51 7257121;-\
    5938256338037 -50 7257099;-16609923003 -48 7257097;14365275511729 -51 7257095;314744892961\
    3 -49 7257093;-20396364197141 -51 7257090;-1421829986819 -50 7257089;-2063880197421 -50 72\
    57088;-6294839381099 -51 7077164;5218873034691 -51 7077161;5520550758091 -50 7077100;13349\
    108121641 -51 7077097;27906152803641 -51 7077065;4547119914235 -51 7077063;2177039775091 -\
    49 7077062;-3836547632005 -50 7077033;5420289365949 -50 7077031;-3740684788481 -49 7077030\
    \x3b-5627684334305 -51 7077029;9408540951177 -50 7076972;16498952260265 -51 7076971;894039\
    0107081 -51 7076969;196232167943 -49 7076967;40501813658861 -51 7076966;-19982610883455 -5\
    1 7076965;-5636989102973 -50 7076964;-1886856883435 -50 7076963;-4568908073045 -50 7076937\
    \x3b-3074251830613 -50 7076934;4839930399865 -51 7076933;-46450776263 -51 7076931;-1311031\
    4527673 -51 7076876;-5261794997001 -50 7076875;-1702258125197 -49 7076873;5628993379677 -5\
    0 7076871;-3655146565047 -50 7076870;-799352839327 -49 7076869;-8081110635217 -51 7076868;\
    -3118242161335 -51 7076867;-3491486002053 -51 7076866;-3160771332035 -50 7076865;183474381\
    3329 -50 7076864;892809611407 -48 7073068;5824771673621 -50 7073065;-175241301551 -49 7073\
    004;2387604507171 -51 7073001;305349887075 -45 7072969;7592790135019 -51 7072967;-21204691\
    41993 -49 7072966;4943530496575 -51 7072937;-9326787988781 -51 7072935;17925655353377 -51 \
    7072934;-1584111031861 -48 7072933;-1114270024489 -48 7072876;911689670653 -48 7072875;-22\
    029956731641 -51 7072873;1606350050167 -47 7072871;6270738667541 -51 7072870;1658892466521\
    9 -51 7072869;-15499949460443 -50 7072868;-736243157133 -48 7072867;-178564161061 -45 7072\
    780;743885053661 -50 7072779;22025873736589 -51 7072777;-5973867087693 -51 7072775;-273273\
    1654505 -49 7072774;2314500527421 -49 7072773;21627055435007 -51 7072772;-8195292835863 -5\
    0 7072771;-6602579491337 -51 7072769;-622128273039 -50 7072768;-4867082648999 -51 7060876;\
    -177163621035 -50 7060844;-1660495217487 -49 7060780;-4277839612037 -51 7060779;1909033451\
    613 -51 7060716;19975214257 -42 7060713;617050718979 -48 7060684;-2017607495243 -50 706068\
    3;-3564289627159 -51 7060681;1124178086527 -51 7060679;6231381004573 -51 7060678;728263013\
    25 -44 7060652;571670170289 -51 7060651;-1227995438325 -48 7060649;27957173507569 -51 7060\
    647;6468038548421 -50 7060646;-2035055450733 -51 7060645;2022453328045 -49 7060588;3723438\
    247555 -50 7060587;3654325802267 -51 7060585;846467270555 -49 7060583;13095531359783 -51 7\
    060582;-7473222048915 -49 7060581;-1398045485367 -48 7060579;367533368937 -49 7060556;-854\
    9330078507 -51 7060553;498928816439 -47 7060550;-108483359989 -47 7060549;-957857052821 -4\
    9 7060547;-200052423791 -49 7060524;-13204072997037 -51 7060523;2820521442131 -51 7060521;\
    -2693293149067 -49 7060519;-870186447675 -47 7060518;1336947753299 -51 7060517;12785239861\
    83 -51 7060515;312803987941 -45 7060514;1908058280389 -49 7060513;2446333680891 -48 706049\
    2;6008973933739 -50 7060491;-1500437051705 -48 7060489;7062149039845 -51 7060487;574982878\
    5727 -50 7060486;-2972653621897 -48 7060485;-5590623894965 -49 7060483;18906595688265 -51 \
    7060482;-5279715567211 -50 7060481;-7050276858277 -51 7060480;4720409288605 -51 7058796;-1\
    0743411667041 -51 7058795;9801640745237 -51 7058732;26364943283451 -50 7058731;-1253008193\
    3837 -50 7058729;-721483641513 -49 7058668;1056880433489 -51 7058667;14648233213983 -51 70\
    58665;2066974483955 -49 7058663;-3421866082789 -51 7058636;-11373710917263 -50 7058635;-68\
    30246921781 -51 7058633;1229932505109 -48 7058631;2819782743913 -50 7058630;-232525536503\
    7 -49 7058604;4648406825009 -51 7058603;-4184782326017 -51 7058601;-19695488388757 -51 705\
    8599;9126581570431 -51 7058598;8169130188101 -51 7058539;-812142648027 -48 7058537;1141128\
    0057 -42 7058535;-14186896457989 -50 7058534;-4290473435939 -51 7058533;1650854778073 -50 \
    7058508;-5147217151847 -48 7058507;12339505164429 -50 7058505;10183875077023 -51 7058503;-\
    24744274669881 -51 7058502;-13899093680433 -51 7058501;5232200593739 -51 7058499;-37432195\
    32519 -51 7058498;351316497 -45 7058444;12505475286529 -49 7058443;-81029791257999 -51 705\
    8441;5105905842381 -50 7058439;4957682002099 -51 7058438;-10042286810441 -50 7058437;33131\
    21247961 -50 7058435;224356468445 -51 7058434;-835279768195 -47 7058432;-3951167857543 -5\
    0 7056748;-4099269011131 -50 7056747;1729732662629 -50 7056556;2052832717387 -51 7056555;3\
    4993141134427 -51 7056553;18070610569545 -51 7056549;134431645531 -50 7056492;273929779937\
    1 -51 7056491;33426025703501 -50 7056489;9740204803241 -51 7056487;24285973914479 -51 7056\
    485;-21957127795669 -51 7056483;-1151756622761 -47 7056428;-18512969009141 -51 7056427;-37\
    689231548027 -51 7056425;6332382968497 -50 7056423;-12767739441919 -50 7056422;-1166429384\
    4591 -50 7056421;-487934241909 -50 7056419;-5159106282121 -50 7056417;5404559134393 -50 70\
    56395;-28101730934225 -51 7056389;6831430345097 -50 7056387;20194241633677 -51 7056385;244\
    1021467521 -49 7056384;55269887381689 -52 3013995;4726005250167 -51 3013899;4724526719356\
    5 -52 3013897;5747455447429 -49 3013835;8718065350995 -51 3013832;24325568102807 -51 30138\
    30;-20372640786615 -51 3013803;-1511481628701 -51 3013800;-12828240684167 -51 3013798;3230\
    6480903453 -52 3013797;7743506783463 -51 3013739;1185810199325 -50 3013737;-637372414001 -\
    47 3013734;-13296219816401 -51 3013733;24680333938003 -51 3013732;2028439723335 -51 301370\
    7;5414292285977 -51 3013704;14155229991847 -51 3013702;-2432140126427 -50 3013701;33114171\
    2007 -48 3013699;19699823607905 -51 3013698;1999188815971 -50 3013675;-7021550959139 -51 3\
    013672;1945291523339 -49 3013670;-2669864503291 -50 3013669;-9754981164549 -51 3013667;-20\
    0250852489 -47 3013666;2662481885371 -49 3013665;-21739288358377 -51 3013643;432009975622\
    7 -49 3013640;2926154946483 -51 3013638;3412159264311 -50 3013637;5812907963477 -51 301363\
    5;8656068099359 -51 3013634;-6460682630797 -50 3013633;11447566169685 -50 3013632;18105319\
    541111 -51 2997611;-633003315649 -48 2997547;-147194223985 -47 2997515;3226317896629 -50 2\
    997513;-285081687653 -50 2997451;386646093627 -46 2997449;12368079978153 -51 2997448;91640\
    79342859 -51 2997446;-22295822952811 -51 2997419;-11933241396883 -51 2997417;830636435655\
    7 -51 2997416;-5396296891343 -51 2997414;-5832104382299 -51 2997413;-489637047131 -50 2997\
    355;-1774021001953 -51 2997353;-1495319182227 -49 2997350;11907800685703 -50 2997349;-5475\
    859987443 -51 2997323;18081238296413 -51 2997321;3858159189443 -50 2997320;1296565747431 -\
    50 2997318;18885361105565 -50 2997317;34204328304141 -51 2997315;1728638394155 -49 2997314\
    \x3b-5974678202583 -50 2997291;283839704543 -50 2997289;-16329355936519 -51 2997288;-11013\
    40671467 -48 2997286;-1484763919251 -48 2997285;-4055215336841 -51 2997283;-12769602341 -4\
    6 2997282;577240051491 -51 2997281;-678812628899 -47 2997259;-311062675097 -49 2997257;-48\
    00607277545 -49 2997256;4203004236581 -50 2997254;40430052648753 -51 2997253;-20432436581\
    9 -48 2997251;5614929542323 -51 2997250;-12499946315703 -51 2997249;-24323296439 -51 29972\
    48;47523764190887 -52 2608491;-25254559574143 -51 2608395;140800830670703 -52 2608392;6389\
    0353589 -51 2608363;788696679995 -47 2608360;14173498008665 -50 2608359;4163791583089 -51 \
    2608331;5783583260211 -51 2608328;50568117449 -46 2608327;43585432808789 -52 2608326;57400\
    79712425 -51 2608267;3327212777317 -48 2608264;-231685623279 -46 2608263;-1754181531331 -4\
    8 2608262;18968063687135 -50 2608261;7839846043 -50 2608171;19317682734271 -51 2608168;-82\
    8596784527 -47 2608167;9230327414595 -51 2608166;10755251064605 -51 2608164;4760707148579\
    5 -52 2608161;-6560137225555 -50 2608139;14199922521717 -50 2608136;-4882322293625 -51 260\
    8135;-422825647395 -48 2608134;160534935567 -50 2608132;-10089893434957 -51 2608129;610225\
    05726097 -52 2608128;1911233849033 -51 27025994288201736;-457292266321 -47 270259942861046\
    40;4569903239255 -51 27025994286104584;-13397161641111 -51 27025993950560320;9246204729 -4\
    4 27025993950560264;-13667846794423 -51 27025993948463112;-6080107988153 -51 2702599394007\
    4504;-1361595439661 -50 27025993818439744;-27337982119067 -51 27025993818439688;-563157306\
    363 -51 27025993816342592;-24282598123257 -51 27025993816342536;880275839589 -50 270259938\
    14245440;-10847184061929 -51 27025993814245384;9631481388379 -51 27025993812148232;1375710\
    434885 -49 27025993810051136;-3193235981841 -50 27025993810051080;4531772428205 -51 270259\
    93805856832;4376092459127 -50 27025993805856776;10076033276833 -51 27025993803759624;31418\
    71419257 -49 27025993801662528;-1923621213907 -50 27025993801662472;4358154611055 -49 2702\
    5993749233728;9098898597825 -50 27025993749233672;4790268342511 -51 27025993747136520;-156\
    76991936473 -51 27025993742942272;-3639360416999 -50 27025993742942216;251071886945 -49 27\
    025993740845064;-5531999248037 -51 27025993738747912;1794864212323 -50 27025993734553664;2\
    150155194845 -50 27025993734553608;-6144024198825 -50 27025993732456456;-6425812930221 -5\
    1 27025993682124864;2417315453893 -50 27025993682124808;8122442933015 -51 2702599367163904\
    8;5232209619007 -50 27025993667444800;2386330065835 -51 27025993667444744;3075998358441 -5\
    0 27025993665347592;1264203763093 -51 27025992140718088;-3248413616913 -50 270259921386209\
    92;-5641672872619 -51 27025992138620936;-2377720210833 -50 27025991803076672;275463340308\
    5 -51 27025991803076616;2320084540483 -49 27025991800979464;-1381971250043 -50 27025991792\
    590856;1151321470527 -48 27025991670956096;-9025727470313 -51 27025991670956040;-262431198\
    9729 -48 27025991668858944;-14399135690749 -51 27025991668858888;246736724583 -46 27025991\
    666761792;-14104142961073 -51 27025991666761736;2669802211671 -51 27025991664664584;-13637\
    71688811 -49 27025991662567488;-3825655829757 -50 27025991662567432;5923232859455 -51 2702\
    5991658373184;16070743107019 -51 27025991658373128;2681576333157 -50 27025991656275976;214\
    6682125221 -51 27025991654178880;4912623689373 -51 27025991654178824;-647126434611 -51 270\
    25991601750080;-4014844403603 -49 27025991601750024;858492881853 -50 27025991599652872;445\
    6242517405 -50 27025991595458624;-460116006533 -45 27025991595458568;226512235087 -48 2702\
    5991593361416;-5639626586055 -51 27025991591264264;-1844746146983 -51 27025991587070016;95\
    2342872619 -50 27025991587069960;5446853955681 -51 27025991584972808;2360155606397 -50 270\
    25925568725000;-1077936258835 -51 27025925566627904;6040418659405 -50 27025925566627848;35\
    6896237419 -47 27025925499519040;-852309514721 -51 27025925499518984;4072035625569 -50 270\
    25925367398464;-7345763903421 -51 27025925367398408;-6118535441773 -51 27025925365301312;-\
    6743762234491 -51 27025925365301256;13915326439073 -51 27025925231083584;113478149213 -49 \
    27025925231083528;9099868497 -45 27025925228986376;-1002547797139 -49 27025925224792128;82\
    2578423405 -51 27025925224792072;-4602534640385 -51 27025925220597768;1040251135813 -51 27\
    025925098963008;418432693247 -50 27025925098962952;-2748478798587 -49 27025925096865856;49\
    37344005553 -50 27025925096865800;2605851306737 -49 27025925094768704;-5281717994295 -50 2\
    7025925094768648;-286986589883 -46 27025925092671552;1593480753685 -50 27025925092671496;7\
    83937679353 -50 27025925090574400;-344190123185 -48 27025925090574344;-6914123728281 -50 2\
    7025925086380096;-1124674967401 -51 27025925086380040;-7454677863679 -51 27025925084282888\
    \x3b-5144987922717 -50 27025925082185792;11713555223877 -51 27025925082185736;-97948960967\
    19 -51 27025925029756992;-6705325189557 -51 27025925029756936;-9975359211261 -51 270259250\
    27659784;-6381042030029 -51 27025925023465536;11412281194353 -51 27025925023465480;-956798\
    3871625 -51 27025925019271176;-374816349533 -49 27025925015076928;-30159055317243 -51 2702\
    5925015076872;904001524871 -48 27025925012979720;-1974855744637 -48 27025924962648128;1058\
    771986853 -51 27025924962648072;1847189090159 -51 27025924952162312"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 5775).take 464) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice011.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice012.rows).drop
        143).take 464 := by
  have h := PrefixCheck326337.more (PrefixCheck326337.two 143 464 (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice011.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice012.prefixPageLength
      (by decide))
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice013.rows
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 5687).take 82) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice011.rows.drop 55).take
        82 := by
  have h := PrefixCheck326337.one 55 82 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice011.prefixPageLength (by
      decide)
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 546
    (certificateNumeral% "885013867425399279432724489677880464239373297970457245077198789848084\
    5449349419839473415087102380014125075769949884772167043006922631979613424798405058719568\
    2709984208386127815087445")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 5775).take 464)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 5687).take 82)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice016



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-905247710081 -50 27025924947968064;1\
    391274690091 -51 27025924947968008;3810923218871 -51 27025924945870856;896448479545 -50 27\
    025923421241352;9027097830541 -51 27025923419144256;16468636862649 -51 27025923419144200;3\
    524552156773 -51 27025923352035392;3874326699455 -50 27025923352035336;-767221673901 -48 2\
    7025923219914816;5230648289415 -51 27025923219914760;-3978086194499 -51 27025923217817664;\
    -4698048617431 -50 27025923217817608;-840693699637 -47 27025923083599936;7427956421147 -5\
    1 27025923083599880;-6556976896389 -51 27025923081502728;-6420160840029 -51 27025923077308\
    480;-5475597207793 -50 27025923077308424;3848441453 -45 27025923073114120;21192017689637 -\
    51 27025922951479360;21948153003019 -51 27025922951479304;-3171109016289 -50 2702592294938\
    2208;550435518639 -49 27025922949382152;3557921882021 -50 27025922947285056;7695838619621 \
    -50 27025922947285000;1613471590231 -48 27025922945187904;-10146062295621 -51 270259229451\
    87848;292103782457 -50 27025922943090752;-5145959925217 -50 27025922943090696;435402285172\
    9 -51 27025922938896448;-3833936404731 -51 27025922938896392;-1969377766091 -51 2702592293\
    6799240;3269010571449 -50 27025922934702144;-227418113043 -47 27025922934702088;4629821491\
    903 -51 27025922882273344;16698378954821 -51 27025922882273288;-6426378273785 -51 27025922\
    880176136;18438530906109 -51 27025922875981888;388989230829 -50 27025922875981832;-1060007\
    8801565 -51 27025922871787528;4024258276517 -50 27025922867593280;5071329251065 -51 270259\
    22867593224;-6779951581905 -50 27025922865496072;-13969530526951 -51 27025719343185984;502\
    366643199 -49 27025719343185921;-4755557683657 -50 27025719338991680;1664818422897 -51 270\
    25719338991617;2864438738151 -50 27025719208968256;4227839627965 -51 27025719208968200;914\
    4626783027 -51 27025719208968193;-5802107185861 -51 27025719206871104;8587076802729 -51 27\
    025719206871041;7346065970615 -50 27025719204773952;6789822375011 -51 27025719204773889;19\
    3558565587 -50 27025719200579648;4907750929483 -51 27025719200579585;7036143716207 -51 270\
    25719137665088;4171176479067 -51 27025719137665025;9354259636717 -51 27025719133470784;625\
    2616486713 -50 27025719133470721;-833709015909 -48 27025719007641664;1007014478797 -50 270\
    25719007641608;4992914099145 -51 27025719007641601;-6356916001565 -51 27025719005544512;75\
    08949569691 -50 27025719005544456;-809205727719 -50 27025719005544449;-2939578266311 -49 2\
    7025719003447360;3937129729001 -51 27025719003447304;1226654890095 -50 27025719003447297;-\
    9870614749765 -50 27025718999253056;1169643988719 -49 27025718999253000;-15306767141107 -5\
    1 27025718999252993;-82442891657 -48 27025718997155904;4543936472557 -51 27025718997155848\
    \x3b-424578864077 -48 27025718997155841;523481543493 -51 27025718995058752;1194990691231 -\
    48 27025718995058689;2261825251555 -49 27025718992961600;3759723216519 -51 270257189929615\
    44;2228166454863 -50 27025718992961537;-8509318122723 -49 27025718936338496;1001663003790\
    5 -51 27025718936338440;-8393333663569 -51 27025718936338433;3365889087205 -50 27025718932\
    144192;604725423011 -49 27025718932144136;3470517607777 -49 27025718932144129;155837385381\
    3 -50 27025718930047040;-1497338723153 -51 27025718930046977;831831156391 -50 270257189258\
    52736;2132260839073 -49 27025718925852680;-255355335213 -46 27025718925852673;20754581758\
    9 -48 27025718923755584;-2880223825945 -50 27025718923755521;-19732877768959 -51 270257188\
    06315072;-2020564575497 -51 27025718806315016;684062145723 -50 27025718806315009;761645710\
    0763 -50 27025718804217920;-1175207347493 -49 27025718804217864;-3500687413185 -50 2702571\
    8804217857;8433158235613 -51 27025718802120768;-340574768415 -49 27025718802120705;-752365\
    9877561 -50 27025718797926464;2260967875229 -50 27025718797926401;-5471596370177 -50 27025\
    718795829312;-7156144665043 -51 27025718795829249;2455713460361 -48 27025718793732160;2638\
    955889291 -49 27025718793732104;4133772815701 -51 27025718793732097;17277530114925 -51 270\
    25718791635008;-5457453339935 -51 27025718791634952;781655717815 -46 27025718791634945;-86\
    2649890955 -47 27025718789537856;-733119866673 -48 27025718789537800;-4563111303467 -51 27\
    025718789537793;843504123973 -48 27025718787440704;38234165735 -43 27025718787440641;11358\
    23755281 -48 27025718785343552;9595435126083 -51 27025718785343489;12307053506647 -51 2702\
    5715048218688;267331954409 -50 27025715048218625;3077843303475 -51 27025715046121536;18162\
    893393721 -51 27025715046121473;-686880581449 -48 27025715044024384;-2740364357887 -49 270\
    25715044024321;13141460385947 -51 27025714914000960;-1326595875801 -51 27025714914000897;-\
    24659538051 -49 27025714911903808;-102861308063 -51 27025714911903745;6760729651487 -51 27\
    025714909806656;4382170283875 -49 27025714909806593;454635535643 -49 27025714905612352;180\
    7865474663 -49 27025714905612289;14460828929549 -51 27025714842697792;-672774896601 -49 27\
    025714842697729;6466579964201 -50 27025714838503488;-1676715509243 -51 27025714838503425;9\
    91206815909 -50 27025714779783232;94002526691 -46 27025714779783169;681727105571 -49 27025\
    714777686080;-3837362281609 -51 27025714777686017;575727693699 -51 27025714775588928;-2962\
    865439989 -49 27025714775588865;12816236843835 -50 27025714771394624;1525268812697 -48 270\
    25714771394561;2802665351201 -49 27025714769297472;-5006244523747 -51 27025714769297409;-1\
    592854565717 -49 27025714767200320;-1080635973073 -50 27025714767200257;-11317362097003 -5\
    1 27025714712674368;3183426234811 -51 27025714712674305;-827936812455 -49 2702571471057721\
    6;654425822723 -48 27025714710577153;268608411647 -48 27025714708480064;-987600647457 -50 \
    27025714708480001;-1921255247051 -50 27025714704285760;4242464418271 -51 27025714704285697\
    \x3b-111752722799 -51 27025714702188608;-1159266374579 -51 27025714702188545;-881323080102\
    7 -51 27025714700091456;-799262285679 -51 27025714700091393;275269848675 -49 2702571469799\
    4304;5990540546119 -51 27025714697994241;-555557322075 -48 27025714645565504;452446087079\
    5 -50 27025714645565441;1222288929213 -51 27025714643468352;-1526546103475 -50 27025714643\
    468289;2271836533851 -50 27025714641371200;7522254752821 -50 27025714641371137;10151455802\
    741 -51 27025714637176896;40432993967 -46 27025714637176833;13576618564091 -51 27025714635\
    079744;557610875893 -49 27025714635079681;-3955997427989 -50 27025714632982592;13600556230\
    77 -48 27025714632982529;6249975301419 -50 27025714630885440;7955778565389 -51 27025714630\
    885377;11075392661063 -51 27025714628788288;5533648979331 -51 27025714628788225;-240281114\
    4165 -51 27025714511347776;9200385291621 -51 27025714511347713;38253632803 -50 27025714509\
    250624;-79712992663 -48 27025714509250561;462490356691 -51 27025714507153472;-101708706878\
    49 -51 27025714507153409;1444923934489 -49 27025714502959168;-6820173092945 -51 2702571450\
    2959105;-9465575086969 -50 27025714500862016;1702356456581 -50 27025714500861953;-52466861\
    47561 -51 27025714498764864;753838961231 -47 27025714498764801;12486532065555 -51 27025714\
    496667712;7873474217527 -51 27025714496667649;7184572709897 -51 27025714494570560;-6462932\
    408395 -51 27025714494570497;-39531421565 -49 27025714490376256;2632844055581 -51 27025714\
    490376193;-2205899764529 -51 27025650623709248;1909083970027 -50 27025650623709185;7851775\
    788577 -50 27025650619514944;-218715274731 -51 27025650619514881;-13889075654869 -51 27025\
    650489491520;-2249476695125 -50 27025650489491464;-5975486960841 -51 27025650489491457;993\
    5853674779 -51 27025650487394368;7793751953465 -51 27025650487394305;1136633119625 -50 270\
    25650485297216;-1011409666161 -49 27025650485297153;-13061260149301 -51 27025650481102912;\
    1946352871267 -51 27025650481102849;14234441437877 -51 27025650288164928;-5160652531233 -5\
    0 27025650288164872;4531518778655 -51 27025650288164865;-751323403049 -50 2702565028606777\
    6;8444230902779 -51 27025650286067720;-4875641778603 -51 27025650286067713;-1629696953649 \
    -51 27025650283970624;592052815667 -49 27025650283970568;-224659917527 -48 270256502839705\
    61;-3979810911339 -51 27025650279776320;-2819928414603 -51 27025650279776264;1327366024009\
    1 -51 27025650279776257;9540221043595 -51 27025650275582016;5042681961993 -51 270256502755\
    81953;3256145141119 -50 27025650273484864;159409936063 -48 27025650273484808;-21169973083\
    1 -45 27025650273484801;495629072607 -50 27025650216861760;3215679258027 -51 2702565021686\
    1704;-5203533907163 -51 27025650216861697;624441065575 -50 27025650212667456;1695243249069\
    1 -51 27025650212667400;3929139694405 -50 27025650212667393;72287734251 -45 27025650206376\
    000;-4213562823337 -51 27025650206375944;3406208761035 -50 27025650206375937;-651830183985\
    5 -51 27025650204278848;-110129757783 -51 27025650204278785;-292260447985 -51 270256500868\
    38336;-146824274521 -45 27025650086838280;295565662781 -47 27025650086838273;-764984334316\
    7 -51 27025650084741184;17274432673225 -51 27025650084741128;-8499884221313 -51 2702565008\
    4741121;-1791432876825 -51 27025650082644032;707613972461 -50 27025650082643969;6599199347\
    429 -50 27025650078449728;3299502816587 -49 27025650078449665;2355760763747 -50 2702565007\
    4255424;-276844877989 -51 27025650074255368;-5360171381 -48 27025650074255361;-13306551922\
    497 -51 27025650072158272;4980734449037 -51 27025650072158216;-20852058750435 -51 27025650\
    072158209;371429865003 -49 27025650070061120;179723336059 -45 27025650070061064;7475168206\
    775 -51 27025650070061057;-571187845947 -51 27025650067963968;2788782586139 -51 2702565006\
    7963905;-6554267464397 -51 27025650065866816;786612261781 -51 27025650065866753;-163868366\
    99249 -51 27025646328741952;8952954698169 -51 27025646328741889;-9734004369501 -50 2702564\
    6326644800;-2920568358169 -50 27025646326644737;1497094225393 -49 27025646324547648;293345\
    3867315 -49 27025646324547585;4654766556741 -51 27025646194524224;704216803165 -48 2702564\
    6194524161;24906371547093 -51 27025646192427072;-5986509367 -50 27025646192427009;-4618100\
    542085 -50 27025646190329920;-7199551515033 -51 27025646190329857;760670518649 -47 2702564\
    6186135616;-2511519552685 -50 27025646186135553;-7058436512655 -51 27025646060306496;76827\
    04050247 -51 27025646060306433;-13918610566811 -51 27025646058209344;-6085892946441 -50 27\
    025646058209281;-5106638154111 -51 27025646056112192;-5070853542675 -49 27025646056112129;\
    -9362721928445 -51 27025646051917888;-2484971018463 -51 27025646051917825;-19351064784921 \
    -51 27025646047723584;-2774212043697 -51 27025646047723521;-14148955852317 -51 27025645993\
    197632;2681099547917 -50 27025645993197569;-7098594278205 -51 27025645991100480;-455018127\
    5355 -50 27025645991100417;11379665487621 -50 27025645989003328;-10491737342153 -51 270256\
    45989003265;-13836969363841 -51 27025645984809024;-3168628357897 -51 27025645984808961;187\
    3237765725 -50 27025645980614720;-1439387893673 -50 27025645980614657;-894296721859 -51 27\
    025645978517568;-494298720093 -48 27025645978517505;-8679424893807 -51 27025645926088768;2\
    201822137429 -49 27025645926088705;4548311598871 -51 27025645923991616;77275286885 -49 270\
    25645923991553;-4665305165529 -51 27025645921894464;-9890259849137 -51 27025645921894401;1\
    5156135088615 -51 27025645917700160;177067427979 -45 27025645917700097;-24155058570375 -5\
    1 27025645913505856;2356138538261 -51 27025645913505793;467664849825 -47 27025645911408704\
    \x3b-2750290546573 -50 27025645911408641;770602286023 -51 27025645909311552;552660295047 -\
    47 27025645909311489;-11208186729891 -51 27025645791871040;-11070701370897 -51 27025645791\
    870977;-6334233719427 -50 27025645789773888;-12005474302185 -51 27025645789773825;-1069326\
    603689 -51 27025645787676736;-1336864196653 -49 27025645787676673;-8277384233465 -50 27025\
    645783482432;3705281992153 -51 27025645783482369;-1113719394137 -50 27025645779288128;1029\
    947298955 -50 27025645779288065;-791587308453 -50 27025645777190976;14673741648979 -51 270\
    25645777190913;-1842197308903 -48 27025645775093824;-1958414412085 -49 27025645775093761;-\
    879846354399 -51 27025645770899520;232111030999 -51 27025645770899457;179654299317 -46 270\
    25444331061256;-686459862619 -49 27025444328964160;722350494077 -49 27025444328964104;-388\
    5551485261 -50 27025444324769800;916277967163 -49 27025444322672704;5494784635801 -51 2702\
    5444322672648;-5636081068469 -51 27025444255563840;-1425604880965 -49 27025444255563784;-4\
    328684645759 -51 27025444188454976;-3840040512989 -50 27025444188454920;63327860725 -51 27\
    025444186357768;90903999823 -47 27025444184260616;5046788643423 -51 27025444056334400;1584\
    87001065 -49 27025444056334344;-558347121959 -51 27025444054237248;-5541027779467 -51 2702\
    5444054237192;-263253110437 -48 27025444052140096;6623259630949 -51 27025444052140040;1923\
    081018855 -51 27025444050042944;-6075505017777 -51 27025444050042888;-12620192209433 -51 2\
    7025444047945736;553075568259 -49 27025444045848640;-506649271797 -48 27025444045848584;68\
    34650197163 -50 27025443926310976;8488749224847 -51 27025443926310920;-515097619985 -45 27\
    025443920019520;867119106103 -49 27025443920019464;3516487573703 -51 27025443917922312;846\
    1467638863 -51 27025443915825160;-11408766534577 -51 27025443911630912;24480599761 -44 270\
    25443911630856;-3163076497753 -51 27025443909533704;8708580077117 -51 27025443907436552;39\
    07486877087 -51 27025440036094016;-7845674001173 -51 27025440036093960;-3809044614793 -50 \
    27025440033996864;-5781179628401 -51 27025440033996808;-960386977735 -47 27025440029802504\
    \x3b10554664377463 -51 27025440027705408;-1797352233867 -50 27025440027705352;123977683727\
    5 -50 27025439960596544;-2142992759771 -50 27025439960596488;3123481520147 -51 27025439899\
    779136;-19527213177 -44 27025439899779080;-759642055325 -51 27025439893487680;-38038686868\
    35 -48 27025439893487624;-4653541194147 -51 27025439891390472;1294690244479 -51 2702543988\
    9293320;-7384979147091 -51 27025439767658560;-617211132067 -51 27025439767658504;311763583\
    6357 -51 27025439765561408;-1987007164479 -49 27025439765561352;-3146248723277 -51 2702543\
    9761367104;-436222019425 -50 27025439761367048;22974152618667 -51 27025439759269952;498781\
    415649 -49 27025439759269896;-2418896391441 -49 27025439757172800;-923416765623 -51 270254\
    39757172744;-8528703505539 -50 27025439755075648;-1895280552979 -49 27025439755075592;-498\
    2236941389 -51 27025439752978440;53281761591 -46 27025439750881344;249935128109 -48 270254\
    39750881288;274846514579 -46 27025439631343680;-731945760727 -49 27025439631343624;-113012\
    86219499 -51 27025439625052224;4712674969287 -50 27025439625052168;963480226151 -51 270254\
    39622955016;-5158465035285 -51 27025439620857864;-8370264756131 -51 27025439616663616;5823\
    475003993 -51 27025439616663560;-4765044371479 -51 27025439612469256;36657331985 -50 27025\
    375611584520;-1760231334355 -48 27025375605297152;-4092984886719 -50 27025375605293568;-88\
    9886112745 -51 27025375605293064;-1959227626923 -49 27025375603195968;-4782824178413 -50 2\
    7025375603195912;768892438389 -48 27025375468978240;8318112374137 -51 27025375468978184;-1\
    85081730263 -51 27025375468978177;3695782058105 -51 27025375464783880;-2790438288675 -50 2\
    7025375464783873;-5314690047413 -49 27025375206838272;-2484858629977 -50 27025375206834688\
    \x3b-3092177649375 -50 27025375206834240;1987063383307 -49 27025375206834184;-132125656953\
    01 -51 27025375206834177;848981741947 -49 27025375200546816;-34238892803 -47 2702537520054\
    3232;-778185945387 -49 27025375200542784;12834868119513 -51 27025375200542728;-47926342283\
    3 -50 27025375200542721;-5559455624687 -51 27025375196352512;-1117599326855 -50 2702537519\
    6348928;-3422303103445 -50 27025375196348424;1905928862703 -50 27025375196348417;582707149\
    8965 -51 27025375192154176;23306955507739 -51 27025375192154120;-524572484045 -49 27025375\
    192154113;-2372687859119 -51 27025375190057472;-85491538981 -50 27025375190056968;77562490\
    42383 -50 27025375190056961;-3251381784631 -49 27025375187963904;3023100068779 -51 2702537\
    5187960320;1831190284743 -50 27025375187959816;-708937072195 -50 27025375187959809;5252391\
    764671 -51 27025358431719424;-1435953334227 -51 27025358431715840;-6199281666767 -49 27025\
    358431715329;811760904983 -47 27025358429618688;342298778703 -51 27025358429618177;1098638\
    943539 -47 27025358425427968;1469850319489 -49 27025358425424384;-1909406997527 -49 270253\
    58425423873;4946461046187 -51 27025358423330816;-2271680137091 -49 27025358423327232;25209\
    02288495 -51 27025358423326721;291281104839 -51 27025358291210240;-2148676524481 -48 27025\
    358291206656;-15097188900405 -51 27025358291206145;2808399313129 -50 27025358289113088;-22\
    6462565611 -47 27025358289109504;-9750050056083 -49 27025358289108993;-6108780450061 -50 2\
    7025358284915200;-4352694210453 -51 27025358284914689;-18434570214657 -51 2702535815699251\
    2;-652849632965 -48 27025358156988928;6427498197559 -51 27025358156988417;-6454592382441 -\
    49 27025358154895360;1944484964763 -50 27025358154891776;1640867635935 -51 270253581548912\
    65;-3726361944603 -51 27025358150697472;-3479346418911 -49 27025358150696961;964660386924\
    5 -51 27025358146503168;-19868213963461 -51 27025358146502657;5178243867217 -51 2702535802\
    9066240;6278175514785 -50 27025358029062656;-1544584765799 -51 27025358029062145;-99873641\
    37499 -51 27025358026969088;3504958232351 -50 27025358026965504;6617594269597 -49 27025358\
    026964993;-4923285681631 -51 27025358022774784;856944761967 -49 27025358022771200;-2925788\
    881 -45 27025358022770689;795201099365 -50 27025358020677632"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "1796319146099 -48 27025358020\
    674048;-49084827552301 -51 27025358020673537;15452794992211 -51 27025358016483328;-4303217\
    103497 -51 27025358016479744;-79436555639 -46 27025358016479233;204809013937 -45 270253580\
    12289024;4903516725139 -49 27025358012285440;13228635385317 -50 27025358012284929;16685529\
    56795 -51 27025358010188288;8085038112889 -51 27025358010187777;351782993493 -46 270253580\
    08094720;377063449617 -48 27025358008091136;1459573476569 -48 27025358008090625;2942947559\
    5787 -51 27023657689677832;-488912924981 -50 27023657689677825;533332182139 -48 2702365768\
    7580673;4187194000193 -50 27023657685483528;-1350855337679 -49 27023657685483521;281042316\
    523 -51 27023657551265800;3932940820673 -51 27023657551265793;6430711980517 -50 2702365742\
    1242376;-983497577007 -51 27023657421242369;-9211146768743 -51 27023657419145224;844846467\
    0081 -51 27023657419145217;4107755480801 -50 27023657417048072;-1742398539717 -51 27023657\
    417048065;3095884846083 -50 27023657412853768;-175071934777 -47 27023657412853761;-4912691\
    485857 -50 27023657410756609;1709680676777 -50 27023657408659464;-3488142771201 -50 270236\
    57408659457;-596766089143 -50 27023657354133505;14243072579557 -51 27023657349939208;-3958\
    638227517 -50 27023657349939201;1516921793103 -49 27023657345744897;-4149274600609 -51 270\
    23657341550600;-3880447050817 -51 27023657341550593;277689364569 -48 27023657339453441;832\
    0211169583 -51 27023657282830344;-415668790597 -50 27023657282830337;-3758164797363 -50 27\
    023657274441736"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 6239).take 485) =
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice012.rows ++
        EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice013.rows).drop
        95).take 485 := by
  have h := PrefixCheck326337.two 95 485 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice012.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice013.prefixPageLength
      (by decide)
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 5769).take 27) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice011.rows.drop
        137).take 27 := by
  have h := PrefixCheck326337.one 137 27 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice011.prefixPageLength (by
      decide)
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 512
    (certificateNumeral% "634064160836962293368240521129630817385576067938557820450206503784108\
    2008311524491304273604812309642957264579694507109672263920456397888815748432878978307699\
    6274601437380451705887120456073844296353309683807201626932235530244713933561156511026375\
    9024822606030472402627018359816821205259780096")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 6239).take 485)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 5769).take 27)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice016
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice017



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-9384294181409 -51 27023657274441729;\
    -1155439535197 -49 27023657272344577;-12399960998735 -51 27023657219915777;-3123410479187 \
    -50 27023657215721480;-775039426797 -51 27023657215721473;194458810355 -51 270236572115271\
    69;15520841087311 -51 27023657207332872;-2080190866285 -51 27023657207332865;-89628791891 \
    -49 27023657205235713;-1485385624365 -48 27023657203138561;-2602773220161 -49 270236572010\
    41409;-749410300451 -47 27023653126275080;-4460747156901 -49 27023653126275073;-5482898005\
    93 -50 27023653124177921;14972485300253 -51 27023653122080776;1084665708795 -50 2702365312\
    2080769;11764693361203 -51 27023653115789313;4418486338223 -51 27023653113692168;-50147918\
    38761 -51 27023653113692161;7558882281223 -51 27023653059166209;-22168961077 -48 270236530\
    54971912;-1094707344393 -47 27023653054971905;703328137727 -49 27023653050777601;-57358748\
    91405 -51 27023653046583304;-4287388353171 -50 27023653046583297;-306043986327 -51 2702365\
    3044486145;2542096696935 -51 27023652924948481;4104688438565 -50 27023652912365576;-442437\
    187053 -49 27023652912365569;928022305317 -47 27023652910268417;9060147836337 -51 27023652\
    906074113;-2070222451253 -49 27023588970201096;623193742017 -49 27023588970201089;30182784\
    05455 -51 27023588968103937;5130015455707 -50 27023588966006792;2643349592919 -50 27023588\
    966006785;-6868170698793 -51 27023588701765640;13248377911669 -51 27023588701765633;-17100\
    031917 -46 27023588699668488;563611391815 -48 27023588699668481;-3100094858655 -51 2702358\
    8697571336;11070997675605 -51 27023588697571329;4388523915335 -51 27023588691279873;-84048\
    62318729 -51 27023588689182728;-935086712671 -50 27023588689182721;-6922727836331 -51 2702\
    3588567547905;1017964564859 -49 27023588563353608;-13011597020615 -51 27023588563353601;34\
    71852151199 -49 27023588554965000;-11244228969503 -51 27023588554964993;-1334885585787 -5\
    0 27023588552867841;-78257918903 -48 27023588550770689;-1180657804245 -48 2702358850043904\
    1;2507330238385 -51 27023588496244744;4562337589213 -50 27023588496244737;4639611370121 -5\
    0 27023588487856136;-4536108044605 -50 27023588487856129;-6598967182771 -50 27023588483661\
    825;-207189917527 -48 27023588481564673;7263365835729 -51 27023580380266504;2830901755829 \
    -50 27023580380266497;-27120281001 -48 27023580378169345;4087269360409 -51 270235803760722\
    00;241886362065 -48 27023580376072193;3497673633425 -51 27023580111831048;-142716653479 -5\
    0 27023580111831041;5312033179943 -51 27023580109733896;13511186497039 -51 270235801097338\
    89;-7400999039887 -50 27023580107636744;-1698565450513 -48 27023580107636737;1546732955602\
    9 -51 27023580101345281;4429661974311 -50 27023580099248136;-20924181775649 -51 2702358009\
    9248129;-575947343555 -50 27023579977613313;-945506804245 -50 27023579973419016;-188710954\
    69109 -51 27023579973419009;-12763092763553 -51 27023579965030408;4036663930813 -51 270235\
    79965030401;997075782851 -51 27023579960836097;-101632161623 -47 27023579910504449;1577806\
    311915 -51 27023579906310152;11662230686221 -51 27023579906310145;15407342437427 -51 27023\
    579897921544;-6831938575857 -51 27023579897921537;3271487458387 -49 27023579893727233;6502\
    977966403 -51 27023579891630081;-56979344905 -47 27023245372817472;5099827026251 -51 27023\
    245372817416;-10604166223891 -51 27023245372817409;-72655143951 -48 27023245368623168;-802\
    963183357 -50 27023245368623112;-1998333922583 -51 27023245368623105;-1026807523889 -50 27\
    023245238600192;4119822639089 -51 27023245238599688;5018987625659 -50 27023245238599681;-9\
    56262460617 -49 27023245234405888;-3423591412843 -50 27023245234405440;7768493338283 -50 2\
    7023245234405384;-3146996547653 -50 27023245234405377;1470279768333 -51 27023245232308288;\
    1025560566529 -50 27023245232308232;-7952048471587 -51 27023245232308225;-519766134071 -4\
    9 27023245230211584;509403390269 -47 27023245230211080;-292103475275 -48 27023245230211073\
    \x3b-666182416281 -48 27023245171490880;-5729201065739 -51 27023245171490824;-43995619089 \
    -44 27023245171490817;10666240168889 -51 27023245167296576;-2408563691285 -50 270232451672\
    96520;-2255765411705 -50 27023245167296513;-2851818788471 -50 27023245163102720;2068232411\
    875 -49 27023245163102272;8444836232843 -50 27023245163102216;2505366984645 -51 2702324516\
    3102209;707178670581 -48 27023245161005120;-5243609890341 -50 27023245161005064;-748851077\
    877 -50 27023245161005057;-1165083410211 -51 27023245104382016;-8172986061253 -51 27023245\
    104381960;69445366637 -44 27023245104381953;33080586137 -45 27023245100187712;552208384466\
    3 -50 27023245100187656;-1969990291313 -50 27023245100187649;7971115326617 -50 27023245095\
    993856;3340244950977 -51 27023245095993408;-11059640934343 -51 27023245095993352;-17697712\
    79541 -51 27023245095993345;-1853707418147 -49 27023245093896256;200234501715 -47 27023245\
    093896200;-8047800214341 -51 27023245093896193;-11757983075985 -51 27023245091799104;-1652\
    865389091 -51 27023245091799048;3973758332097 -51 27023245091799041;-213452750409 -47 2702\
    3244970164736;-1873496447923 -50 27023244970164232;-407186565633 -51 27023244970164225;260\
    1312260615 -49 27023244965970432;1548810157303 -49 27023244965969984;-1201773505809 -49 27\
    023244965969928;3130383095169 -48 27023244965969921;958777713761 -51 27023244963873280;-70\
    41682381307 -51 27023244963872832;10472708286967 -51 27023244963872776;-11089207832163 -5\
    1 27023244963872769;4944173209019 -50 27023244961776128;-1806310572907 -49 270232449617756\
    24;-9898407151161 -50 27023244961775617;1481479109853 -51 27023244959678976;4122589770527 \
    -51 27023244959678528;6459617136017 -51 27023244959678472;-6591484220361 -50 2702324495967\
    8465;5431134244547 -50 27023244957581824;7544799742619 -51 27023244957581376;489317371839\
    1 -51 27023244957581320;-2215137466685 -50 27023244957581313;5087123921065 -51 27023244955\
    484224;4188492099997 -51 27023244955484168;-7743423812385 -50 27023244955484161;6423797187\
    791 -51 27023244953387520;1806951707701 -51 27023244953387016;11502183559525 -51 270232449\
    53387009;-2711330590161 -50 27023244903055424;5851915734615 -51 27023244903055368;46305880\
    06855 -50 27023244903055361;-6842219190955 -51 27023244898861120;-22859683245043 -51 27023\
    244898861064;12656647394237 -50 27023244898861057;-7311868045935 -51 27023244894667264;373\
    5268918131 -49 27023244894666816;3014305578995 -49 27023244894666760;-15067899244151 -50 2\
    7023244894666753;-6730472008679 -51 27023244892569664;8219863222311 -50 27023244892569608;\
    2201932314423 -49 27023244892569601;-21744722354927 -51 27023244890472512;-758614665905 -4\
    9 27023244890472456;23025585618429 -51 27023244890472449;-18421537876339 -51 2702324488627\
    8656;854494026235 -47 27023244886278208;1925660830173 -48 27023244886278152;-536206805204\
    3 -50 27023244886278145;2405372377063 -50 27023244884181056;-3394606234441 -51 27023244884\
    181000;-1525304309955 -50 27023244884180993;-6883121295407 -50 27023236782883328;-17180077\
    422111 -51 27023236782882824;-35332369306905 -51 27023236782882817;-8892138957135 -51 2702\
    3236778689024;498150508923 -50 27023236778688520;-1460793998079 -48 27023236778688513;-769\
    6312570769 -51 27023236711580160;-4228989023797 -51 27023236711579656;-465189089377 -47 27\
    023236711579649;-2687765196613 -49 27023236648665600;2916336172933 -49 27023236648665096;2\
    2343522065429 -51 27023236648665089;1174517948929 -48 27023236644471296;7651958907341 -51 \
    27023236644470792;694217377945 -49 27023236644470785;-3051403270753 -50 27023236642374144;\
    -3060849716615 -51 27023236642373640;-8471362274967 -51 27023236642373633;11526678599315 -\
    51 27023236640276992;9451146930327 -51 27023236640276488;1348868496539 -48 270232366402764\
    81;1010708558145 -51 27023236581556736;701756951767 -51 27023236581556232;-229419050503 -4\
    8 27023236581556225;-12887313018961 -51 27023236577362432;-2380394018679 -49 2702323657736\
    1928;-7179908980091 -50 27023236577361921;-3107040376105 -50 27023236575265280;30592248872\
    69 -51 27023236575264776;-6152255326645 -51 27023236575264769;837086275731 -47 27023236573\
    168128;2748382968703 -51 27023236573167624;15017476876567 -51 27023236573167617;-659238543\
    8449 -51 27023236571070976;5220044142237 -51 27023236571070472;22520934064447 -51 27023236\
    571070465;6722829696501 -51 27023236514447872;-1812338554261 -49 27023236514447368;3512010\
    3345479 -51 27023236514447361;-3929012615813 -49 27023236510253568;547392035751 -51 270232\
    36510253064;-7467892626945 -51 27023236510253057;-3590040036161 -51 27023236508156416;-326\
    784178891 -49 27023236508155912;-2352098772117 -51 27023236508155905;-2100466041803 -49 27\
    023236506059264;4879622756643 -51 27023236506058760;13679612668133 -50 27023236506058753;-\
    6780046310245 -50 27023236503962112;-1835336262967 -51 27023236503961608;-2507748348833 -4\
    8 27023236503961601;1469330202281 -51 27023236501864960;14254508927413 -51 270232365018644\
    49;-8137953184967 -51 27023236380230144;4397087217111 -49 27023236380229640;-625918887030\
    3 -51 27023236380229633;1322356951913 -47 27023236376035840;508621398651 -50 2702323637603\
    5336;-2466348114543 -51 27023236376035329;-1674070536861 -49 27023236373938688;-3529343272\
    13 -50 27023236373938184;3745128721339 -51 27023236373938177;138492158109 -48 270232363718\
    41536;1049130364891 -50 27023236371841032;-559239883829 -51 27023236371841025;-97821990208\
    33 -51 27023236369744384;-4583819050247 -51 27023236369743880;-35235839963221 -51 27023236\
    369743873;-2030835578895 -51 27023236367647232;-5204792657477 -50 27023236367646721;781307\
    3094411 -51 27023236363452928;-394968278057 -51 27023236363452417;841078206851 -51 2702323\
    6313121280;6071443228433 -51 27023236313120776;-508496981545 -46 27023236313120769;3987617\
    07667 -47 27023236308926976;-1304407442289 -51 27023236308926472;839109116837 -51 27023236\
    308926465;2137548423859 -51 27023236306829824;-3848855069599 -51 27023236306829320;5188963\
    104011 -51 27023236306829313;-1202916248297 -49 27023236304732672;988748386395 -49 2702323\
    6304732168;146024350895 -46 27023236304732161;-9595794760235 -51 27023236302635520;9983389\
    966145 -51 27023236302635016;-7680069295853 -51 27023236302635009;3075014539911 -51 270232\
    36300538368;2247083458175 -50 27023236300537857;2867162677685 -51 27023236296344064;327525\
    3394531 -50 27023236296343553;1201532708637 -49 27023236294246912;-4947705465705 -51 27023\
    236294246401;956928644715 -49 27023107933864448;-13947478762093 -51 27023107933863937;-721\
    39568233 -45 27023107929670144;-3052819047535 -51 27023107929669633;-3279244625015 -50 270\
    23107795456000;-6699242037487 -50 27023107795452416;-4287439470651 -48 27023107795451905;1\
    10402452091 -46 27023107791258112;1206138440123 -50 27023107791257601;-5265719829 -51 2702\
    3107728347136;585674242221 -51 27023107728343552;3857952136847 -49 27023107728343041;65896\
    29264627 -51 27023107724149248;-6069873067899 -51 27023107724148737;388141425583 -49 27023\
    107722052096;807902282237 -48 27023107722051585;-7660219537373 -50 27023107598323712;-1719\
    7833972461 -50 27023107598319617;6938391453011 -50 27023107594129408;-993221413271 -50 270\
    23107594125824;3258915309445 -49 27023107594125313;-5059629999873 -50 27023107589935104;-2\
    5174454667 -42 27023107589931520;27909448995939 -51 27023107589931009;9799969934357 -51 27\
    023107587837952;-1330239487207 -50 27023107587834368;27126832748893 -51 27023107587833857;\
    -7179301338317 -50 27023107585737216;-1247524397467 -49 27023107585736705;3455662974301 -5\
    1 27023107583643648;97037578075 -44 27023107583639553;-7809593417377 -51 27023107464105984\
    \x3b-5915119336469 -51 27023107464102400;-3934354690697 -50 27023107464101889;257042201961\
    5 -51 27023107459911680;-1174966843195 -50 27023107459908096;43705586125 -50 2702310745990\
    7585;-556391481907 -48 27023107455717376;4051566560519 -50 27023107455713792;-970198654649\
    9 -51 27023107455713281;-967151850755 -51 27023107453620224;12079776148933 -51 27023107453\
    616640;-3960961793483 -51 27023107453616129;-2927667023985 -50 27023107451523072;-11765595\
    29107 -51 27023107451519488;14193559155773 -51 27023107451518977;3836187017135 -51 2702310\
    7449425920;9436738862043 -51 27023107449422336;-735664594401 -51 27023107449421825;6008560\
    029929 -51 27023107447325184;-3852543377287 -50 27023107447324673;1340777865101 -49 270231\
    07445231616;-2463817141905 -51 27023107445228032;-11823151614295 -51 27023107445227521;593\
    945053019 -50 27023090888216576;8978416619839 -50 27023090888212481;-20261615345847 -51 27\
    023090753998848;-7257224964221 -49 27023090753994753;7496550158615 -51 27023090619781120;-\
    11772237289845 -50 27023090619777025;-7460598553653 -51 27023090615586816;16275197400839 -\
    50 27023090615582721;-2696172535775 -50 27023090611392512;-358229402089 -49 27023090611388\
    417;-42226825565929 -51 27023090552672256;-7830787250445 -49 27023090552668161;-9934842236\
    29 -48 27023090548477952;21656031149327 -51 27023090548473857;-21784184533301 -51 27023090\
    544283648;53021499096961 -51 27023090544279553;-121639542261 -50 27023090542186496;2666352\
    910279 -50 27023090542182401;-9040045112631 -51 27023090418454528;2242006146741 -49 270230\
    90418450433;-6305197419543 -50 27023090414260224;-5712299941779 -51 27023090414256129;-155\
    64347866323 -51 27023090410065920;-4665781754789 -51 27023090410061825;4041512030207 -49 2\
    7023090407968768;17917536016303 -50 27023090407964673;-2842832573659 -51 27023090403774464\
    \x3b14640761100709 -51 27023090403770369;9280867892745 -51 27023090351345664;-384412827027\
    3 -51 27023090351341569;-648141439431 -48 27023090347151360;-446458550421 -48 270230903471\
    47265;-2943203499095 -49 27023090342957056;-14224963718613 -51 27023090342952961;-28848218\
    79097 -50 27023090340859904;-4109829874937 -51 27023090340855809;14609197280133 -50 270230\
    90336665600;102164253603 -51 27023090336661505;-4457070793817 -51 27023090334568448;919169\
    383469 -51 27023090334564353;-1889368571693 -51 27023090284236800;2240000386153 -51 270230\
    90284232705;-2967605835469 -50 27023090280042496;-28674256227613 -51 27023090280038401;306\
    6281694453 -49 27023090275848192;-13057208528745 -51 27023090275844097;-1442495064919 -49 \
    27023090273751040;-4810908347613 -48 27023090273746945;671831416917 -50 27023090269556736;\
    15972934938989 -51 27023090269552641;19361053229131 -51 27023090267459584;642622061617 -5\
    0 27023090267455489;-3477552007255 -51 27023090265362432;-4417193757279 -49 27023090265358\
    337;-6176280203291 -51 22518133707243536;-1016648589975 -48 22518133707243529;325154849653\
    03 -52 22518133705146496;-886482701069 -51 22518133705146433;35065709475411 -52 2251813370\
    5146384;5928535775231 -51 22518133705146377;-1255576840315 -50 22518133638037632;-36575914\
    09389 -50 22518133638037569;-1475578627575 -50 22518133638037520;635531943923 -51 22518133\
    638037513;20362923179295 -52 22518133635940368;1082200424363 -49 22518133635940361;4809872\
    317177 -50 22518133505917056;8289580913341 -50 22518133505916993;-3243510361443 -49 225181\
    33505916944;1038516778491 -50 22518133505916937;745568614823 -51 22518133503819904;-257275\
    1695395 -50 22518133503819841;10295242233787 -51 22518133503819792;-28226415225181 -51 225\
    18133503819785;1380560041053 -50 22518133501722752;3340333908209 -51 22518133501722689;188\
    6886622285 -50 22518133501722640;7961759855539 -51 22518133501722633;993845356371 -50 2251\
    8133499625488;17198924587227 -51 22518133499625481;11249147995077 -51 22518133497528448;-7\
    766238101949 -51 22518133497528385;37631954894897 -52 22518133497528336;6978727369671 -51 \
    22518133497528329;-5367207197465 -50 22518133436711040;2594276506555 -50 22518133436710977\
    \x3b-1040315428063 -50 22518133436710928;20716745204269 -51 22518133436710921;655798657859\
    7 -51 22518133434613776;1263987599337 -51 22518133434613769;628642493371 -51 2251813343041\
    9584;-1491869880663 -49 22518133430419521;-8758799697545 -51 22518133430419472;-3557854534\
    809 -49 22518133430419465;30596302518099 -52 22518133428322320;-6554232815373 -51 22518133\
    428322313"
theorem prefixPageLength : rows.length = 428 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 6724).take 418) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice013.rows.drop 68).take
        418 := by
  have h := PrefixCheck326337.one 68 418 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice013.prefixPageLength (by
      decide)
  exact PrefixCheck326337.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 5796).take 75) =
      (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice011.rows.drop
        164).take 75 := by
  have h := PrefixCheck326337.one 164 75 (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice011.prefixPageLength (by
      decide)
  exact PrefixCheck326337.finish h

theorem checked : ReplayPlan326337.merge 493
    (certificateNumeral% "144838832201737129913346993649832987435132366591857601732499515910769\
    4961195476516703295984444824306417361294167420551101215605594488572740031300886328680263\
    42725758219494133289923433021308928")
    ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 6724).take 418)
      ((EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 5796).take 75)
      = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice017
end
end
end

/- ENReplay.Coefficients.Block332UpperMerge05Part0000 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.source ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (278, 291,
    (certificateNumeral% "756335911294445324095534062739689804808210506283226219927402657610098\
    0244795545964634710630812906515360264353220685091128997363599838467364941899962681927593\
    6026384467877114399454786004447722363158240119789560361459031927162849816512129286284312\
    6806558478485312440700670414509397")
    ), (417, 168,
    (certificateNumeral% "529926175505308649864072782495967840226196071450989717740232260974794\
    4178601329681834716406923166364778509504956274630781142315968666491683699145950463727338\
    38940283532571621844204787387838940226791634781435617488673972371198696226816")
    ), (392, 283,
    (certificateNumeral% "117034632080092915648303813388518170901145852524683272923793755980207\
    2104740078515988902625380606961950591145923873881038806029045191815296601905590832515562\
    0820324700198712137866109440548503573737403645922216903547660979226605772314187320011074\
    9853364511338603270022890008866418756347275452009137064733056")
    ), (247, 326,
    (certificateNumeral% "493532210127737978346818125553926644314095121252974229541148212894735\
    8720689563712432578474882592688983950469565909778429828371338332534307289050302036273371\
    79664065468057661935343825759781057575976400170429650623863759831040")
    ), (387, 227,
    (certificateNumeral% "115407701308356523681552877002626725355550286155036069834084730132012\
    9151019065312723566309140760060986421771355102575741274033255284952614332953666832781751\
    3445251999612099756326730915945404525123648098401014450351575513224150117703861894737233\
    128825057486045315928868345173")
    ), (353, 159,
    (certificateNumeral% "219617241902190132445246143387871825309587869582809046784111497046357\
    1930044507080945456893096364912959732391875025552820760077269446154474119845488543301392\
    9927450127536386426972921515155538005414257908529014532710227463941022851316168162226885\
    1648395005984163636326972774909820307644378975627618350536021")
    ), (302, 210,
    (certificateNumeral% "147476016165183737613385936922031727630382965685266896767281378090019\
    4041792919697467910462754026487923381079304637118523611999652152422022814634445115660475\
    9837765504898397001793300634841166265240535012115757399020433575352988242056336346523536\
    467479654581568560180925166316588545722889334416129270284091712")
    ), (337, 198,
    (certificateNumeral% "351455158330790373650984113431291836809134354067524710031897044153934\
    7788142150170516627922955733207792163481142349038883936977697012266139291673916263670928\
    3566813089507722363714944102542797266804935514208892602986597632412831869255280953722408\
    13056246657611143224155855909772667836827783539101545851520320")
    ), (321, 191,
    (certificateNumeral% "219670031930158788660360041760160145158852434881433599468167067358914\
    7861939578958551796530697459508366545041642745297933520978870596939687949568739290401260\
    3171056502788591388285462936589397798536741288924515855992115252691178513658680402643219\
    6297672645385258646959903692487892312804149854561969062826004")
    ), (273, 269,
    (certificateNumeral% "144046336285893930510098167540838252549225358144876532456633608251366\
    9350313011639364133623398005896492311021267966433097950819842736350112824976415494400192\
    0886746509583718710013051245516518709401625520448654905824771501370178169876218448378642\
    491065745665584426026912536653647562603569788774037444625665")
    ), (342, 71,
    (certificateNumeral% "229422371990267604395617307002176278086685141640184337665231528471763\
    8107591664125455565922121070568164153509415854116339719360160432140111824950290530164859\
    1330965710106655061075662878367332439568614270951965376002369069454030248604712059160507\
    52"))]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice018.rows

theorem rowsMatch : ReplayPlan326337.slices schedule
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.rows
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.rows.drop 3649 =
    [] := List.drop_eq_nil_of_le (le_of_eq (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000Slice007.prefixPageLength))
  have rightEnd : EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows.drop 6489
    = [] := List.drop_eq_nil_of_le (le_of_eq (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001Slice012.prefixPageLength))
  simp only [schedule, ReplayPlan326337.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice000.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice001.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice002.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice003.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice004.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice005.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice006.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice007.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice008.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice009.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice010.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice011.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice012.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice013.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice014.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice015.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice016.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice017.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000Slice018.checked, leftEnd,
    rightEnd, List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.checked.append
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.checked).trans
    (ReplayPlan326337.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.rows
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.keysMatch).trans
    (ReplayPlan326337.sliceKeys _
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0000.rows
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0000
end

section
namespace EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.source ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(0, 512, 0), (36, 512,
    (certificateNumeral% "119846208990821060515274323508315971825729255129502892364173600684767\
    6237042833661686061555213305885634258238169638950375808268967666014349585344079655540997\
    2313878052895158308339479838299224442204441104402608450520414108042429918871845029557158\
    6133532148066545433223610989794507419935508500808088772930786645")
    ), (458, 512,
    (certificateNumeral% "116280216961326211504289449265070628691308730500615102160349950476399\
    7676192289198675105630342859348490300715080037471302698399901980575260363876723593042835\
    7333734547447579226316522293239645861171417359760050145322154496857703219026089194397945\
    4251864341255313916811311905501545224705982766500740754603420330")
    ), (413, 512,
    (certificateNumeral% "262748768734759063336612728856468490895831953551614355734977519141830\
    7405848569826804976254101658859596696201603639147093557087505039135952166669481001047531\
    7856145029696563032492697366825425594967314802198773668351109829112422707707963644724235\
    894962542264246227670329305248552327410453849077062562727945578")
    ), (409, 512,
    (certificateNumeral% "119846208990821057228676841861738184376135393329976679350493261738117\
    0587597834380547528534974848900758386288260080659390783711463723885838357908034935031824\
    4099129756381227160173157949942901603321168768465524357231395413700602987972836843779264\
    0941553492179380694695741442903101409632364803520718490806097322")
    ), (465, 512,
    (certificateNumeral% "119846208990821059686326227861869125055930338611874319107153709431913\
    4718529277468352368425314446776235978905218267990991570248277466409988284788918944950804\
    4751210481104408558420471595269432898325169539296234285940169810060919296261226618235888\
    7982401139076994074599935233900629463874602950830466043608738474")
    ), (339, 393,
    (certificateNumeral% "737512230935593221893327971766490413544630524175023926087195469378286\
    4932757355051886560166034877140215990100291399632619889818053034833298643767765757928966\
    4336401508770221216484480238155701396997155988810204262901839833153113030157849010306341\
    73410106051848512589434224788360918632629854922743872648275621")
    ), (489, 299,
    (certificateNumeral% "119835214976009120274579151544185926360897444608258898191370229237563\
    2799867336578551397281272588123758808871279816242471501612492873133406835630918943053683\
    5892607111023745349730214777687352492373402081727247117398773579091487981720463814812383\
    0388052847650343126089132534738999199360112420874939516248402432")
    ), (430, 351,
    (certificateNumeral% "271497415513759057296667081264310200699177099182514264556523088575561\
    4662692280989940702951063434343545552632613870253077759283985009842997713382237091750509\
    8969800353056765563950115551095021493606425280775883422167404100979960370901006470544259\
    410913882643011642736099326380098335647058010467494647006931114")
    ), (437, 268,
    (certificateNumeral% "119846165460613581866763469765572687041325710376170759185330147189868\
    6720448561008145507956448689821403644958911987680785152611534599723591098857423000495101\
    8258547159032454062395701636980389117400270959780412787574249969289189745931961899746241\
    3783030692741926132516232303816135216728298465766773592695334566")
    ), (462, 290,
    (certificateNumeral% "649592431677846237438512261320502058686130676942886904049290972286154\
    2918833956710318788764350686271230026532604340052279885729203244788396718645148723777021\
    6018860110602728679108091693875659842000701885430877486197120606854048041039281552395531\
    654394558170746383572389420168481508613794474")
    ), (505, 214,
    (certificateNumeral% "681246825654517695711464847543365781257940914559564693627455805779249\
    9380900367672374861172068741059791147039615940958349432742559248083226635216781895033658\
    3404025957472893327356070964253836214542644128926493342339716253054596863989234499057136\
    46237891843746326588813118042259361038297244631040")
    ), (470, 399,
    (certificateNumeral% "103870074092600224571866474753516871448283912665889779345859775437678\
    9381552446202445651860931631150184398850542906041092152238795897566392425965764559470358\
    0282732972251746144766445256923885414213871473526536508282251081956820940385895813436148\
    56896422830276041130855893629729999980641386496")
    ), (445, 199,
    (certificateNumeral% "227546209527621716657411914620826156682739709417088755096601167018071\
    9671612412967258430474184476461550636958373881208346943194728359620784063129978858302250\
    34479779088069669930970214310287785689678348193123299284533222525553547375019923876373")
    ), (417, 202,
    (certificateNumeral% "681246825338467533951300385258313346469546807833705658240775240193545\
    3629032505315806214550524103801938882026248295904568164908531727896543844938612183401335\
    5627519234351047763393243057286075096859269320230578589121257560854628183465478931926295\
    45325733223914805577419429836952493728874914381824")
    ), (464, 82,
    (certificateNumeral% "885013867425399279432724489677880464239373297970457245077198789848084\
    5449349419839473415087102380014125075769949884772167043006922631979613424798405058719568\
    2709984208386127815087445")
    ), (485, 27,
    (certificateNumeral% "634064160836962293368240521129630817385576067938557820450206503784108\
    2008311524491304273604812309642957264579694507109672263920456397888815748432878978307699\
    6274601437380451705887120456073844296353309683807201626932235530244713933561156511026375\
    9024822606030472402627018359816821205259780096")
    ), (418, 75,
    (certificateNumeral% "144838832201737129913346993649832987435132366591857601732499515910769\
    4961195476516703295984444824306417361294167420551101215605594488572740031300886328680263\
    42725758219494133289923433021308928"))]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice017.rows

theorem rowsMatch : ReplayPlan326337.slices schedule
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows.drop 7142 =
    [] := List.drop_eq_nil_of_le (le_of_eq (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002Slice013.prefixPageLength))
  have rightEnd : EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows.drop 5871
    = [] := List.drop_eq_nil_of_le (le_of_eq (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    (PrefixCheck326337.add (PrefixCheck326337.add (PrefixCheck326337.add
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003Slice011.prefixPageLength))
  simp only [schedule, ReplayPlan326337.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice000.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice001.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice002.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice003.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice004.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice005.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice006.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice007.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice008.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice009.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice010.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice011.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice012.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice013.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice014.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice015.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice016.checked,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001Slice017.checked, leftEnd,
    rightEnd, List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.checked.append
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.checked).trans
    (ReplayPlan326337.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.keysMatch).trans
    (ReplayPlan326337.sliceKeys _
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0002.rows
      EN.Certificate.ReplayResidualRows.Block332UpperMerge04Part0003.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block332UpperMerge05Part0001
end
end
