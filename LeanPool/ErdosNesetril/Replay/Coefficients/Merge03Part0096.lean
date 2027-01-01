/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.ReplayPlan000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource115
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.NoContribution
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource122
public import LeanPool.ErdosNesetril.Replay.Coefficients.BlockSource123Rows000Count008
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.BlockSource130
public import LeanPool.ErdosNesetril.Replay.Coefficients.BlockSource131Rows000Count008

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0768



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource115.source ++
    EN.Certificate.ReplayResidualRows.BlockSource116.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1876481346486392489101487229 -102 270226\
    95208058880;1876481346486392489101487229 -102 27022695205961728;-1876481346486392489101487229 \
    -102 27022693060575232;1876481346486392489101487229 -102 27022693058478080"

theorem rowsMatch : mergeCollected replayPatternDescending
    (EN.Certificate.ReplayResidualRows.BlockSource115.rows.length +
      EN.Certificate.ReplayResidualRows.BlockSource116.rows.length)
      EN.Certificate.ReplayResidualRows.BlockSource115.rows
      EN.Certificate.ReplayResidualRows.BlockSource116.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource115.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource116.checked).trans
    (replayCoefficientsEq_mergeCollected _ EN.Certificate.ReplayResidualRows.BlockSource115.rows
      EN.Certificate.ReplayResidualRows.BlockSource116.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource115.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource116.keysMatch).trans
    (replaySameKeys_mergeCollected _ EN.Certificate.ReplayResidualRows.BlockSource115.rows
      EN.Certificate.ReplayResidualRows.BlockSource116.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0768
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0769



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource117.source ++
    EN.Certificate.ReplayResidualRows.BlockSource118.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := []

theorem rowsMatch : mergeCollected replayPatternDescending
    (EN.Certificate.ReplayResidualRows.BlockSource117.rows.length +
      EN.Certificate.ReplayResidualRows.BlockSource118.rows.length)
      EN.Certificate.ReplayResidualRows.BlockSource117.rows
      EN.Certificate.ReplayResidualRows.BlockSource118.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource117.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource118.checked).trans
    (replayCoefficientsEq_mergeCollected _ EN.Certificate.ReplayResidualRows.BlockSource117.rows
      EN.Certificate.ReplayResidualRows.BlockSource118.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource117.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource118.keysMatch).trans
    (replaySameKeys_mergeCollected _ EN.Certificate.ReplayResidualRows.BlockSource117.rows
      EN.Certificate.ReplayResidualRows.BlockSource118.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0769
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0384



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0768.source ++
    EN.Certificate.ReplayResidualRows.Merge00Part0769.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1876481346486392489101487229 -102 270226\
    95208058880;1876481346486392489101487229 -102 27022695205961728;-1876481346486392489101487229 \
    -102 27022693060575232;1876481346486392489101487229 -102 27022693058478080"

theorem rowsMatch : mergeCollected replayPatternDescending
    (EN.Certificate.ReplayResidualRows.Merge00Part0768.rows.length +
      EN.Certificate.ReplayResidualRows.Merge00Part0769.rows.length)
      EN.Certificate.ReplayResidualRows.Merge00Part0768.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0769.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge00Part0768.checked.append
    EN.Certificate.ReplayResidualRows.Merge00Part0769.checked).trans
    (replayCoefficientsEq_mergeCollected _
      EN.Certificate.ReplayResidualRows.Merge00Part0768.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0769.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge00Part0768.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge00Part0769.keysMatch).trans
    (replaySameKeys_mergeCollected _ EN.Certificate.ReplayResidualRows.Merge00Part0768.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0769.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge01Part0384
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0770



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource119.source ++
    EN.Certificate.ReplayResidualRows.BlockSource120.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := []

theorem rowsMatch : mergeCollected replayPatternDescending
    (EN.Certificate.ReplayResidualRows.BlockSource119.rows.length +
      EN.Certificate.ReplayResidualRows.BlockSource120.rows.length)
      EN.Certificate.ReplayResidualRows.BlockSource119.rows
      EN.Certificate.ReplayResidualRows.BlockSource120.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource119.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource120.checked).trans
    (replayCoefficientsEq_mergeCollected _ EN.Certificate.ReplayResidualRows.BlockSource119.rows
      EN.Certificate.ReplayResidualRows.BlockSource120.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource119.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource120.keysMatch).trans
    (replaySameKeys_mergeCollected _ EN.Certificate.ReplayResidualRows.BlockSource119.rows
      EN.Certificate.ReplayResidualRows.BlockSource120.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0770
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0771



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource121.source ++
    EN.Certificate.ReplayResidualRows.BlockSource122.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1316676212789 -51 22518270944870408;-282\
    3363694889 -50 22518270944870401;1874907163389 -52 22518270942773312;13703667647151 -52 225182\
    70942773249;-1316676212789 -51 22518268797386760;-2823363694889 -50 22518268797386753;18749071\
    63389 -52 22518268795289664;13703667647151 -52 22518268795289601"

theorem rowsMatch : mergeCollected replayPatternDescending
    (EN.Certificate.ReplayResidualRows.BlockSource121.rows.length +
      EN.Certificate.ReplayResidualRows.BlockSource122.rows.length)
      EN.Certificate.ReplayResidualRows.BlockSource121.rows
      EN.Certificate.ReplayResidualRows.BlockSource122.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource121.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource122.checked).trans
    (replayCoefficientsEq_mergeCollected _ EN.Certificate.ReplayResidualRows.BlockSource121.rows
      EN.Certificate.ReplayResidualRows.BlockSource122.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource121.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource122.keysMatch).trans
    (replaySameKeys_mergeCollected _ EN.Certificate.ReplayResidualRows.BlockSource121.rows
      EN.Certificate.ReplayResidualRows.BlockSource122.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0771
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0385



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0770.source ++
    EN.Certificate.ReplayResidualRows.Merge00Part0771.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1316676212789 -51 22518270944870408;-282\
    3363694889 -50 22518270944870401;1874907163389 -52 22518270942773312;13703667647151 -52 225182\
    70942773249;-1316676212789 -51 22518268797386760;-2823363694889 -50 22518268797386753;18749071\
    63389 -52 22518268795289664;13703667647151 -52 22518268795289601"

theorem rowsMatch : mergeCollected replayPatternDescending
    (EN.Certificate.ReplayResidualRows.Merge00Part0770.rows.length +
      EN.Certificate.ReplayResidualRows.Merge00Part0771.rows.length)
      EN.Certificate.ReplayResidualRows.Merge00Part0770.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0771.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge00Part0770.checked.append
    EN.Certificate.ReplayResidualRows.Merge00Part0771.checked).trans
    (replayCoefficientsEq_mergeCollected _
      EN.Certificate.ReplayResidualRows.Merge00Part0770.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0771.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge00Part0770.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge00Part0771.keysMatch).trans
    (replaySameKeys_mergeCollected _ EN.Certificate.ReplayResidualRows.Merge00Part0770.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0771.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge01Part0385
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0192



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0384.source ++
    EN.Certificate.ReplayResidualRows.Merge01Part0385.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1876481346486392489101487229 -102 270226\
    95208058880;1876481346486392489101487229 -102 27022695205961728;-1876481346486392489101487229 \
    -102 27022693060575232;1876481346486392489101487229 -102 27022693058478080;-1316676212789 -51 \
    22518270944870408;-2823363694889 -50 22518270944870401;1874907163389 -52 22518270942773312;137\
    03667647151 -52 22518270942773249;-1316676212789 -51 22518268797386760;-2823363694889 -50 2251\
    8268797386753;1874907163389 -52 22518268795289664;13703667647151 -52 22518268795289601"

theorem rowsMatch : ReplayPlan000325.merge 12 0
    EN.Certificate.ReplayResidualRows.Merge01Part0384.rows
      EN.Certificate.ReplayResidualRows.Merge01Part0385.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge01Part0384.checked.append
    EN.Certificate.ReplayResidualRows.Merge01Part0385.checked).trans
    (ReplayPlan000325.coefficients EN.Certificate.ReplayResidualRows.Merge01Part0384.rows
      EN.Certificate.ReplayResidualRows.Merge01Part0385.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge01Part0384.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge01Part0385.keysMatch).trans
    (ReplayPlan000325.keys EN.Certificate.ReplayResidualRows.Merge01Part0384.rows
      EN.Certificate.ReplayResidualRows.Merge01Part0385.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge02Part0192
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0772



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource123Rows000Count008.source ++
    EN.Certificate.ReplayResidualRows.BlockSource123Rows008Count005.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "4892970441885 -52 27023795262849024;-\
    3971204838767 -50 27023794860195840;-5854051666257 -51 27023794858098688;37664022402769 -5\
    2 27023794856001536;1996436122789 -50 27023794725978112;-19221250306293 -51 27023794721783\
    808;-5890334418699 -50 27023794719686656;10528630495749 -50 27023794717589504;489297044188\
    5 -52 27023793115365376;-3971204838767 -50 27023792712712192;-5854051666257 -51 2702379271\
    0615040;37664022402769 -52 27023792708517888;1996436122789 -50 27023792578494464;-19221250\
    306293 -51 27023792574300160;-5890334418699 -50 27023792572203008;10528630495749 -50 27023\
    792570105856;-13505088016922851713 -76 27023657823895552;1852497155580619821 -77 270236576\
    89677824;25157678878265083605 -77 27023657555460096;43253302164319482417 -76 2702365742124\
    2368;913996276437077925 -69 27023657419145216;-214398397200922474995 -77 27023657417048064\
    \x3b-106091253895608438639 -77 27023657412853760;-41224591530630663519 -77 270236573541335\
    04;-46080250343491744653 -76 27023657349939200;134059498225958722599 -77 27023657345744896\
    \x3b-6923690385483992757 -75 27023657287024640;68662418518229207763 -77 27023657282830336;\
    -41642062984637806509 -77 27023657278636032;-13505088016922851713 -76 27023655676411904;18\
    52497155580619821 -77 27023655542194176;25157678878265083605 -77 27023655407976448;4325330\
    2164319482417 -76 27023655273758720;913996276437077925 -69 27023655271661568;-214398397200\
    922474995 -77 27023655269564416;-106091253895608438639 -77 27023655265370112;-412245915306\
    30663519 -77 27023655206649856;-46080250343491744653 -76 27023655202455552;134059498225958\
    722599 -77 27023655198261248;-6923690385483992757 -75 27023655139540992;686624185182292077\
    63 -77 27023655135346688;-41642062984637806509 -77 27023655131152384;-13331142532976482848\
    96316611 -103 27023653528928256;-551428765131994270510025673 -101 27023653126275072;-30181\
    95448456914136953126585 -102 27023653124177920;365837912333645327430870015 -99 27023653122\
    080768;-1372848163476819916420894815 -103 27023653059166208;60738912232727824568685303 -10\
    2 27023653054971904;505626531330979337098365 -99 27023653050777600;-1333114253297648284896\
    316611 -103 27023651381444608;-551428765131994270510025673 -101 27023650978791424;-3018195\
    448456914136953126585 -102 27023650976694272;365837912333645327430870015 -99 2702365097459\
    7120;-1372848163476819916420894815 -103 27023650911682560;60738912232727824568685303 -102 \
    27023650907488256;505626531330979337098365 -99 27023650903293952;1051216970399826353675827\
    2477 -104 27023649233960960;-2747846959901657236868688261 -103 27023648831307776;-17689350\
    59216083273003965567 -101 27023648829210624;19587012614051737369485421269 -104 27023648827\
    113472;-1519531013496512731635953487 -103 27023648697090048;-118739672603943222828805263 -\
    102 27023648692895744;1496100324356586052894970271 -103 27023648688701440;1051216970399826\
    3536758272477 -104 27023647086477312;-2747846959901657236868688261 -103 27023646683824128;\
    -1768935059216083273003965567 -101 27023646681726976;19587012614051737369485421269 -104 27\
    023646679629824;-1519531013496512731635953487 -103 27023646549606400;-11873967260394322282\
    8805263 -102 27023646545412096;1496100324356586052894970271 -103 27023646541217792"

theorem rowsMatch : ReplayPlan000325.merge 96 12895208742556043098543445
    EN.Certificate.ReplayResidualRows.BlockSource123Rows000Count008.rows
      EN.Certificate.ReplayResidualRows.BlockSource123Rows008Count005.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource123Rows000Count008.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource123Rows008Count005.checked).trans
    (ReplayPlan000325.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource123Rows000Count008.rows
      EN.Certificate.ReplayResidualRows.BlockSource123Rows008Count005.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource123Rows000Count008.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource123Rows008Count005.keysMatch).trans
    (ReplayPlan000325.keys EN.Certificate.ReplayResidualRows.BlockSource123Rows000Count008.rows
      EN.Certificate.ReplayResidualRows.BlockSource123Rows008Count005.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0772
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0773



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource124.source ++
    EN.Certificate.ReplayResidualRows.BlockSource125.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := []

theorem rowsMatch : mergeCollected replayPatternDescending
    (EN.Certificate.ReplayResidualRows.BlockSource124.rows.length +
      EN.Certificate.ReplayResidualRows.BlockSource125.rows.length)
      EN.Certificate.ReplayResidualRows.BlockSource124.rows
      EN.Certificate.ReplayResidualRows.BlockSource125.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource124.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource125.checked).trans
    (replayCoefficientsEq_mergeCollected _ EN.Certificate.ReplayResidualRows.BlockSource124.rows
      EN.Certificate.ReplayResidualRows.BlockSource125.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource124.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource125.keysMatch).trans
    (replaySameKeys_mergeCollected _ EN.Certificate.ReplayResidualRows.BlockSource124.rows
      EN.Certificate.ReplayResidualRows.BlockSource125.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0773
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0386



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0772.source ++
    EN.Certificate.ReplayResidualRows.Merge00Part0773.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "4892970441885 -52 27023795262849024;-\
    3971204838767 -50 27023794860195840;-5854051666257 -51 27023794858098688;37664022402769 -5\
    2 27023794856001536;1996436122789 -50 27023794725978112;-19221250306293 -51 27023794721783\
    808;-5890334418699 -50 27023794719686656;10528630495749 -50 27023794717589504;489297044188\
    5 -52 27023793115365376;-3971204838767 -50 27023792712712192;-5854051666257 -51 2702379271\
    0615040;37664022402769 -52 27023792708517888;1996436122789 -50 27023792578494464;-19221250\
    306293 -51 27023792574300160;-5890334418699 -50 27023792572203008;10528630495749 -50 27023\
    792570105856;-13505088016922851713 -76 27023657823895552;1852497155580619821 -77 270236576\
    89677824;25157678878265083605 -77 27023657555460096;43253302164319482417 -76 2702365742124\
    2368;913996276437077925 -69 27023657419145216;-214398397200922474995 -77 27023657417048064\
    \x3b-106091253895608438639 -77 27023657412853760;-41224591530630663519 -77 270236573541335\
    04;-46080250343491744653 -76 27023657349939200;134059498225958722599 -77 27023657345744896\
    \x3b-6923690385483992757 -75 27023657287024640;68662418518229207763 -77 27023657282830336;\
    -41642062984637806509 -77 27023657278636032;-13505088016922851713 -76 27023655676411904;18\
    52497155580619821 -77 27023655542194176;25157678878265083605 -77 27023655407976448;4325330\
    2164319482417 -76 27023655273758720;913996276437077925 -69 27023655271661568;-214398397200\
    922474995 -77 27023655269564416;-106091253895608438639 -77 27023655265370112;-412245915306\
    30663519 -77 27023655206649856;-46080250343491744653 -76 27023655202455552;134059498225958\
    722599 -77 27023655198261248;-6923690385483992757 -75 27023655139540992;686624185182292077\
    63 -77 27023655135346688;-41642062984637806509 -77 27023655131152384;-13331142532976482848\
    96316611 -103 27023653528928256;-551428765131994270510025673 -101 27023653126275072;-30181\
    95448456914136953126585 -102 27023653124177920;365837912333645327430870015 -99 27023653122\
    080768;-1372848163476819916420894815 -103 27023653059166208;60738912232727824568685303 -10\
    2 27023653054971904;505626531330979337098365 -99 27023653050777600;-1333114253297648284896\
    316611 -103 27023651381444608;-551428765131994270510025673 -101 27023650978791424;-3018195\
    448456914136953126585 -102 27023650976694272;365837912333645327430870015 -99 2702365097459\
    7120;-1372848163476819916420894815 -103 27023650911682560;60738912232727824568685303 -102 \
    27023650907488256;505626531330979337098365 -99 27023650903293952;1051216970399826353675827\
    2477 -104 27023649233960960;-2747846959901657236868688261 -103 27023648831307776;-17689350\
    59216083273003965567 -101 27023648829210624;19587012614051737369485421269 -104 27023648827\
    113472;-1519531013496512731635953487 -103 27023648697090048;-118739672603943222828805263 -\
    102 27023648692895744;1496100324356586052894970271 -103 27023648688701440;1051216970399826\
    3536758272477 -104 27023647086477312;-2747846959901657236868688261 -103 27023646683824128;\
    -1768935059216083273003965567 -101 27023646681726976;19587012614051737369485421269 -104 27\
    023646679629824;-1519531013496512731635953487 -103 27023646549606400;-11873967260394322282\
    8805263 -102 27023646545412096;1496100324356586052894970271 -103 27023646541217792"

theorem rowsMatch : mergeCollected replayPatternDescending
    (EN.Certificate.ReplayResidualRows.Merge00Part0772.rows.length +
      EN.Certificate.ReplayResidualRows.Merge00Part0773.rows.length)
      EN.Certificate.ReplayResidualRows.Merge00Part0772.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0773.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge00Part0772.checked.append
    EN.Certificate.ReplayResidualRows.Merge00Part0773.checked).trans
    (replayCoefficientsEq_mergeCollected _
      EN.Certificate.ReplayResidualRows.Merge00Part0772.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0773.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge00Part0772.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge00Part0773.keysMatch).trans
    (replaySameKeys_mergeCollected _ EN.Certificate.ReplayResidualRows.Merge00Part0772.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0773.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge01Part0386
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0774



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource126.source ++
    EN.Certificate.ReplayResidualRows.BlockSource127.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := []

theorem rowsMatch : mergeCollected replayPatternDescending
    (EN.Certificate.ReplayResidualRows.BlockSource126.rows.length +
      EN.Certificate.ReplayResidualRows.BlockSource127.rows.length)
      EN.Certificate.ReplayResidualRows.BlockSource126.rows
      EN.Certificate.ReplayResidualRows.BlockSource127.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource126.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource127.checked).trans
    (replayCoefficientsEq_mergeCollected _ EN.Certificate.ReplayResidualRows.BlockSource126.rows
      EN.Certificate.ReplayResidualRows.BlockSource127.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource126.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource127.keysMatch).trans
    (replaySameKeys_mergeCollected _ EN.Certificate.ReplayResidualRows.BlockSource126.rows
      EN.Certificate.ReplayResidualRows.BlockSource127.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0774
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0775



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource128.source ++
    EN.Certificate.ReplayResidualRows.BlockSource129.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := []

theorem rowsMatch : mergeCollected replayPatternDescending
    (EN.Certificate.ReplayResidualRows.BlockSource128.rows.length +
      EN.Certificate.ReplayResidualRows.BlockSource129.rows.length)
      EN.Certificate.ReplayResidualRows.BlockSource128.rows
      EN.Certificate.ReplayResidualRows.BlockSource129.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource128.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource129.checked).trans
    (replayCoefficientsEq_mergeCollected _ EN.Certificate.ReplayResidualRows.BlockSource128.rows
      EN.Certificate.ReplayResidualRows.BlockSource129.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource128.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource129.keysMatch).trans
    (replaySameKeys_mergeCollected _ EN.Certificate.ReplayResidualRows.BlockSource128.rows
      EN.Certificate.ReplayResidualRows.BlockSource129.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0775
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0387



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0774.source ++
    EN.Certificate.ReplayResidualRows.Merge00Part0775.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := []

theorem rowsMatch : mergeCollected replayPatternDescending
    (EN.Certificate.ReplayResidualRows.Merge00Part0774.rows.length +
      EN.Certificate.ReplayResidualRows.Merge00Part0775.rows.length)
      EN.Certificate.ReplayResidualRows.Merge00Part0774.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0775.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge00Part0774.checked.append
    EN.Certificate.ReplayResidualRows.Merge00Part0775.checked).trans
    (replayCoefficientsEq_mergeCollected _
      EN.Certificate.ReplayResidualRows.Merge00Part0774.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0775.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge00Part0774.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge00Part0775.keysMatch).trans
    (replaySameKeys_mergeCollected _ EN.Certificate.ReplayResidualRows.Merge00Part0774.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0775.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge01Part0387
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0193



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0386.source ++
    EN.Certificate.ReplayResidualRows.Merge01Part0387.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "4892970441885 -52 27023795262849024;-\
    3971204838767 -50 27023794860195840;-5854051666257 -51 27023794858098688;37664022402769 -5\
    2 27023794856001536;1996436122789 -50 27023794725978112;-19221250306293 -51 27023794721783\
    808;-5890334418699 -50 27023794719686656;10528630495749 -50 27023794717589504;489297044188\
    5 -52 27023793115365376;-3971204838767 -50 27023792712712192;-5854051666257 -51 2702379271\
    0615040;37664022402769 -52 27023792708517888;1996436122789 -50 27023792578494464;-19221250\
    306293 -51 27023792574300160;-5890334418699 -50 27023792572203008;10528630495749 -50 27023\
    792570105856;-13505088016922851713 -76 27023657823895552;1852497155580619821 -77 270236576\
    89677824;25157678878265083605 -77 27023657555460096;43253302164319482417 -76 2702365742124\
    2368;913996276437077925 -69 27023657419145216;-214398397200922474995 -77 27023657417048064\
    \x3b-106091253895608438639 -77 27023657412853760;-41224591530630663519 -77 270236573541335\
    04;-46080250343491744653 -76 27023657349939200;134059498225958722599 -77 27023657345744896\
    \x3b-6923690385483992757 -75 27023657287024640;68662418518229207763 -77 27023657282830336;\
    -41642062984637806509 -77 27023657278636032;-13505088016922851713 -76 27023655676411904;18\
    52497155580619821 -77 27023655542194176;25157678878265083605 -77 27023655407976448;4325330\
    2164319482417 -76 27023655273758720;913996276437077925 -69 27023655271661568;-214398397200\
    922474995 -77 27023655269564416;-106091253895608438639 -77 27023655265370112;-412245915306\
    30663519 -77 27023655206649856;-46080250343491744653 -76 27023655202455552;134059498225958\
    722599 -77 27023655198261248;-6923690385483992757 -75 27023655139540992;686624185182292077\
    63 -77 27023655135346688;-41642062984637806509 -77 27023655131152384;-13331142532976482848\
    96316611 -103 27023653528928256;-551428765131994270510025673 -101 27023653126275072;-30181\
    95448456914136953126585 -102 27023653124177920;365837912333645327430870015 -99 27023653122\
    080768;-1372848163476819916420894815 -103 27023653059166208;60738912232727824568685303 -10\
    2 27023653054971904;505626531330979337098365 -99 27023653050777600;-1333114253297648284896\
    316611 -103 27023651381444608;-551428765131994270510025673 -101 27023650978791424;-3018195\
    448456914136953126585 -102 27023650976694272;365837912333645327430870015 -99 2702365097459\
    7120;-1372848163476819916420894815 -103 27023650911682560;60738912232727824568685303 -102 \
    27023650907488256;505626531330979337098365 -99 27023650903293952;1051216970399826353675827\
    2477 -104 27023649233960960;-2747846959901657236868688261 -103 27023648831307776;-17689350\
    59216083273003965567 -101 27023648829210624;19587012614051737369485421269 -104 27023648827\
    113472;-1519531013496512731635953487 -103 27023648697090048;-118739672603943222828805263 -\
    102 27023648692895744;1496100324356586052894970271 -103 27023648688701440;1051216970399826\
    3536758272477 -104 27023647086477312;-2747846959901657236868688261 -103 27023646683824128;\
    -1768935059216083273003965567 -101 27023646681726976;19587012614051737369485421269 -104 27\
    023646679629824;-1519531013496512731635953487 -103 27023646549606400;-11873967260394322282\
    8805263 -102 27023646545412096;1496100324356586052894970271 -103 27023646541217792"

theorem rowsMatch : mergeCollected replayPatternDescending
    (EN.Certificate.ReplayResidualRows.Merge01Part0386.rows.length +
      EN.Certificate.ReplayResidualRows.Merge01Part0387.rows.length)
      EN.Certificate.ReplayResidualRows.Merge01Part0386.rows
      EN.Certificate.ReplayResidualRows.Merge01Part0387.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge01Part0386.checked.append
    EN.Certificate.ReplayResidualRows.Merge01Part0387.checked).trans
    (replayCoefficientsEq_mergeCollected _
      EN.Certificate.ReplayResidualRows.Merge01Part0386.rows
      EN.Certificate.ReplayResidualRows.Merge01Part0387.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge01Part0386.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge01Part0387.keysMatch).trans
    (replaySameKeys_mergeCollected _ EN.Certificate.ReplayResidualRows.Merge01Part0386.rows
      EN.Certificate.ReplayResidualRows.Merge01Part0387.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge02Part0193
end

section
namespace EN.Certificate.ReplayResidualRows.Merge03Part0096



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge02Part0192.source ++
    EN.Certificate.ReplayResidualRows.Merge02Part0193.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "4892970441885 -52 27023795262849024;-\
    3971204838767 -50 27023794860195840;-5854051666257 -51 27023794858098688;37664022402769 -5\
    2 27023794856001536;1996436122789 -50 27023794725978112;-19221250306293 -51 27023794721783\
    808;-5890334418699 -50 27023794719686656;10528630495749 -50 27023794717589504;489297044188\
    5 -52 27023793115365376;-3971204838767 -50 27023792712712192;-5854051666257 -51 2702379271\
    0615040;37664022402769 -52 27023792708517888;1996436122789 -50 27023792578494464;-19221250\
    306293 -51 27023792574300160;-5890334418699 -50 27023792572203008;10528630495749 -50 27023\
    792570105856;-13505088016922851713 -76 27023657823895552;1852497155580619821 -77 270236576\
    89677824;25157678878265083605 -77 27023657555460096;43253302164319482417 -76 2702365742124\
    2368;913996276437077925 -69 27023657419145216;-214398397200922474995 -77 27023657417048064\
    \x3b-106091253895608438639 -77 27023657412853760;-41224591530630663519 -77 270236573541335\
    04;-46080250343491744653 -76 27023657349939200;134059498225958722599 -77 27023657345744896\
    \x3b-6923690385483992757 -75 27023657287024640;68662418518229207763 -77 27023657282830336;\
    -41642062984637806509 -77 27023657278636032;-13505088016922851713 -76 27023655676411904;18\
    52497155580619821 -77 27023655542194176;25157678878265083605 -77 27023655407976448;4325330\
    2164319482417 -76 27023655273758720;913996276437077925 -69 27023655271661568;-214398397200\
    922474995 -77 27023655269564416;-106091253895608438639 -77 27023655265370112;-412245915306\
    30663519 -77 27023655206649856;-46080250343491744653 -76 27023655202455552;134059498225958\
    722599 -77 27023655198261248;-6923690385483992757 -75 27023655139540992;686624185182292077\
    63 -77 27023655135346688;-41642062984637806509 -77 27023655131152384;-13331142532976482848\
    96316611 -103 27023653528928256;-551428765131994270510025673 -101 27023653126275072;-30181\
    95448456914136953126585 -102 27023653124177920;365837912333645327430870015 -99 27023653122\
    080768;-1372848163476819916420894815 -103 27023653059166208;60738912232727824568685303 -10\
    2 27023653054971904;505626531330979337098365 -99 27023653050777600;-1333114253297648284896\
    316611 -103 27023651381444608;-551428765131994270510025673 -101 27023650978791424;-3018195\
    448456914136953126585 -102 27023650976694272;365837912333645327430870015 -99 2702365097459\
    7120;-1372848163476819916420894815 -103 27023650911682560;60738912232727824568685303 -102 \
    27023650907488256;505626531330979337098365 -99 27023650903293952;1051216970399826353675827\
    2477 -104 27023649233960960;-2747846959901657236868688261 -103 27023648831307776;-17689350\
    59216083273003965567 -101 27023648829210624;19587012614051737369485421269 -104 27023648827\
    113472;-1519531013496512731635953487 -103 27023648697090048;-118739672603943222828805263 -\
    102 27023648692895744;1496100324356586052894970271 -103 27023648688701440;1051216970399826\
    3536758272477 -104 27023647086477312;-2747846959901657236868688261 -103 27023646683824128;\
    -1768935059216083273003965567 -101 27023646681726976;19587012614051737369485421269 -104 27\
    023646679629824;-1519531013496512731635953487 -103 27023646549606400;-11873967260394322282\
    8805263 -102 27023646545412096;1496100324356586052894970271 -103 27023646541217792;-187648\
    1346486392489101487229 -102 27022695208058880;1876481346486392489101487229 -102 2702269520\
    5961728;-1876481346486392489101487229 -102 27022693060575232;1876481346486392489101487229 \
    -102 27022693058478080;-1316676212789 -51 22518270944870408;-2823363694889 -50 22518270944\
    870401;1874907163389 -52 22518270942773312;13703667647151 -52 22518270942773249;-131667621\
    2789 -51 22518268797386760;-2823363694889 -50 22518268797386753;1874907163389 -52 22518268\
    795289664;13703667647151 -52 22518268795289601"

theorem rowsMatch : ReplayPlan000325.merge 82 464598858302721315448660797346840864707925
    EN.Certificate.ReplayResidualRows.Merge02Part0192.rows
      EN.Certificate.ReplayResidualRows.Merge02Part0193.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge02Part0192.checked.append
    EN.Certificate.ReplayResidualRows.Merge02Part0193.checked).trans
    (ReplayPlan000325.coefficients EN.Certificate.ReplayResidualRows.Merge02Part0192.rows
      EN.Certificate.ReplayResidualRows.Merge02Part0193.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge02Part0192.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge02Part0193.keysMatch).trans
    (ReplayPlan000325.keys EN.Certificate.ReplayResidualRows.Merge02Part0192.rows
      EN.Certificate.ReplayResidualRows.Merge02Part0193.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge03Part0096
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0776



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource130.source ++
    EN.Certificate.ReplayResidualRows.BlockSource131Rows000Count008.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-2409820522496813517 -76 2702365782389555\
    2;6078404710000077819 -76 27023657689677824;-1834292093751632151 -75 27023657555460096;3119236\
    909125316707 -75 27023657421242368;-29358323808743862933 -77 27023657419145216;142714658735194\
    922103 -78 27023657417048064;-108951906390709729893 -78 27023657412853760;3747792694458518460\
    3 -78 27023657354133504;-158377159043821991637 -78 27023657349939200;118346035654187620461 -7\
    8 27023657345744896;-57965487638844013683 -78 27023657287024640;14616260892904590465 -77 27023\
    657282830336;15643081149042009663 -77 27023657278636032;-2409820522496813517 -76 2702365567641\
    1904;6078404710000077819 -76 27023655542194176;-1834292093751632151 -75 27023655407976448;3119\
    236909125316707 -75 27023655273758720;-29358323808743862933 -77 27023655271661568;142714658735\
    194922103 -78 27023655269564416;-108951906390709729893 -78 27023655265370112;37477926944585184\
    603 -78 27023655206649856;-158377159043821991637 -78 27023655202455552;118346035654187620461 -\
    78 27023655198261248;-57965487638844013683 -78 27023655139540992;14616260892904590465 -77 2702\
    3655135346688;15643081149042009663 -77 27023655131152384;-1651339793077669396424632455 -103 27\
    023653528928256;-13091854551025021537398633 -96 27023653126275072;-86372186294669373415713860\
    1 -101 27023653124177920;3087193088338709513203951911 -103 27023653122080768;-1298344661436863\
    710676993805 -103 27023653059166208;-25678730323458597540796641 -102 27023653054971904;2909904\
    8890847702956565103 -102 27023653050777600;-1651339793077669396424632455 -103 2702365138144460\
    8;-13091854551025021537398633 -96 27023650978791424;-863721862946693734157138601 -101 27023650\
    976694272;3087193088338709513203951911 -103 27023650974597120;-1298344661436863710676993805 -1\
    03 27023650911682560;-25678730323458597540796641 -102 27023650907488256;2909904889084770295656\
    5103 -102 27023650903293952;5413209007568179652041546521 -103 27023649233960960;-1033647991987\
    32584002124271 -98 27023648831307776;-134450321731403629091899941 -98 27023648829210624;460462\
    540252276965901153383 -99 27023648827113472;-1241962810653511355701832631 -103 270236486970900\
    48;-89950888207334290042378017 -101 27023648692895744;1417536145001619304901835687 -103 270236\
    48688701440;5413209007568179652041546521 -103 27023647086477312;-103364799198732584002124271 -\
    98 27023646683824128;-134450321731403629091899941 -98 27023646681726976;4604625402522769659011\
    53383 -99 27023646679629824;-1241962810653511355701832631 -103 27023646549606400;-899508882073\
    34290042378017 -101 27023646545412096;1417536145001619304901835687 -103 27023646541217792;-520\
    837477799 -49 22518270944870408;-226056242985 -49 22518270944870401;1294069867111 -51 22518270\
    942773312;5039317324203 -52 22518270942773249;-520837477799 -49 22518268797386760;-22605624298\
    5 -49 22518268797386753;1294069867111 -51 22518268795289664;5039317324203 -52 2251826879528960\
    1"

theorem rowsMatch : ReplayPlan000325.merge 62 108172851219475575594385340192085
    EN.Certificate.ReplayResidualRows.BlockSource130.rows
      EN.Certificate.ReplayResidualRows.BlockSource131Rows000Count008.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource130.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource131Rows000Count008.checked).trans
    (ReplayPlan000325.coefficients EN.Certificate.ReplayResidualRows.BlockSource130.rows
      EN.Certificate.ReplayResidualRows.BlockSource131Rows000Count008.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource130.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource131Rows000Count008.keysMatch).trans
    (ReplayPlan000325.keys EN.Certificate.ReplayResidualRows.BlockSource130.rows
      EN.Certificate.ReplayResidualRows.BlockSource131Rows000Count008.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0776
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0777



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource131Rows008Count005.source ++
    EN.Certificate.ReplayResidualRows.BlockSource132.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource131Rows008Count005.rows -- repeated ordered
    -- page

theorem rowsMatch : mergeCollected replayPatternDescending
    (EN.Certificate.ReplayResidualRows.BlockSource131Rows008Count005.rows.length +
      EN.Certificate.ReplayResidualRows.BlockSource132.rows.length)
      EN.Certificate.ReplayResidualRows.BlockSource131Rows008Count005.rows
      EN.Certificate.ReplayResidualRows.BlockSource132.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource131Rows008Count005.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource132.checked).trans
    (replayCoefficientsEq_mergeCollected _
      EN.Certificate.ReplayResidualRows.BlockSource131Rows008Count005.rows
      EN.Certificate.ReplayResidualRows.BlockSource132.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource131Rows008Count005.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource132.keysMatch).trans
    (replaySameKeys_mergeCollected _
      EN.Certificate.ReplayResidualRows.BlockSource131Rows008Count005.rows
      EN.Certificate.ReplayResidualRows.BlockSource132.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0777
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0388



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0776.source ++
    EN.Certificate.ReplayResidualRows.Merge00Part0777.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2139792969369 -51 27023795262849024;1\
    3659669411 -46 27023794860195840;478320520851 -50 27023794858098688;13637693188699 -51 270\
    23794856001536;-4825879555695 -51 27023794725978112;-34852106495471 -51 27023794721783808;\
    2917895947475 -51 27023794719686656;679861007693 -46 27023794717589504;2139792969369 -51 2\
    7023793115365376;13659669411 -46 27023792712712192;478320520851 -50 27023792710615040;1363\
    7693188699 -51 27023792708517888;-4825879555695 -51 27023792578494464;-34852106495471 -51 \
    27023792574300160;2917895947475 -51 27023792572203008;679861007693 -46 27023792570105856;-\
    2409820522496813517 -75 27023657823895552;6078404710000077819 -75 27023657689677824;-18342\
    92093751632151 -74 27023657555460096;3119236909125316707 -74 27023657421242368;-2935832380\
    8743862933 -76 27023657419145216;142714658735194922103 -77 27023657417048064;-108951906390\
    709729893 -77 27023657412853760;37477926944585184603 -77 27023657354133504;-15837715904382\
    1991637 -77 27023657349939200;118346035654187620461 -77 27023657345744896;-579654876388440\
    13683 -77 27023657287024640;14616260892904590465 -76 27023657282830336;1564308114904200966\
    3 -76 27023657278636032;-2409820522496813517 -75 27023655676411904;6078404710000077819 -7\
    5 27023655542194176;-1834292093751632151 -74 27023655407976448;3119236909125316707 -74 270\
    23655273758720;-29358323808743862933 -76 27023655271661568;142714658735194922103 -77 27023\
    655269564416;-108951906390709729893 -77 27023655265370112;37477926944585184603 -77 2702365\
    5206649856;-158377159043821991637 -77 27023655202455552;118346035654187620461 -77 27023655\
    198261248;-57965487638844013683 -77 27023655139540992;14616260892904590465 -76 27023655135\
    346688;15643081149042009663 -76 27023655131152384;-1651339793077669396424632455 -103 27023\
    653528928256;-13091854551025021537398633 -96 27023653126275072;-86372186294669373415713860\
    1 -101 27023653124177920;3087193088338709513203951911 -103 27023653122080768;-129834466143\
    6863710676993805 -103 27023653059166208;-25678730323458597540796641 -102 27023653054971904\
    \x3b29099048890847702956565103 -102 27023653050777600;-1651339793077669396424632455 -103 2\
    7023651381444608;-13091854551025021537398633 -96 27023650978791424;-8637218629466937341571\
    38601 -101 27023650976694272;3087193088338709513203951911 -103 27023650974597120;-12983446\
    61436863710676993805 -103 27023650911682560;-25678730323458597540796641 -102 2702365090748\
    8256;29099048890847702956565103 -102 27023650903293952;5413209007568179652041546521 -103 2\
    7023649233960960;-103364799198732584002124271 -98 27023648831307776;-134450321731403629091\
    899941 -98 27023648829210624;460462540252276965901153383 -99 27023648827113472;-1241962810\
    653511355701832631 -103 27023648697090048;-89950888207334290042378017 -101 270236486928957\
    44;1417536145001619304901835687 -103 27023648688701440;5413209007568179652041546521 -103 2\
    7023647086477312;-103364799198732584002124271 -98 27023646683824128;-134450321731403629091\
    899941 -98 27023646681726976;460462540252276965901153383 -99 27023646679629824;-1241962810\
    653511355701832631 -103 27023646549606400;-89950888207334290042378017 -101 270236465454120\
    96;1417536145001619304901835687 -103 27023646541217792;-520837477799 -49 22518270944870408\
    \x3b-226056242985 -49 22518270944870401;1294069867111 -51 22518270942773312;5039317324203 \
    -52 22518270942773249;-520837477799 -49 22518268797386760;-226056242985 -49 22518268797386\
    753;1294069867111 -51 22518268795289664;5039317324203 -52 22518268795289601"

theorem rowsMatch : ReplayPlan000325.merge 104 12895208742556043098543445
    EN.Certificate.ReplayResidualRows.Merge00Part0776.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0777.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge00Part0776.checked.append
    EN.Certificate.ReplayResidualRows.Merge00Part0777.checked).trans
    (ReplayPlan000325.coefficients EN.Certificate.ReplayResidualRows.Merge00Part0776.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0777.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge00Part0776.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge00Part0777.keysMatch).trans
    (ReplayPlan000325.keys EN.Certificate.ReplayResidualRows.Merge00Part0776.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0777.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge01Part0388
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0778



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource133.source ++
    EN.Certificate.ReplayResidualRows.BlockSource134.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := []

theorem rowsMatch : mergeCollected replayPatternDescending
    (EN.Certificate.ReplayResidualRows.BlockSource133.rows.length +
      EN.Certificate.ReplayResidualRows.BlockSource134.rows.length)
      EN.Certificate.ReplayResidualRows.BlockSource133.rows
      EN.Certificate.ReplayResidualRows.BlockSource134.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource133.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource134.checked).trans
    (replayCoefficientsEq_mergeCollected _ EN.Certificate.ReplayResidualRows.BlockSource133.rows
      EN.Certificate.ReplayResidualRows.BlockSource134.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource133.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource134.keysMatch).trans
    (replaySameKeys_mergeCollected _ EN.Certificate.ReplayResidualRows.BlockSource133.rows
      EN.Certificate.ReplayResidualRows.BlockSource134.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0778
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0779



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource135.source ++
    EN.Certificate.ReplayResidualRows.BlockSource136.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := []

theorem rowsMatch : mergeCollected replayPatternDescending
    (EN.Certificate.ReplayResidualRows.BlockSource135.rows.length +
      EN.Certificate.ReplayResidualRows.BlockSource136.rows.length)
      EN.Certificate.ReplayResidualRows.BlockSource135.rows
      EN.Certificate.ReplayResidualRows.BlockSource136.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource135.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource136.checked).trans
    (replayCoefficientsEq_mergeCollected _ EN.Certificate.ReplayResidualRows.BlockSource135.rows
      EN.Certificate.ReplayResidualRows.BlockSource136.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource135.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource136.keysMatch).trans
    (replaySameKeys_mergeCollected _ EN.Certificate.ReplayResidualRows.BlockSource135.rows
      EN.Certificate.ReplayResidualRows.BlockSource136.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0779
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0389



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0778.source ++
    EN.Certificate.ReplayResidualRows.Merge00Part0779.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := []

theorem rowsMatch : mergeCollected replayPatternDescending
    (EN.Certificate.ReplayResidualRows.Merge00Part0778.rows.length +
      EN.Certificate.ReplayResidualRows.Merge00Part0779.rows.length)
      EN.Certificate.ReplayResidualRows.Merge00Part0778.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0779.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge00Part0778.checked.append
    EN.Certificate.ReplayResidualRows.Merge00Part0779.checked).trans
    (replayCoefficientsEq_mergeCollected _
      EN.Certificate.ReplayResidualRows.Merge00Part0778.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0779.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge00Part0778.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge00Part0779.keysMatch).trans
    (replaySameKeys_mergeCollected _ EN.Certificate.ReplayResidualRows.Merge00Part0778.rows
      EN.Certificate.ReplayResidualRows.Merge00Part0779.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge01Part0389
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0194



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0388.source ++
    EN.Certificate.ReplayResidualRows.Merge01Part0389.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2139792969369 -51 27023795262849024;1\
    3659669411 -46 27023794860195840;478320520851 -50 27023794858098688;13637693188699 -51 270\
    23794856001536;-4825879555695 -51 27023794725978112;-34852106495471 -51 27023794721783808;\
    2917895947475 -51 27023794719686656;679861007693 -46 27023794717589504;2139792969369 -51 2\
    7023793115365376;13659669411 -46 27023792712712192;478320520851 -50 27023792710615040;1363\
    7693188699 -51 27023792708517888;-4825879555695 -51 27023792578494464;-34852106495471 -51 \
    27023792574300160;2917895947475 -51 27023792572203008;679861007693 -46 27023792570105856;-\
    2409820522496813517 -75 27023657823895552;6078404710000077819 -75 27023657689677824;-18342\
    92093751632151 -74 27023657555460096;3119236909125316707 -74 27023657421242368;-2935832380\
    8743862933 -76 27023657419145216;142714658735194922103 -77 27023657417048064;-108951906390\
    709729893 -77 27023657412853760;37477926944585184603 -77 27023657354133504;-15837715904382\
    1991637 -77 27023657349939200;118346035654187620461 -77 27023657345744896;-579654876388440\
    13683 -77 27023657287024640;14616260892904590465 -76 27023657282830336;1564308114904200966\
    3 -76 27023657278636032;-2409820522496813517 -75 27023655676411904;6078404710000077819 -7\
    5 27023655542194176;-1834292093751632151 -74 27023655407976448;3119236909125316707 -74 270\
    23655273758720;-29358323808743862933 -76 27023655271661568;142714658735194922103 -77 27023\
    655269564416;-108951906390709729893 -77 27023655265370112;37477926944585184603 -77 2702365\
    5206649856;-158377159043821991637 -77 27023655202455552;118346035654187620461 -77 27023655\
    198261248;-57965487638844013683 -77 27023655139540992;14616260892904590465 -76 27023655135\
    346688;15643081149042009663 -76 27023655131152384;-1651339793077669396424632455 -103 27023\
    653528928256;-13091854551025021537398633 -96 27023653126275072;-86372186294669373415713860\
    1 -101 27023653124177920;3087193088338709513203951911 -103 27023653122080768;-129834466143\
    6863710676993805 -103 27023653059166208;-25678730323458597540796641 -102 27023653054971904\
    \x3b29099048890847702956565103 -102 27023653050777600;-1651339793077669396424632455 -103 2\
    7023651381444608;-13091854551025021537398633 -96 27023650978791424;-8637218629466937341571\
    38601 -101 27023650976694272;3087193088338709513203951911 -103 27023650974597120;-12983446\
    61436863710676993805 -103 27023650911682560;-25678730323458597540796641 -102 2702365090748\
    8256;29099048890847702956565103 -102 27023650903293952;5413209007568179652041546521 -103 2\
    7023649233960960;-103364799198732584002124271 -98 27023648831307776;-134450321731403629091\
    899941 -98 27023648829210624;460462540252276965901153383 -99 27023648827113472;-1241962810\
    653511355701832631 -103 27023648697090048;-89950888207334290042378017 -101 270236486928957\
    44;1417536145001619304901835687 -103 27023648688701440;5413209007568179652041546521 -103 2\
    7023647086477312;-103364799198732584002124271 -98 27023646683824128;-134450321731403629091\
    899941 -98 27023646681726976;460462540252276965901153383 -99 27023646679629824;-1241962810\
    653511355701832631 -103 27023646549606400;-89950888207334290042378017 -101 270236465454120\
    96;1417536145001619304901835687 -103 27023646541217792;-520837477799 -49 22518270944870408\
    \x3b-226056242985 -49 22518270944870401;1294069867111 -51 22518270942773312;5039317324203 \
    -52 22518270942773249;-520837477799 -49 22518268797386760;-226056242985 -49 22518268797386\
    753;1294069867111 -51 22518268795289664;5039317324203 -52 22518268795289601"

theorem rowsMatch : mergeCollected replayPatternDescending
    (EN.Certificate.ReplayResidualRows.Merge01Part0388.rows.length +
      EN.Certificate.ReplayResidualRows.Merge01Part0389.rows.length)
      EN.Certificate.ReplayResidualRows.Merge01Part0388.rows
      EN.Certificate.ReplayResidualRows.Merge01Part0389.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge01Part0388.checked.append
    EN.Certificate.ReplayResidualRows.Merge01Part0389.checked).trans
    (replayCoefficientsEq_mergeCollected _
      EN.Certificate.ReplayResidualRows.Merge01Part0388.rows
      EN.Certificate.ReplayResidualRows.Merge01Part0389.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge01Part0388.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge01Part0389.keysMatch).trans
    (replaySameKeys_mergeCollected _ EN.Certificate.ReplayResidualRows.Merge01Part0388.rows
      EN.Certificate.ReplayResidualRows.Merge01Part0389.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge02Part0194
end
