/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Replay.ReplayPlan000325
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge01Part0466
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0949
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow
public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0963Slice017
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0964Slice001
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0965Slice000
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0965Slice029
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0971Slice014
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0972Slice003
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0972Slice032
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0974Slice004
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0974Slice032
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0975Slice008
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0975Slice035
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0977

/-! Verify an ordered batch of coefficient merge pages. -/

@[expose] public section

namespace EN.Certificate.ReplayResidualRows.Merge00Part0964



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource329.source ++
    EN.Certificate.ReplayResidualRows.BlockSource330.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (140, 372,
    (certificateNumeral% "308457631329836236466761328471204152754323883278508307762752381568362\
    5047775858414830522554772389884691412708554925666662398139723370103819060896386784675000\
    5174775441901880612974669250480303065484027051800816630341467198805")
    ), (512, 0, 0), (512, 0, 0), (371, 396,
    (certificateNumeral% "105778928290143190609076641583687028858005788587043927823649345545269\
    2216993617397226905536474519832478124203464948406481157127751405734693813108060367487851\
    7738848082018662719766534365568521411188310353888076200126213383473356776293057364083483\
    7912187380579488711925204834083869130942292271823239825177182208")
    ), (327, 454,
    (certificateNumeral% "747575862015613045263427033219809399516337170723856465768903727131384\
    4833899438599481120296780538141030295358557357636369896452456925599149536236459070970157\
    1618978066745950854779200614934711885407033494849415002536012268359915124586809112700056\
    79108301500830651989300227120590854865568596924761246665378154")
    ), (364, 398,
    (certificateNumeral% "502146015689282855954198122142117546482846320563143230329945459164499\
    4637265852872048535920083102187184864676877847271453849050371657832764103680618356775244\
    7041675493312336933533020082398845026451519009615450037025001511482614078550050405443980\
    167084481502261920455858857878954")
    ), (276, 433,
    (certificateNumeral% "119612137932310437124806454052858588358467451152611344605583528907629\
    9861520793460423673779642320090933926721081317714123963109264849919576377785999646644119\
    7488467918963346172989606798280763231113651499034401095546615566286418409497274994167054\
    3119885326155483946571132921210260738237438398647189636570048808")
    ), (324, 498,
    (certificateNumeral% "116334232170614701795119502750354942508179480794947315747188326810222\
    0886374037213855010689202260281032887149680538165194837145455993275814174504662381270326\
    2258291384114943426455199386235862216749577781091627685269278218299860050649382830765755\
    2736964426366207388376088650468570411597816795069654477025467045")
    ), (452, 141,
    (certificateNumeral% "117034566879171690353161014937450717155803853019414708869136381989471\
    2356954446692748714902915668902853270366519371427542456701725072869886175951114342666231\
    6604882916310441326685047448072472593007553007039684079565340105776185822391895298967567\
    3304197469242065279835011177286556514597723489707377014453152346")
    ), (135, 146,
    (certificateNumeral% "268594163009684931327163371096914702383995950062924266378275544494699\
    9960041321474382246"))]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice035.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.BlockSource329.rows
    EN.Certificate.ReplayResidualRows.BlockSource330.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.BlockSource329.rows.drop 3413 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  have rightEnd : EN.Certificate.ReplayResidualRows.BlockSource330.rows.drop 16150 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge00Part0964Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice031.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice032.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice033.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice034.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0964Slice035.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource329.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource330.checked).trans
    (ReplayPlan000325.sliceCoefficients _ EN.Certificate.ReplayResidualRows.BlockSource329.rows
      EN.Certificate.ReplayResidualRows.BlockSource330.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource329.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource330.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.BlockSource329.rows
      EN.Certificate.ReplayResidualRows.BlockSource330.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0964
