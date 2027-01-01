/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.ReplayPlan346350
public import LeanPool.ErdosNesetril.Replay.RunCollect
import LeanPool.ErdosNesetril.Replay.RankedCollect
public import LeanPool.ErdosNesetril.Replay.StreamRow
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.ZipColumns
public import LeanPool.ErdosNesetril.Replay.Coefficients.Block346UpperMerge02Part0039.Part000

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

namespace EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0081



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0162.source ++
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0163.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1304468637019 -51 534773138;26380889937 -\
    49 534773137;3413076166117 -50 534773136;-2026967687665 -50 534773135;-70259806451 -50 5347731\
    34;4417738612579 -50 534773133;32064398937075 -52 534773132;4999492849033 -50 534772908;-38972\
    30456935 -51 534772845;-3087398886637 -51 534772844;-883442557257 -51 534772783;1519998835253 \
    -48 534772780;1304468637019 -51 534771826;4999492849033 -50 534771822;-3897230456935 -51 53477\
    1821;-3087398886637 -51 534771820;26380889937 -49 534771818;3413076166117 -50 534771817;-20269\
    67687665 -50 534771816;-70259806451 -50 534771813;4417738612579 -50 534771812;32064398937075 -\
    52 534771811;-883442557257 -51 534771752;1519998835253 -48 534771747;4230775943861 -51 5346420\
    01;4587973086399 -50 534641999;8918807738005 -50 534641998;2306329918503 -51 534641937;9073989\
    156667 -50 534641934;-9439326602323 -51 534641933;2726331309795 -49 534641930;-3723458448603 -\
    51 534641929;-2556306467615 -49 534641871;69560317411 -48 534641864;-9252005968763 -51 5346417\
    43;8204851001091 -51 534641738;3286930341597 -50 534641736;-5827852547071 -51 534641679;-59981\
    1646041 -49 534641678;4740572275859 -49 534641676;-5976179411683 -51 534641672;8204851001091 -\
    51 469693873;-599811646041 -49 469693871;4230775943861 -51 469693870;8918807738005 -50 4696938\
    06;-9252005968763 -51 469693805;2376637063425 -51 469693585;2848668798637 -51 469693583;114822\
    76091301 -51 469693582;-22603215009525 -51 469693580;4197223619769 -51 469693579;386497558985 \
    -46 469693578;2726331309795 -49 469693573;28383271435339 -51 469693518;-5827852547071 -51 4696\
    93517;-9439326602323 -51 469693514;16113620304799 -51 469693513;-3723458448603 -51 469693509;-\
    5976179411683 -51 469693508;-2556306467615 -49 469693453;69560317411 -48 469693444;18806929319\
    029 -51 402584940;-4383870398445 -50 402584652;-4097364235751 -50 402584648;62973866191173 -5\
    2 402584643;18806929319029 -51 134149517;-4383870398445 -50 134149229;-4097364235751 -50 13414\
    9225;62973866191173 -52 134149220"

theorem rowsMatch : ReplayPlan346350.merge 71 1366779092474137215134897165410634126677
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0162.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0163.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0162.checked.append
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0163.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0162.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0163.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0162.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0163.keysMatch).trans
    (ReplayPlan346350.keys EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0162.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0163.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0081

namespace EN.Certificate.ReplayResidualRows.Block346UpperMerge02Part0040



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0080.source ++
    EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0081.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1304468637019 -51 534773138;263808899\
    37 -49 534773137;3413076166117 -50 534773136;-2026967687665 -50 534773135;-70259806451 -5\
    0 534773134;4417738612579 -50 534773133;32064398937075 -52 534773132;4999492849033 -50 534\
    772908;-3897230456935 -51 534772845;-3087398886637 -51 534772844;-883442557257 -51 5347727\
    83;1519998835253 -48 534772780;1304468637019 -51 534771826;4999492849033 -50 534771822;-38\
    97230456935 -51 534771821;-3087398886637 -51 534771820;26380889937 -49 534771818;341307616\
    6117 -50 534771817;-2026967687665 -50 534771816;-70259806451 -50 534771813;4417738612579 -\
    50 534771812;32064398937075 -52 534771811;-883442557257 -51 534771752;1519998835253 -48 53\
    4771747;4467956730659 -49 534642001;21306842368695 -51 534641999;8918807738005 -50 5346419\
    98;-147955379131 -49 534641994;-13116709686943 -51 534641937;5512831604035 -50 534641934;-\
    9439326602323 -51 534641933;10996417942865 -51 534641930;-1774567662449 -49 534641929;-354\
    0023048989 -51 534641928;-11131433660023 -51 534641874;4003495085127 -51 534641873;-635384\
    0341883 -50 534641871;-25000566751597 -51 534641866;15999492844641 -50 534641864;-10030367\
    64753 -50 534641862;-8164832199979 -51 534641746;-9650938859179 -51 534641743;75055872295\
    3 -47 534641738;-1260167189319 -51 534641736;-23897182614351 -51 534641734;-3428510798975 \
    -51 534641682;-2618045260429 -49 534641679;-599811646041 -49 534641678;15908484107435 -51 \
    534641676;1536534794141 -49 534641674;-9829538467233 -51 534641672;-1657459507859 -50 5346\
    41670;-11089746626299 -51 469694002;369649490247 -51 469693937;-4494644256601 -51 46969387\
    3;-599811646041 -49 469693871;4230775943861 -51 469693870;575955770075 -48 469693810;-1994\
    9369461983 -51 469693809;1536534794141 -49 469693807;8918807738005 -50 469693806;109726125\
    2503 -49 469693805;-24933305651 -47 469693804;-147955379131 -49 469693803;-447625213265 -4\
    9 469693585;2848668798637 -51 469693583;11482276091301 -51 469693582;-22603215009525 -51 4\
    69693580;8164059907833 -50 469693579;386497558985 -46 469693578;2726331309795 -49 46969357\
    3;1585792497315 -50 469693522;12710212886129 -51 469693521;-111621248355 -47 469693519;283\
    83271435339 -51 469693518;-21250892152517 -51 469693517;-12193481774635 -51 469693516;8617\
    166668531 -51 469693515;-9439326602323 -51 469693514;8991305199535 -51 469693513;-30538049\
    96001 -51 469693512;-3374812201193 -51 469693511;-3723458448603 -51 469693509;-14502253376\
    529 -51 469693508;-1033709540935 -50 469693507;-3540023048989 -51 469693506;-2009982345444\
    5 -51 469693457;-430310649133 -47 469693455;6477764472359 -51 469693453;-11122752884873 -5\
    1 469693451;-2247357375163 -50 469693444;3761930439475 -49 469693442;-1003036764753 -50 46\
    9693440;12512332124189 -50 402585072;-5782072558613 -51 402584946;-4642624982889 -50 40258\
    4943;21580899425007 -51 402584940;19163284526319 -52 402584939;-1648488828417 -50 40258465\
    8;1544810387771 -51 402584655;-2350322757457 -51 402584652;-11852431979083 -51 402584651;-\
    649486233521 -47 402584648;54175962298553 -52 402584643;16491941539947 -51 402584642;-7487\
    507082021 -51 402584591;4716256638277 -49 402584587;-19525948879935 -51 402584578;44607997\
    731747 -52 402584576;12512332124189 -50 134149616;-5782072558613 -51 134149520;18806929319\
    029 -51 134149517;-4642624982889 -50 134149487;1386985052989 -50 134149484;19163284526319 \
    -52 134149483;-1648488828417 -50 134149232;-4383870398445 -50 134149229;3940180724173 -51 \
    134149227;-4097364235751 -50 134149225;62973866191173 -52 134149220;1544810387771 -51 1341\
    49199;619309328815 -49 134149196;-11852431979083 -51 134149195;-1098525632417 -50 13414919\
    2;-2199475973155 -50 134149187;16491941539947 -51 134149186;-7487507082021 -51 134149135;1\
    0881500278103 -51 134149132;7983526275005 -51 134149131;-9772473286929 -51 134149123;-4876\
    737796503 -50 134149122;44607997731747 -52 134149120"

theorem rowsMatch : ReplayPlan346350.merge 159
    (certificateNumeral% "559048194337038975072355395481249874891580998287674424049037484284532\
    053")
    EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0080.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0081.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0080.checked.append
    EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0081.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0080.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0081.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0080.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0081.keysMatch).trans
    (ReplayPlan346350.keys EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0080.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0081.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block346UpperMerge02Part0040

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows328Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 328 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "2319966479523 -48 15576;806963\
    6682107 -51 15578;6895931038293 -50 15579;7338753975449 -51 15581;1693112680427 -48 15580;-153\
    3305053293 -49 15582;729557691697 -48 15583;-2293383943545 -50 15584;-796736847953 -49 15586;5\
    027564744867 -50 15585;5316505255025 -50 15587"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-2293383943545 -50 534773138;-15333050532\
    93 -49 534773137;7338753975449 -51 534773136;1693112680427 -48 534773135;8069636682107 -51 534\
    773134;2319966479523 -48 534773132;5316505255025 -50 534772908;-796736847953 -49 534772845;502\
    7564744867 -50 534772844;729557691697 -48 534772783;6895931038293 -50 534772780;-229338394354\
    5 -50 534771826;5316505255025 -50 534771822;-796736847953 -49 534771821;5027564744867 -50 5347\
    71820;-1533305053293 -49 534771818;7338753975449 -51 534771817;1693112680427 -48 534771816;806\
    9636682107 -51 534771813;2319966479523 -48 534771811;729557691697 -48 534771752;6895931038293 \
    -50 534771747"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 328 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (328 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (328 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (328 : Fin 339)) 4503599627370496 true 328 11 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 328 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 328 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows328Count001

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows329Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 329 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "16898250937813 -51 15588;-1366\
    9035660263 -51 15589;496973670147 -49 15582;4408580325021 -50 15582;88829495231 -46 15590;-215\
    59397463 -44 15591;7504147347829 -51 15592;-9577584245609 -51 15593;-2045974492355 -50 15593;-\
    5397678340335 -50 15594"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-5397678340335 -50 15594;-136\
    69533230319 -51 15593;7504147347829 -51 15592;-21559397463 -44 15591;88829495231 -46 15590;-13\
    669035660263 -51 15589;16898250937813 -51 15588;5402527665315 -50 15582"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "7504147347829 -51 534773202;88829495231 -\
    46 534773201;16898250937813 -51 534773198;5402527665315 -50 534773137;-5397678340335 -50 53477\
    2910;-13669533230319 -51 534772846;-21559397463 -44 534772785;-13669035660263 -51 534772782;75\
    04147347829 -51 534771890;-5397678340335 -50 534771886;88829495231 -46 534771882;1689825093781\
    3 -51 534771877;-13669533230319 -51 534771822;5402527665315 -50 534771818;-21559397463 -44 534\
    771754;-13669035660263 -51 534771749"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 329 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (329 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (329 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (329 : Fin 339)) 4503599627370496 true 329 10 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 329 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 329 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows329Count001

namespace EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0164



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows328Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows329Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "7504147347829 -51 534773202;88829495231 -\
    46 534773201;16898250937813 -51 534773198;-2293383943545 -50 534773138;2335917558729 -50 53477\
    3137;7338753975449 -51 534773136;1693112680427 -48 534773135;8069636682107 -51 534773134;23199\
    66479523 -48 534773132;-5397678340335 -50 534772910;5316505255025 -50 534772908;-1366953323031\
    9 -51 534772846;-796736847953 -49 534772845;5027564744867 -50 534772844;-21559397463 -44 53477\
    2785;729557691697 -48 534772783;-13669035660263 -51 534772782;6895931038293 -50 534772780;7504\
    147347829 -51 534771890;-5397678340335 -50 534771886;88829495231 -46 534771882;16898250937813 \
    -51 534771877;-2293383943545 -50 534771826;-3036522720269 -51 534771822;-796736847953 -49 5347\
    71821;5027564744867 -50 534771820;2335917558729 -50 534771818;7338753975449 -51 534771817;1693\
    112680427 -48 534771816;8069636682107 -51 534771813;2319966479523 -48 534771811;-21559397463 -\
    44 534771754;729557691697 -48 534771752;-13669035660263 -51 534771749;6895931038293 -50 534771\
    747"

theorem rowsMatch : ReplayPlan346350.merge 38 78407816095732072981
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows328Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows329Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource346UpperRows328Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows329Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows328Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows329Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource346UpperRows328Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows329Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows328Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows329Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0164

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows330Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 330 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "53659733670807 -52 15595;50619\
    8783837 -47 15583;-2929735119923 -50 15583;7427623654991 -51 15591;567548298373 -47 15596;-449\
    0281272007 -50 15597;16314988866923 -51 15598;16732205019179 -51 15598;12019044111925 -50 1559\
    9"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "12019044111925 -50 15599;1652\
    3596943051 -50 15598;-4490281272007 -50 15597;567548298373 -47 15596;53659733670807 -52 15595;\
    7427623654991 -51 15591;1119855150773 -50 15583"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-4490281272007 -50 534772786;742762365499\
    1 -51 534772785;1119855150773 -50 534772783;12019044111925 -50 534772778;16523596943051 -50 53\
    4772776;567548298373 -47 534772775;53659733670807 -52 534772774;-4490281272007 -50 534771762;3\
    1465711878841 -51 534771754;137839469483 -43 534771752;567548298373 -47 534771751;536597336708\
    07 -52 534771746"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 330 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (330 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (330 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (330 : Fin 339)) 4503599627370496 true 330 9 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 330 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 330 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows330Count001

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows331Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 331 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "10737725101971 -51 15576;70352\
    38116499 -51 15577;182590559137 -45 15578;-3476965296971 -51 15579;-3902330540511 -50 15584;-2\
    148718118261 -50 15585;126709086409 -50 15586;3194794282187 -51 15587"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-3902330540511 -50 534773138;18259055913\
    7 -45 534773134;7035238116499 -51 534773133;10737725101971 -51 534773132;3194794282187 -51 534\
    772908;126709086409 -50 534772845;-2148718118261 -50 534772844;-3476965296971 -51 534772780;-3\
    902330540511 -50 534771826;3194794282187 -51 534771822;126709086409 -50 534771821;-21487181182\
    61 -50 534771820;182590559137 -45 534771813;7035238116499 -51 534771812;10737725101971 -51 534\
    771811;-3476965296971 -51 534771747"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 331 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (331 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (331 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (331 : Fin 339)) 4503599627370496 true 331 8 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 331 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 331 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows331Count001

namespace EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0165



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows330Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows331Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-3902330540511 -50 534773138;18259055913\
    7 -45 534773134;7035238116499 -51 534773133;10737725101971 -51 534773132;3194794282187 -51 534\
    772908;126709086409 -50 534772845;-2148718118261 -50 534772844;-4490281272007 -50 534772786;74\
    27623654991 -51 534772785;1119855150773 -50 534772783;-3476965296971 -51 534772780;12019044111\
    925 -50 534772778;16523596943051 -50 534772776;567548298373 -47 534772775;53659733670807 -52 5\
    34772774;-3902330540511 -50 534771826;3194794282187 -51 534771822;126709086409 -50 534771821;-\
    2148718118261 -50 534771820;182590559137 -45 534771813;7035238116499 -51 534771812;10737725101\
    971 -51 534771811;-4490281272007 -50 534771762;31465711878841 -51 534771754;137839469483 -43 5\
    34771752;567548298373 -47 534771751;-3476965296971 -51 534771747;53659733670807 -52 534771746"

theorem rowsMatch : ReplayPlan346350.merge 28 4509463332525397
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows330Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows331Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource346UpperRows330Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows331Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows330Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows331Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource346UpperRows330Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows331Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows330Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows331Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0165

namespace EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0082



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0164.source ++
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0165.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "7504147347829 -51 534773202;88829495231 -\
    46 534773201;16898250937813 -51 534773198;-774464310507 -47 534773138;2335917558729 -50 534773\
    137;7338753975449 -51 534773136;1693112680427 -48 534773135;19755432466875 -51 534773134;70352\
    38116499 -51 534773133;29297456938155 -51 534773132;-5397678340335 -50 534772910;1382780479223\
    7 -51 534772908;-13669533230319 -51 534772846;-1466764609497 -50 534772845;1439423313303 -49 5\
    34772844;-4490281272007 -50 534772786;4668020779727 -51 534772785;4038085917561 -50 534772783;\
    -13669035660263 -51 534772782;10314896779615 -51 534772780;12019044111925 -50 534772778;165235\
    96943051 -50 534772776;567548298373 -47 534772775;53659733670807 -52 534772774;7504147347829 -\
    51 534771890;-5397678340335 -50 534771886;88829495231 -46 534771882;16898250937813 -51 5347718\
    77;-774464310507 -47 534771826;79135780959 -50 534771822;-1466764609497 -50 534771821;14394233\
    13303 -49 534771820;2335917558729 -50 534771818;7338753975449 -51 534771817;1693112680427 -48 \
    534771816;19755432466875 -51 534771813;7035238116499 -51 534771812;29297456938155 -51 53477181\
    1;-4490281272007 -50 534771762;28706109003577 -51 534771754;5140420715153 -48 534771752;567548\
    298373 -47 534771751;-13669035660263 -51 534771749;10314896779615 -51 534771747;5365973367080\
    7 -52 534771746"

theorem rowsMatch : ReplayPlan346350.merge 63 162720955333365839346368640
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0164.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0165.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0164.checked.append
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0165.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0164.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0165.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0164.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0165.keysMatch).trans
    (ReplayPlan346350.keys EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0164.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0165.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0082

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows332Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 332 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "42936672496111 -52 15576;8\
    101428450933 -51 15578;-11909577199329 -51 15579;-2096591069859 -51 15584;-2328443832103 -\
    49 15586;845598062199 -51 15585;-2993727674087 -49 15587"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-2096591069859 -51 534773138;81014284\
    50933 -51 534773134;42936672496111 -52 534773132;-2993727674087 -49 534772908;-23284438321\
    03 -49 534772845;845598062199 -51 534772844;-11909577199329 -51 534772780;-2096591069859 -\
    51 534771826;-2993727674087 -49 534771822;-2328443832103 -49 534771821;845598062199 -51 53\
    4771820;8101428450933 -51 534771813;42936672496111 -52 534771811;-11909577199329 -51 53477\
    1747"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 332 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (332 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (332 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (332 : Fin 339)) 4503599627370496 true 332 7 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 332 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 332 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows332Count001

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows333Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 333 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "48471385060417 -52 15588;-5606\
    115353493 -51 15589;1920150655651 -51 15592;-6465796393439 -50 15593;1144517190285 -48 15593;-\
    11900061241947 -51 15594"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-11900061241947 -51 15594;-18\
    87727632299 -50 15593;1920150655651 -51 15592;-5606115353493 -51 15589;48471385060417 -52 1558\
    8"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1920150655651 -51 534773202;4847138506041\
    7 -52 534773198;-11900061241947 -51 534772910;-1887727632299 -50 534772846;-5606115353493 -51 \
    534772782;1920150655651 -51 534771890;-11900061241947 -51 534771886;48471385060417 -52 5347718\
    77;-1887727632299 -50 534771822;-5606115353493 -51 534771749"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 333 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (333 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (333 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (333 : Fin 339)) 4503599627370496 true 333 6 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 333 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 333 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows333Count001

namespace EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0166



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows332Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows333Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1920150655651 -51 534773202;4847138506041\
    7 -52 534773198;-2096591069859 -51 534773138;8101428450933 -51 534773134;42936672496111 -52 53\
    4773132;-11900061241947 -51 534772910;-2993727674087 -49 534772908;-1887727632299 -50 53477284\
    6;-2328443832103 -49 534772845;845598062199 -51 534772844;-5606115353493 -51 534772782;-119095\
    77199329 -51 534772780;1920150655651 -51 534771890;-11900061241947 -51 534771886;4847138506041\
    7 -52 534771877;-2096591069859 -51 534771826;-7875182980473 -50 534771822;-2328443832103 -49 5\
    34771821;845598062199 -51 534771820;8101428450933 -51 534771813;42936672496111 -52 534771811;-\
    5606115353493 -51 534771749;-11909577199329 -51 534771747"

theorem rowsMatch : ReplayPlan346350.merge 24 4406989833221
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows332Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows333Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource346UpperRows332Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows333Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows332Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows333Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource346UpperRows332Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows333Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows332Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows333Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0166

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows334Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 334 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "21911171283893 -52 15595;-7461\
    474625947 -51 15597;1657893740001 -50 15598;5877942245557 -51 15598;8602209738903 -51 15599"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "8602209738903 -51 15599;91937\
    29725559 -51 15598;-7461474625947 -51 15597;21911171283893 -52 15595"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-7461474625947 -51 534772786;860220973890\
    3 -51 534772778;9193729725559 -51 534772776;21911171283893 -52 534772774;-7461474625947 -51 53\
    4771762;8602209738903 -51 534771754;9193729725559 -51 534771752;21911171283893 -52 534771746"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 334 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (334 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (334 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (334 : Fin 339)) 4503599627370496 true 334 5 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 334 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 334 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows334Count001

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows335Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 335 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "27672799280901 -52 15600;87560\
    1038095 -51 15601;283752615683 -50 15601;-580520478497 -50 15602"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-580520478497 -50 15602;14431\
    06269461 -51 15601;27672799280901 -52 15600"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "27672799280901 -52 534773330;-58052047849\
    7 -50 534772914;1443106269461 -51 534772850;27672799280901 -52 534772306;-580520478497 -50 534\
    771890;1443106269461 -51 534771826"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 335 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (335 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (335 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (335 : Fin 339)) 4503599627370496 true 335 4 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 335 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 335 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows335Count001

namespace EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0167



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows334Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows335Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "27672799280901 -52 534773330;-58052047849\
    7 -50 534772914;1443106269461 -51 534772850;-7461474625947 -51 534772786;8602209738903 -51 534\
    772778;9193729725559 -51 534772776;21911171283893 -52 534772774;27672799280901 -52 534772306;-\
    580520478497 -50 534771890;1443106269461 -51 534771826;-7461474625947 -51 534771762;8602209738\
    903 -51 534771754;9193729725559 -51 534771752;21911171283893 -52 534771746"

theorem rowsMatch : ReplayPlan346350.merge 14 344085
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows334Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows335Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource346UpperRows334Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows335Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows334Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows335Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource346UpperRows334Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows335Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows334Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows335Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0167

namespace EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0083



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0166.source ++
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0167.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "27672799280901 -52 534773330;19201506\
    55651 -51 534773202;48471385060417 -52 534773198;-2096591069859 -51 534773138;810142845093\
    3 -51 534773134;42936672496111 -52 534773132;-580520478497 -50 534772914;-11900061241947 -\
    51 534772910;-2993727674087 -49 534772908;1443106269461 -51 534772850;-1887727632299 -50 5\
    34772846;-2328443832103 -49 534772845;845598062199 -51 534772844;-7461474625947 -51 534772\
    786;-5606115353493 -51 534772782;-11909577199329 -51 534772780;8602209738903 -51 534772778\
    \x3b9193729725559 -51 534772776;21911171283893 -52 534772774;27672799280901 -52 534772306;\
    759109698657 -51 534771890;-11900061241947 -51 534771886;48471385060417 -52 534771877;-326\
    742400199 -50 534771826;-7875182980473 -50 534771822;-2328443832103 -49 534771821;84559806\
    2199 -51 534771820;8101428450933 -51 534771813;42936672496111 -52 534771811;-746147462594\
    7 -51 534771762;8602209738903 -51 534771754;9193729725559 -51 534771752;-5606115353493 -5\
    1 534771749;-11909577199329 -51 534771747;21911171283893 -52 534771746"

theorem rowsMatch : ReplayPlan346350.merge 37 6052981200837152769
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0166.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0167.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0166.checked.append
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0167.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0166.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0167.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0166.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0167.keysMatch).trans
    (ReplayPlan346350.keys EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0166.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0167.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0083

namespace EN.Certificate.ReplayResidualRows.Block346UpperMerge02Part0041



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0082.source ++
    EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0083.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "27672799280901 -52 534773330;117803725043\
    5 -48 534773202;88829495231 -46 534773201;82267886936043 -52 534773198;-14488020037971 -51 534\
    773138;2335917558729 -50 534773137;7338753975449 -51 534773136;1693112680427 -48 534773135;174\
    1053807363 -47 534773134;7035238116499 -51 534773133;101531586372421 -52 534773132;-5805204784\
    97 -50 534772914;-22695417922617 -51 534772910;1852894095889 -51 534772908;1443106269461 -51 5\
    34772850;-17444988494917 -51 534772846;-6123652273703 -50 534772845;6603291315411 -51 53477284\
    4;-16442037169961 -51 534772786;4668020779727 -51 534772785;4038085917561 -50 534772783;-48187\
    87753439 -49 534772782;-797340209857 -50 534772780;32640297962753 -51 534772778;4224092361166\
    1 -51 534772776;567548298373 -47 534772775;18892726238675 -50 534772774;27672799280901 -52 534\
    772306;4131628523243 -50 534771890;-22695417922617 -51 534771886;88829495231 -46 534771882;822\
    67886936043 -52 534771877;-6522456884255 -50 534771826;-3898023599757 -49 534771822;-612365227\
    3703 -50 534771821;6603291315411 -51 534771820;2335917558729 -50 534771818;7338753975449 -51 5\
    34771817;1693112680427 -48 534771816;1741053807363 -47 534771813;7035238116499 -51 534771812;1\
    01531586372421 -52 534771811;-16442037169961 -51 534771762;2331769921405 -47 534771754;5031709\
    5446783 -51 534771752;567548298373 -47 534771751;-4818787753439 -49 534771749;-797340209857 -5\
    0 534771747;18892726238675 -50 534771746"

theorem rowsMatch : ReplayPlan346350.merge 80 208796603766109851292948103817
    EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0082.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0083.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0082.checked.append
    EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0083.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0082.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0083.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0082.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0083.keysMatch).trans
    (ReplayPlan346350.keys EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0082.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0083.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block346UpperMerge02Part0041

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows008Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 8 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "11127464406555 -51 996;-134681558\
    669 -50 667;-12720979897691 -51 997;7957930820705 -50 998;-2169479886019 -51 999;-73450044673\
    7 -49 1000;-379648628637 -49 1001;-5163025532557 -51 1002;-10299353745199 -51 1003;-7046422096\
    685 -51 1004;2285657562595 -51 1005;-2298252143353 -49 1006;2910209172139 -51 1007;-1153956816\
    09 -49 1008;59923577115 -45 1009;-4217534374325 -51 1010;374703990495 -48 1011;-448600863943 -\
    50 1012;22718992677141 -51 1013;233583494137 -48 1014;76006369867 -50 686;-3758748928171 -50 1\
    015;-540061168665 -48 688;-4060512496465 -51 1016;-1761018276601 -51 1017;1133527698519 -51 10\
    18;-2086172840629 -51 1019;7280241249165 -51 1020;-4537021743987 -51 1021;9384952646673 -51 10\
    22;1533981158841 -51 1023;-2719767653551 -50 1024;4350350546513 -51 1025;2900562532177 -51 102\
    6;17570532965599 -51 1027;3730934594475 -50 1028;-3998440045679 -51 1029;-7418065797083 -51 10\
    30;3507796381825 -51 1031;-807014833183 -47 1032;-7939447883427 -51 1033;-271324471457 -50 103\
    4;17294095761 -46 1035;-1707412273637 -48 1036;639185945159 -51 1037;-2538807314323 -51 1038;-\
    12500192802185 -51 1039;-2581611377955 -50 1040;11932624766207 -51 1041;-7739687404793 -51 104\
    2;-409184011065 -47 1043;-923361596375 -50 1044;-16043469458629 -51 1045;7344254439669 -51 104\
    6;1510912750233 -50 1047;-6672349396811 -50 1048;-2438930885841 -51 1049;1142660273257 -51 105\
    0;-2740879863803 -51 1051;192442081121 -47 1052;2027873047793 -49 1053;6685375178623 -50 1054;\
    1466008829875 -51 1055;-3458848151225 -50 1056"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (8 : Fin 339) 8 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (8 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (8 : Fin 339)) 4503599627370496 true 8 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-2110385592725 -51 1057;122103055\
    2983 -50 1058;419869304017 -51 1059;-1612695237957 -50 1060;-3894511203389 -51 1061;-778330596\
    6647 -51 1062;-522610537485 -48 1063;86391177031 -48 1064;-907036433555 -51 1065;-63692057738\
    7 -49 1066;5410508145135 -51 1067;2921626295937 -50 1068;202039034125 -48 1069;2432135419633 -\
    49 1070;2097333033683 -50 1071;-5624201241123 -50 1072;12664170320271 -51 1073;645786234335 -5\
    1 1074;2620440477593 -51 1075;-584258366499 -50 1076;6766331148205 -51 1077;-37949093767 -51 1\
    078;-375495181153 -51 1079;-2749631876857 -50 1080;-1000735892193 -51 1081;-4608082242749 -51 \
    1082;2937794983861 -50 1083;-818124685649 -49 1084;-1648934928605 -50 1085;-1812276427687 -50 \
    1086;6424506162601 -51 1087;15778637468727 -51 1088;3889851515293 -50 1089;-725184955001 -51 1\
    090;-662584535031 -48 1091;1889232946663 -48 1092;1029509860209 -51 1093;-5777204023379 -50 10\
    94;-8015370183275 -51 1095;417903546713 -49 1096;-1722009519 -46 1097;2024471334217 -51 1098;1\
    671313145479 -51 1099;4316925279045 -50 1100;10373883979605 -51 1101;-396047556823 -48 1102;-8\
    30252591635 -48 1103;-4756464395817 -51 1104;34970585815 -51 1105;-139506322287 -50 1106;-6718\
    598143817 -51 1107;-187417084735 -47 1108;8033551802047 -51 1109;-6333399394521 -50 1110;53473\
    1655763 -49 1111;-2911485619531 -51 1112;-483722925953 -48 1113;-13398519512317 -51 1114;13752\
    85595797 -51 1115;3537344088873 -51 1116;9072565975303 -50 1117;-505720512781 -49 1118;-174951\
    76967423 -51 1119;10462371554703 -51 1120"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (8 : Fin 339) 72 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (8 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (8 : Fin 339)) 4503599627370496 true 72 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "2357723826635 -51 1121;-681669781\
    2297 -51 1122;307556947489 -48 1123;2977125471423 -51 1124;2655606649585 -50 1125;-19617357611\
    9 -49 1126;-404622359639 -48 1127;-1362873585707 -51 1128;1587221147215 -51 1129;-163183493668\
    1 -51 1130;2995766408035 -50 1131;-4923806291307 -51 1132;-554745158225 -50 1133;-611271897943\
    9 -51 1134;4920741600593 -51 1135;-6379048193773 -50 1136;-7272588916047 -51 1137;168315550737\
    3 -49 1138;-347553049145 -51 1139;-289828081987 -51 1140;10644836737291 -51 1141;-69357362662\
    9 -49 1142;5087326795515 -51 1143;2061797334575 -51 1144;-5159658746171 -50 1145;-195370317364\
    1 -50 1146;7024497166657 -51 1147;1147304249231 -49 1148;-4367363339519 -51 1149;-185348493403\
    3 -49 1150;307778971371 -49 1151;-2457814227791 -51 1152;-394773197559 -51 1153;-768763668728\
    3 -51 1154;8542885207821 -51 1155;-795038119739 -48 1156;-35296340367 -48 1157;6328114737823 -\
    51 1158;-7807127183271 -51 1159;-6656191817089 -50 1160;249387026731 -48 1161;-14196902070175 \
    -51 1162;-9178251215295 -51 1163;-1169850821545 -51 1164;-126417754311 -50 1165;-1083832503625\
    1 -51 1166;-3361127619713 -50 1167;929753756371 -51 1168;-2881513834077 -51 1169;497856541381\
    3 -50 1170;-17783614444369 -51 1171;1036696633231 -51 1172;2361932557141 -50 1173;-62547750717\
    45 -51 1174;7248471342009 -51 1175;869788424923 -50 1176;2128754226159 -50 1177;-590948713963\
    7 -51 1178;903554346829 -51 1179;2832771478275 -51 1180;-10607371311515 -51 1181;-679271632089\
    9 -51 1182;-112544383489 -51 1183;-4329531892893 -51 1184"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (8 : Fin 339) 136 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (8 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (8 : Fin 339)) 4503599627370496 true 136 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "2367003924487 -50 1185;9094504633\
    329 -51 1186;-348168606709 -50 1187;2195078718365 -50 1188;1200743102709 -50 1189;-24205997715\
    21 -51 1190;4669091126751 -50 1191;-1742156236249 -50 1192;-45802333755 -50 1193;134691808259\
    7 -51 1194;4636395656903 -51 1195;-1151636868573 -51 1196;1865782147527 -50 1197;425411262649 \
    -51 1198;85271311357 -46 1199;4278070455287 -50 1200;1251768552569 -51 1201;-53903384489 -50 1\
    202;4373788663847 -50 1203;-5947690496643 -51 1204;-1437810209685 -50 1205;-859667552765 -48 1\
    206;1030506631415 -50 1207;-5102118691587 -51 1208;6381875194049 -51 1209;3593569660309 -50 12\
    10;1042840527493 -50 1211;2657993535357 -49 1212;221722889071 -48 1213;1857377912589 -50 1214;\
    1747505680601 -49 1215;1093184188691 -51 1216;-332455426929 -50 1217;-1782496861671 -49 1218;4\
    648649099735 -51 1219;119845441617 -49 1220;1915479374267 -49 1221;1447321286867 -50 1222;-171\
    6628881021 -49 1223;13630720001751 -51 1224;-4070103109407 -50 1225;1762454007551 -51 1226;997\
    204061163 -51 1227;5220616130731 -51 1228;-5550035876621 -51 1229;569803433271 -51 1230;596858\
    538395 -49 1231;-9838205473553 -51 1232;9619908398895 -51 1233;-5635565498835 -51 1234;-151404\
    24593665 -51 1235;7857187839485 -51 1236;-988130239733 -49 1237;-1872213268773 -51 1238;558672\
    308423 -48 1239;-4426773090411 -51 1240;44293289313 -50 1241;-716866444665 -51 1242;4986076253\
    949 -50 1243;10785420635173 -51 1244;4219545215013 -51 1245;-7136017144245 -51 1246;-205305403\
    925 -50 1247;2426124621949 -49 1248"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (8 : Fin 339) 200 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (8 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (8 : Fin 339)) 4503599627370496 true 200 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-56513941685 -49 1249;1417613\
    473599 -51 1250;9117773076423 -51 1251;157386448981 -51 1252;-8519759125185 -51 1253;11094\
    501230525 -51 1254;2146657941833 -50 1255;-130925284751 -50 1256;1886413871473 -51 1257;61\
    40264504001 -51 1258;-1717474796485 -51 1259;-137180248997 -48 1260;-15077661379015 -51 12\
    61;-2227423532985 -50 1262;-2482935767415 -50 1263;-6127885068681 -51 1264;570964277907 -4\
    8 1265;-1699773833903 -50 1266;4417871987329 -51 1267;-2813079712365 -50 1268;-13019426742\
    25 -50 1269;-265361396547 -47 1270;4209443011995 -50 1271;-2605712761819 -50 1272;52520392\
    8059 -51 1273;4922264543115 -51 1274;-2672868659767 -51 1275;4350616090257 -51 1276;398506\
    6306793 -50 1277;-1263697508103 -50 1278;-1228247499561 -51 1279;3257901939451 -51 1280;50\
    9025713431 -50 1281;1211112214271 -48 1282;7742064913275 -51 1283;946892272107 -48 1284;40\
    91552047555 -50 1285;-4713716953889 -51 1286;-1364261958815 -50 1287;2854830776299 -51 128\
    8;2077665603701 -51 1289;910760250705 -48 1290;-105226515435 -46 1291;-58616817785 -49 129\
    2;-2236063011313 -49 1293;5465634060797 -51 1294;-6227148616557 -51 1295;-5955331446539 -5\
    1 1296;1472283678053 -49 1297;730482607723 -49 1298;2125943002255 -51 1299;1110812376223 -\
    49 1300;3165215565233 -51 1301;-319513965599 -49 1302;-22766816263 -43 1303;-110583290255\
    3 -48 1304;606946003865 -48 1305;-4247657917049 -51 1306;-116039883807 -45 1307;-554997018\
    1653 -51 1308;21453863843 -42 1309;-196058230657 -48 1310;-4999916831703 -50 1311;-3766881\
    609197 -51 1312"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (8 : Fin 339) 264 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (8 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (8 : Fin 339)) 4503599627370496 true 264 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "-3129339033793 -50 1313;-10906529\
    201 -46 1314;-7229281838589 -51 1315;-7017492029605 -51 1316;-9190096059773 -51 1317;-17189739\
    77585 -51 1318;-5682209194913 -51 1319;13888958909353 -51 1320;-222438459729 -49 1321;52562827\
    90125 -51 1322;-3880293849721 -51 1323"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (8 : Fin 339) 328 11 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (8 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (8 : Fin 339)) 4503599627370496 true 328 11 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "13888958909353 -51 50265327;-17189739\
    77585 -51 50265325;-9190096059773 -51 50265324;-7017492029605 -51 50265323;-10906529201 -4\
    6 50265321;-3129339033793 -50 50265320;-3766881609197 -51 50265319;-3880293849721 -51 5026\
    5223;5256282790125 -51 50265160;-222438459729 -49 50265159;-5682209194913 -51 50265127;-72\
    29281838589 -51 50265095;-5549970181653 -51 50264303;-4247657917049 -51 50264301;606946003\
    865 -48 50264300;-1105832902553 -48 50264299;-22766816263 -43 50264297;-319513965599 -49 5\
    0264296;3165215565233 -51 50264295;-4999916831703 -50 50264199;-196058230657 -48 50264136;\
    21453863843 -42 50264135;-116039883807 -45 50264103;1472283678053 -49 50263119;-5955331446\
    539 -51 50263117;-6227148616557 -51 50263116;5465634060797 -51 50263115;1110812376223 -49 \
    50263113;2125943002255 -51 50263112;730482607723 -49 50263111;-58616817785 -49 50263108;-1\
    05226515435 -46 50263107;910760250705 -48 50263106;-2236063011313 -49 50263042;-4713716953\
    889 -51 50262095;4091552047555 -50 50262093;946892272107 -48 50262092;7742064913275 -51 50\
    262091;2077665603701 -51 50262089;2854830776299 -51 50262088;-1364261958815 -50 50262087;1\
    211112214271 -48 50262084;509025713431 -50 50262083;3257901939451 -51 50262082;39850663067\
    93 -50 50066543;-2672868659767 -51 50066541;525203928059 -51 50066540;4922264543115 -51 50\
    066539;-1228247499561 -51 50066537;-1263697508103 -50 50066535;4350616090257 -51 50066534;\
    4209443011995 -50 50066532;-1301942674225 -50 50066531;-988130239733 -49 50066511;-1514042\
    4593665 -51 50066509;-5635565498835 -51 50066508;9619908398895 -51 50066507;558672308423 -\
    48 50066505;-1872213268773 -51 50066503;7857187839485 -51 50066502;596858538395 -49 500665\
    00;-3675978911481 -51 50066499;-5550035876621 -51 50066498;-2605712761819 -50 50066435;-98\
    38205473553 -51 50066434;-1699773833903 -50 50065519;-6127885068681 -51 50065517;-22274235\
    32985 -50 50065516;-2482935767415 -50 50065515;-2813079712365 -50 50065513;4417871987329 -\
    51 50065511;570964277907 -48 50065510;-15077661379015 -51 50065508;-1717474796485 -51 5006\
    5507;1762454007551 -51 50065487;13630720001751 -51 50065485;-1716628881021 -49 50065484;14\
    47321286867 -50 50065483;5220616130731 -51 50065481;997204061163 -51 50065479;-40701031094\
    07 -50 50065478;1915479374267 -49 50065476;-154515056377 -49 50065475;4648649099735 -51 50\
    065474;-130925284751 -50 50001007;2146657941833 -50 50001005;-8519759125185 -51 50001004;1\
    1094501230525 -51 50001003;6140264504001 -51 50001001;1886413871473 -51 50000999;911777307\
    6423 -51 50000996;-56513941685 -49 50000995;1093184188691 -51 50000975;1747505680601 -49 5\
    0000973;1857377912589 -50 50000972;221722889071 -48 50000971;-1782496861671 -49 50000969;-\
    332455426929 -50 50000967;1042840527493 -50 50000964;8604752794217 -51 50000963;6381875194\
    049 -51 50000962;157386448981 -51 50000899;2657993535357 -49 50000898;-7136017144245 -51 4\
    9999983;4219545215013 -51 49999981;4986076253949 -50 49999980;10785420635173 -51 49999979;\
    2426124621949 -49 49999977;-205305403925 -50 49999975;-716866444665 -51 49999972;-44267730\
    90411 -51 49999971;-859667552765 -48 49999951;-1437810209685 -50 49999949;-5947690496643 -\
    51 49999948;4373788663847 -50 49999947;-5102118691587 -51 49999945;1030506631415 -50 49999\
    943;-53903384489 -50 49999940;1340355131195 -51 49999939;4278070455287 -50 49999938;425411\
    262649 -51 49935439;-1151636868573 -51 49935437;4636395656903 -51 49935436;1346918082597 -\
    51 49935435;85271311357 -46 49935433;1865782147527 -50 49935430;-1742156236249 -50 4993542\
    8;4669091126751 -50 49935427;-2420599771521 -51 49935426;-45802333755 -50 49935362;2195078\
    718365 -50 49934415;9094504633329 -51 49934413;2367003924487 -50 49934412;-4329531892893 -\
    51 49934411;1200743102709 -50 49934409;-348168606709 -50 49934406;-112544383489 -51 499344\
    04;-6792716320899 -51 49934403;-10607371311515 -51 49934402;903554346829 -51 49869903;-590\
    9487139637 -51 49869901;2128754226159 -50 49869900;869788424923 -50 49869899;283277147827\
    5 -51 49869897;-6254775071745 -51 49869892;2361932557141 -50 49869891;1036696633231 -51 49\
    869890;7248471342009 -51 49869826;4978565413813 -50 49868879;929753756371 -51 49868877;-10\
    838325036251 -51 49868876;-1169850821545 -51 49868875;-17783614444369 -51 49868873;-141969\
    02070175 -51 49868868;-6656191817089 -50 49868867;6328114737823 -51 49868866;-768763668728\
    3 -51 49804367;-2457814227791 -51 49804365;307778971371 -49 49804364;-1853484934033 -49 49\
    804363;-795038119739 -48 49804360;8542885207821 -51 49804359;-394773197559 -51 49804358;11\
    47304249231 -49 49804356;7024497166657 -51 49804355;-1953703173641 -50 49804354;-436736333\
    9519 -51 49804290;5087326795515 -51 49803343;10644836737291 -51 49803338;-10609145574329 -\
    51 49803336;857122142715 -50 49803335;-693573626629 -49 49803334;1683155507373 -49 4980333\
    2;-7272588916047 -51 49803331;-6379048193773 -50 49803330;-554745158225 -50 49738831;-4923\
    806291307 -51 49738829;2995766408035 -50 49738828;-1631834936681 -51 49738827;492074160059\
    3 -51 49738824;-6112718979439 -51 49738823;-1362873585707 -51 49738820;-404622359639 -48 4\
    9738819;-196173576119 -49 49738818;1587221147215 -51 49738754;307556947489 -48 49737807;-6\
    816697812297 -51 49737802;7668937125805 -51 49737800;6719748513063 -50 49737799;-174951769\
    67423 -51 49737796;-505720512781 -49 49737795;9072565975303 -50 49737794;13888958909353 -5\
    1 49280079;-1718973977585 -51 49280077;-9190096059773 -51 49280076;-7017492029605 -51 4928\
    0075;-3880293849721 -51 49280073;5256282790125 -51 49280072;-222438459729 -49 49280071;-56\
    82209194913 -51 49280070;-10906529201 -46 49280068;-3129339033793 -50 49280067;-3766881609\
    197 -51 49280066;-7229281838589 -51 49280002;-5549970181653 -51 49279055;-14247491580455 -\
    51 49279049;51360971651 -45 49279048;267214383399 -48 49279047;-116039883807 -45 49279046;\
    -22766816263 -43 49279044;-319513965599 -49 49279043;3165215565233 -51 49279042;1472283678\
    053 -49 49214543;-5955331446539 -51 49214541;-6227148616557 -51 49214540;5465634060797 -5\
    1 49214539;1110812376223 -49 49214537;2125943002255 -51 49214536;730482607723 -49 49214535\
    \x3b-58616817785 -49 49214532;-105226515435 -46 49214531;910760250705 -48 49214530;-223606\
    3011313 -49 49214466;-4713716953889 -51 49213519;10260769698811 -51 49213513;1042996895315\
    5 -51 49213512;5013540995645 -51 49213511;1211112214271 -48 49213508;509025713431 -50 4921\
    3507;3257901939451 -51 49213506;1375285595797 -51 45611119;3537344088873 -51 45611115;-483\
    722925953 -48 45611114;534731655763 -49 45611112;-2911485619531 -51 45611111;-133985195123\
    17 -51 45611110;8033551802047 -51 45611109;-6718598143817 -51 45611107;-5624201241123 -50 \
    45611087;12664170320271 -51 45611083;2432135419633 -49 45611082;202039034125 -48 45611080;\
    2921626295937 -50 45611079;2097333033683 -50 45611078;-636920577387 -49 45611077;-39057097\
    89315 -51 45611075;86391177031 -48 45611074;-6333399394521 -50 45611043;5410508145135 -51 \
    45611042;34970585815 -51 45609071;-139506322287 -50 45609067;-830252591635 -48 45609066;10\
    373883979605 -51 45609064;-396047556823 -48 45609063;-4756464395817 -51 45609062;431692527\
    9045 -50 45609061;2024471334217 -51 45609059;-7783305966647 -51 45609039;-522610537485 -4\
    8 45609035;-1612695237957 -50 45609034;419869304017 -51 45609032;1221030552983 -50 4560903\
    1;-3894511203389 -51 45609030;-2110385592725 -51 45609029;-5246383156971 -51 45609027;1466\
    008829875 -51 45609026;417903546713 -49 45545583;-1722009519 -46 45545579;-8015370183275 -\
    51 45545578;1029509860209 -51 45545576;-5777204023379 -50 45545575;-662584535031 -48 45545\
    573;3889851515293 -50 45545571;2027873047793 -49 45545551;6685375178623 -50 45545547;19244\
    2081121 -47 45545546;-2740879863803 -51 45545544;1142660273257 -51 45545543;-667234939681\
    1 -50 45545541;2296640545465 -51 45545539;7344254439669 -51 45545538;1889232946663 -48 455\
    45507;-2438930885841 -51 45545506;6424506162601 -51 45543535;15778637468727 -51 45543531;-\
    1648934928605 -50 45543530;-1000735892193 -51 45543528;2937794983861 -50 45543527;-3754951\
    81153 -51 45543525;2620440477593 -51 45543523;-923361596375 -50 45543503;-16043469458629 -\
    51 45543499;-7739687404793 -51 45543498;-2581611377955 -50 45543496;-2538807314323 -51 455\
    43495;-1707412273637 -48 45543493;6223682205291 -51 45543491;-807014833183 -47 45543490;39\
    85066306793 -50 45086831;-1228247499561 -51 45086829;-1263697508103 -50 45086827;-26728686\
    59767 -51 45086825;525203928059 -51 45086824;4922264543115 -51 45086823;4350616090257 -51 \
    45086822;4209443011995 -50 45086820;-1301942674225 -50 45086819;558672308423 -48 45086767;\
    -988130239733 -49 45086765;-1872213268773 -51 45086763;-5635565498835 -51 45086761;-151404\
    24593665 -51 45086760;7857187839485 -51 45086759;9619908398895 -51 45086758;-367597891148\
    1 -51 45086756;-1411995685029 -50 45086755;-9838205473553 -51 45086754;-5550035876621 -51 \
    45086753;-2813079712365 -50 45082767;-1699773833903 -50 45082765;4417871987329 -51 4508276\
    3;-2227423532985 -50 45082761;-6127885068681 -51 45082760;570964277907 -48 45082759;-24829\
    35767415 -50 45082758;-1717474796485 -51 45082756;-15077661379015 -51 45082724;52206161307\
    31 -51 45082671;1762454007551 -51 45082669;997204061163 -51 45082667;-1716628881021 -49 45\
    082665;13630720001751 -51 45082664;-4070103109407 -50 45082663;1447321286867 -50 45082662;\
    -154515056377 -49 45082660;1915479374267 -49 45082659;4648649099735 -51 45082657;614026450\
    4001 -51 44954767;-8519759125185 -51 44954765;2146657941833 -50 44954763;-130925284751 -5\
    0 44954761;1886413871473 -51 44954760;11094501230525 -51 44954758;-56513941685 -49 4495475\
    6;157386448981 -51 44954724;9117773076423 -51 44954692;-1782496861671 -49 44954639;1857377\
    912589 -50 44954637;1747505680601 -49 44954635;1093184188691 -51 44954633;-332455426929 -5\
    0 44954632;221722889071 -48 44954630;8604752794217 -51 44954628;2657993535357 -49 44954627\
    \x3b1042840527493 -50 44954626;6381875194049 -51 44954624;2426124621949 -49 44946575;49860\
    76253949 -50 44946573;4219545215013 -51 44946571;-7136017144245 -51 44946569;-20530540392\
    5 -50 44946568;10785420635173 -51 44946566;-4426773090411 -51 44946564;-716866444665 -51 4\
    4946500;-5102118691587 -51 44946447;-5947690496643 -51 44946445;-1437810209685 -50 4494644\
    3;-859667552765 -48 44946441;1030506631415 -50 44946440;4373788663847 -50 44946438;1340355\
    131195 -51 44946436;-53903384489 -50 44946434;4278070455287 -50 44946432;-7418065797083 -5\
    1 43513935;3730934594475 -50 43513930;17570532965599 -51 43513928;2900562532177 -51 435139\
    27;-3998440045679 -51 43513926;-2719767653551 -50 43513925;1533981158841 -51 43513923;9384\
    952646673 -51 43513922;4350350546513 -51 43513890;-4537021743987 -51 43511887;113352769851\
    9 -51 43511882;-4060512496465 -51 43511880;-3758748928171 -50 43511879;-2086172840629 -51 \
    43511878;233583494137 -48 43511877;-448600863943 -50 43511875;-4217534374325 -51 43511874;\
    -115395681609 -49 43448399;-2298252143353 -49 43448394;-7046422096685 -51 43448392;-516302\
    5532557 -51 43448391;-2169479886019 -51 43448389;-12720979897691 -51 43448387;111274644065\
    55 -51 43448386;-734500446737 -49 43448354;85271311357 -46 42989615;425411262649 -51 42989\
    613;4636395656903 -51 42989609;2579927426481 -51 42989607;1346918082597 -51 42989606;46690\
    91126751 -50 42989604;-446989642501 -48 42989602;-2420599771521 -51 42989601;219507871836\
    5 -50 42973263;1200743102709 -50 42973261;-348168606709 -50 42973257;2367003924487 -50 429\
    73256;-4329531892893 -51 42973255;9094504633329 -51 42973254;-6792716320899 -51 42973251;-\
    10607371311515 -51 42973250;-112544383489 -51 42973218;-795038119739 -48 40892463;42762426\
    0269 -50 40892459;-2457814227791 -51 40892457;836342687925 -51 40892455;-1853484934033 -4\
    9 40892454;1147304249231 -49 40892452;1328566913569 -50 40892450;-1953703173641 -50 408924\
    49;-5159658746171 -50 40884271;2061797334575 -51 40884268;5087326795515 -51 40884267;10644\
    836737291 -51 40884265;-693573626629 -49 40884264;-289828081987 -51 40884263;-34755304914\
    5 -51 40884262;1683155507373 -49 40884260;-7272588916047 -51 40884258;-6379048193773 -50 4\
    0884257;4920741600593 -51 40630319;-6112718979439 -51 40630316;-554745158225 -50 40630315;\
    -4923806291307 -51 40630313;2995766408035 -50 40630311;-1631834936681 -51 40630310;-136287\
    3585707 -51 40630308;1587221147215 -51 40630307;-404622359639 -48 40630306;-196173576119 -\
    49 40630305;2655606649585 -50 40622127;2977125471423 -51 40622124;307556947489 -48 4062212\
    3;-6816697812297 -51 40622121;2357723826635 -51 40622119;10462371554703 -51 40622118;-1749\
    5176967423 -51 40622116;-505720512781 -49 40622114;9072565975303 -50 40622113;90355434682\
    9 -51 40498255;2128754226159 -50 40498252;869788424923 -50 40498251;2832771478275 -51 4049\
    8249;-5909487139637 -51 40498246;7248471342009 -51 40498244;2361932557141 -50 40498243;103\
    6696633231 -51 40498242;-6254775071745 -51 40498178;4978565413813 -50 40481871;-1083832503\
    6251 -51 40481868;-1169850821545 -51 40481867;-17783614444369 -51 40481865;929753756371 -5\
    1 40481862;-6656191817089 -50 40481859;6328114737823 -51 40481858;-14196902070175 -51 4048\
    1794;3537344088873 -51 7338060;1375285595797 -51 7338059;-483722925953 -48 7338057;-133985\
    19512317 -51 7338056;534731655763 -49 7338055;-2911485619531 -51 7338054;8033551802047 -5\
    1 7338052;-6333399394521 -50 7338051;-6718598143817 -51 7338050;1415767838025 -51 7338027;\
    2432135419633 -49 7338025;2905489170183 -50 7338023;2921626295937 -50 7338022;-63692057738\
    7 -49 7338020;376199588955 -49 7338018;86391177031 -48 7338017;-139506322287 -50 7329868;3\
    4970585815 -51 7329867;-830252591635 -48 7329865;-4756464395817 -51 7329864;1037388397960\
    5 -51 7329863;-396047556823 -48 7329862;4316925279045 -50 7329860;2024471334217 -51 732985\
    8;-522610537485 -48 7329836;-7783305966647 -51 7329835;-1612695237957 -50 7329833;-3894511\
    203389 -51 7329832;419869304017 -51 7329831;1221030552983 -50 7329830;-2110385592725 -51 7\
    329828;-5246383156971 -51 7329826;1466008829875 -51 7329825;-8015370183275 -51 7074892;102\
    9509860209 -51 7074891;-1722009519 -46 7074889;417903546713 -49 7074887;-5777204023379 -5\
    0 7074886;1889232946663 -48 7074884;-662584535031 -48 7074883;3889851515293 -50 7074882;19\
    2442081121 -47 7074828;-2740879863803 -51 7074827;6685375178623 -50 7074825;2027873047793 \
    -49 7074823;1142660273257 -51 7074822;-2438930885841 -51 7074820;-6672349396811 -50 707481\
    9;2296640545465 -51 7074818;7344254439669 -51 7074816;-1648934928605 -50 7058508;-10007358\
    92193 -51 7058507;15778637468727 -51 7058505;6424506162601 -51 7058503;2937794983861 -50 7\
    058502;-375495181153 -51 7058499;2620440477593 -51 7058498;-7739687404793 -51 7058444;-258\
    1611377955 -50 7058443;-16043469458629 -51 7058441;-923361596375 -50 7058439;-253880731432\
    3 -51 7058438;-1707412273637 -48 7058435;6223682205291 -51 7058434;-807014833183 -47 70584\
    32;-7418065797083 -51 3143723;3463429143271 -51 3143720;17570532965599 -51 3143719;2900562\
    532177 -51 3143718;-1089184760589 -51 3143715;1533981158841 -51 3143714;9384952646673 -51 \
    3143713;-4537021743987 -51 3127339;-2086172840629 -51 3127337;1133527698519 -51 3127336;-4\
    060512496465 -51 3127335;-3758748928171 -50 3127334;233583494137 -48 3127331;-44860086394\
    3 -50 3127330;-4217534374325 -51 3127329;-115395681609 -49 2619435;-2298252143353 -49 2619\
    432;-7046422096685 -51 2619431;-5163025532557 -51 2619430;-734500446737 -49 2619428;-21694\
    79886019 -51 2619427;-12720979897691 -51 2619426;11127464406555 -51 2619425;2910209172139 \
    -51 27023242822713344;7280241249165 -51 27023242822684672;-409184011065 -47 27023242822681\
    088;-1812276427687 -50 27023242822680640;-2881513834077 -51 27023242822680584;228565756259\
    5 -51 27023242818519040;-1761018276601 -51 27023242818490368;11932624766207 -51 2702324281\
    8486784;-818124685649 -49 27023242818486336;-3361127619713 -50 27023242818486280;-10299353\
    745199 -51 27023242816421888;-540061168665 -48 27023242816393216;-12500192802185 -51 27023\
    242816389632;-4608082242749 -51 27023242816389184;-126417754311 -50 27023242816389128;-379\
    648628637 -49 27023242814324736;76006369867 -50 27023242814296064;639185945159 -51 2702324\
    2814292480;-2749631876857 -50 27023242814292032;-9178251215295 -51 27023242814291976;79579\
    30820705 -50 27023242810130432;22718992677141 -51 27023242810101760;17294095761 -46 270232\
    42810098176;-37949093767 -51 27023242810097728;249387026731 -48 27023242810097672;-1346815\
    58669 -50 27023242808033280;374703990495 -48 27023242808004608;-9107964616425 -51 27023242\
    808000576;-7807127183271 -51 27023242808000520;59923577115 -45 27023242805907456;350779638\
    1825 -51 27023242805903872;645786234335 -51 27023242805903424;-35296340367 -48 27023242805\
    903368"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 8 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ)
    orbit (8 : Fin 339) 8 331 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (8 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (8 : Fin 339) 8 64 267 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (8 : Fin
      339) 72 64 203 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (8 : Fin
      339) 136 64 139 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (8 : Fin
      339) 200 64 75 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (8 : Fin
      339) 264 64 11 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq, part320_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 8 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 8 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows008Count001

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows009Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 9 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "16161093626947 -51 664;-79707\
    16842093 -51 665;10301246718039 -51 668;5794822201105 -51 669;-5102648848075 -51 670;-3241\
    609365513 -50 673;-5013944877573 -51 674;6542662944201 -51 671;-1020078014661 -50 672;-788\
    5862700869 -51 675;7640992160403 -51 676;477484797043 -48 677;-3107685510811 -50 678;10884\
    52547735 -48 681;-12483735427695 -51 682;17113322354541 -51 679;288557051563 -47 680;82090\
    17511315 -51 683;-2294220596287 -51 684;-7461712706585 -51 687;15404389592613 -51 688;4613\
    072445241 -51 685;-5143598564195 -51 686;14534888096829 -51 689;13870462483237 -51 690;295\
    3029599607 -49 691;-3430210164973 -51 692;-3742344679197 -50 693;-1577928548057 -49 695;10\
    488553301675 -51 694;1427321520271 -51 696;2993858395889 -50 697;2637147031075 -51 699;279\
    6651693995 -51 698;138540891487 -48 700;23826139118989 -51 701;-3597108413729 -50 702;-486\
    323585947 -49 748;-385075425567 -51 749;472699292171 -50 746;-10943902642359 -51 747;-6658\
    28870363 -47 750;-12205954666043 -51 751;34797218685 -51 754;-8549947467995 -51 755;674509\
    6383631 -51 752;-8943300960047 -51 753;-28950224241 -47 756;388075750679 -48 757;-25913551\
    23863 -50 758;-3963001063503 -51 759;-3419637512231 -49 760;-335278522895 -46 762;-4577314\
    468699 -51 761;-10254305840667 -51 763;95309525143 -50 764;-2125370374559 -51 766;-9389903\
    368287 -51 765;-1605846048579 -50 767;-1151182984765 -48 768;-6828628774385 -51 769;-96247\
    06654639 -51 771;-2247794987521 -50 770;-478543309981 -49 772"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (9 : Fin 339) 9 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (9 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (9 : Fin 339)) 4503599627370496 true 9 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-2528455475471 -50 774;-772362991\
    4345 -51 773;4352747877209 -51 775;264693131893 -46 776;7185597508327 -50 777;8902707737573 -5\
    1 778;-328009548105 -50 780;5479361601283 -51 779;426374078403 -51 781;-7589743700655 -50 782;\
    -7621641059799 -50 784;12328116407817 -51 783;-772333555331 -49 785;-1498920851715 -50 786;-36\
    38422718985 -51 787;-1202917567063 -49 788;2355226217567 -50 705;-1349976311073 -51 706;-10931\
    04282323 -49 703;-11033942506923 -51 704;1365726394401 -49 707;892729617419 -48 708;-878041708\
    837 -48 711;1697988564963 -49 712;-859755271829 -50 709;5252746685295 -51 710;8991901211453 -5\
    1 713;-4887418728797 -50 714;-259760116831 -49 715;-1004197824063 -48 716;6319717962699 -50 71\
    7;-4814358075825 -51 719;1463123496119 -51 718;20103096315213 -51 720;-2322670705561 -50 721;-\
    6452756573515 -51 723;3766196762527 -51 722;8079410852829 -51 724;-5685548364835 -50 725;-4721\
    39950825 -48 726;1474306869719 -51 728;-8283458556143 -51 727;-744846589489 -49 729;3130741382\
    741 -49 731;-2769612735547 -51 730;-2709836363779 -51 732;5674507374041 -50 733;-278184431871\
    7 -51 734;-655730888697 -49 735;492099710763 -51 737;-10605225262465 -51 736;1549701807947 -4\
    9 738;-135190028001 -49 739;655802261205 -51 741;-15629829547713 -51 740;-6353139463571 -50 74\
    2;-2074527497977 -50 743;-339265773347 -51 744;-15097304188327 -51 745;-3297698639815 -51 790;\
    -1198109409437 -50 789;-513925825381 -47 791;-13844995600867 -51 793;1017983747279 -49 792"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (9 : Fin 339) 73 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (9 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (9 : Fin 339)) 4503599627370496 true 73 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "4740644019045 -50 794;4005015\
    934983 -51 795;11515494438235 -51 797;3957333805769 -50 796;-357669617165 -48 799;-1682597\
    52223 -48 798;4755722930541 -51 800;6007969010061 -51 801;-1581234624275 -49 803;-40652051\
    1799 -48 802;-5046613701459 -50 804;-1736277059709 -50 805;414494570045 -49 807;8442808409\
    15 -51 806;3159537191061 -50 809;-2564334556479 -51 808;1038728169309 -51 810;-32698709660\
    91 -51 812;3748366771577 -51 811;4402148253047 -51 813;2356738771951 -51 814;222468049906\
    7 -51 815;12146342678641 -51 817;93687348405 -45 816;8137138018829 -51 819;3182110198253 -\
    50 818;8972308391811 -51 820;-7456960182279 -50 821;-1938657954543 -51 823;2410846564031 -\
    50 822;4096932984201 -51 824;178491898743 -49 825;-1428243920525 -51 826;-5556406495431 -5\
    1 828;-4100368150487 -51 827;-7931624358183 -51 831;-3001368485619 -49 832;-6965166950643 \
    -51 829;2500287304293 -51 830;-961940664783 -49 833;1141350745275 -50 834;-1980091151583 -\
    48 837;-886765694581 -51 838;6716693660955 -50 835;-2395600432821 -50 836;-331174050089 -4\
    6 839;-3513188236027 -49 840;-2666246559415 -49 841;5651687870907 -51 842;-19530931640659 \
    -51 843;6922077777783 -51 845;9066995895377 -51 844;905448302837 -50 846;-1970464199357 -4\
    9 847;-89353683741 -46 849;-4817174380461 -50 848;-4416032692795 -51 850;1203749341489 -5\
    1 851;-1134572449515 -49 852;-2019167475439 -50 854;17555231401227 -51 853;15096340900385 \
    -51 855;928169264547 -50 857;-418269021399 -48 856"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (9 : Fin 339) 137 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (9 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (9 : Fin 339)) 4503599627370496 true 137 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-15796420325265 -51 858;929153669\
    9413 -51 859;382754712019 -48 860;7180838196563 -51 861;967825408683 -51 863;-1600415182161 -5\
    0 862;-6846513328797 -51 864;-1035812223899 -48 865;-1057784834455 -50 867;-2316561361791 -51 \
    866;1495074321497 -50 868;-615344308499 -47 869;605920348195 -50 870;-3581286693397 -50 871;-5\
    306711729525 -50 913;-7849009543889 -51 912;3856487980523 -51 914;11129010573637 -51 916;-1183\
    2756734115 -51 915;3410070498273 -50 917;-1583975487821 -49 918;-25211800453485 -51 919;-15568\
    008293163 -51 920;3843773276071 -51 922;5354217391313 -51 921;-793039805341 -49 923;-876341717\
    409 -47 924;6144544950399 -51 926;-3270509865673 -51 925;-9644918086429 -51 927;-308166491727\
    1 -50 928;-15055372695773 -51 929;9263982942261 -51 930;-16909318595731 -51 932;250716713263 -\
    47 931;7178078444983 -51 933;-2126055748891 -51 935;-496878058635 -49 934;-670565569103 -49 93\
    6;1519987586543 -49 937;10493147493845 -51 938;4276957648793 -51 939;18984566710405 -51 940;85\
    03393332557 -51 942;1502667303417 -50 941;-9802432624997 -51 943;10714710043987 -51 944;-14919\
    755034915 -51 946;127153403415 -47 945;29900542079 -49 947;-1894177925839 -51 948;-67449700463\
    63 -51 949;2127658340367 -50 950;-2208561025495 -50 951;2605123748649 -50 873;16572739885207 -\
    51 872;16274314713941 -51 874;323170370155 -51 876;10703619827 -42 875;310033972573 -50 877;-7\
    389830486317 -51 878;11927443765047 -51 879;1522600721719 -47 880;4687270977847 -51 882"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (9 : Fin 339) 201 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (9 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (9 : Fin 339)) 4503599627370496 true 201 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-5079768809919 -50 881;6010640197\
    81 -48 883;-1669257991341 -50 884;1835491059619 -51 886;1324322579717 -48 885;-171910219341 -4\
    9 887;-5158904026973 -51 888;9502808743171 -50 889;12341252971153 -51 890;-629879650783 -51 89\
    2;-435656427759 -49 891;-2415095089771 -51 893;6975420023459 -51 895;251792134767 -50 894;-444\
    9427286947 -51 896;2490184781965 -50 897;-9112325586995 -51 898;5514818203623 -51 899;-1170303\
    7581809 -51 900;-2426978422187 -50 902;27241922253 -44 901;-2764692020447 -50 903;15661131662\
    5 -49 904;564209044809 -49 906;4771282971435 -51 905;-89829201491 -46 907;3274171149647 -50 90\
    8;-2161347604257 -51 909;-812765402487 -48 910;-2141651634645 -49 911;-336889007727 -46 953;64\
    26053328007 -50 952;-4279563197215 -49 954;-2898024519515 -51 956;2270611488851 -50 955;-19254\
    06622655 -50 957;7003905814447 -51 958;-6555951861781 -51 960;7406909258755 -50 959;3478874973\
    03 -51 961;-3374384228531 -50 963;-328488716871 -50 962;2518358445427 -50 964;-2225665055529 -\
    49 965;-1602969808131 -48 967;-11489548137011 -51 966;6507638572513 -51 968;78843451799 -45 96\
    9;5418363270921 -50 971;7732536901137 -50 970;2530164769123 -51 972;1783333185775 -50 974;-259\
    138230117 -48 973;-3733520355137 -50 975;617098028525 -46 977;-3447650322697 -50 976;253742950\
    3859 -51 978;-931964899007 -50 979;-972081309135 -50 980;181339488581 -50 982;2663651327235 -4\
    9 981;-2351841808229 -51 983;12012555022135 -51 985;8108885472359 -51 984"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (9 : Fin 339) 265 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (9 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (9 : Fin 339)) 4503599627370496 true 265 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "1201682402635 -51 986;21745313785\
    51 -49 987;-1988224356295 -50 989;17416862597365 -51 988;3836221393413 -51 990;-208024385743 -\
    46 991;2682418472431 -50 992;10542832421143 -51 994;926289224181 -50 993;6641845327137 -51 995"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (9 : Fin 339) 329 10 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (9 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (9 : Fin 339)) 4503599627370496 true 329 10 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2682418472431 -50 27039119511130112;3\
    836221393413 -51 27039119509032960;-1988224356295 -50 27039119506932224;17416862597365 -5\
    1 27039119504835072;1201682402635 -51 27039119502741504;12012555022135 -51 270391195006443\
    52;8108885472359 -51 27039119498547200;6641845327137 -51 27039119364329472;10542832421143 \
    -51 27039119232208896;926289224181 -50 27039119230111744;-208024385743 -46 270391191021818\
    88;2174531378551 -49 27039119095894016;-3733520355137 -50 27039115079843841;92793847815 -5\
    0 27039115075649537;1783333185775 -50 27039115073552385;-259138230117 -48 2703911506516377\
    7;6507638572513 -51 27039114945626176;2530164769123 -51 27039114939367424;-1602969808131 -\
    48 27039114939334720;10054907944981 -50 27039114939334657;5418363270921 -50 27039114937237\
    512;2518358445427 -50 27039114930978816;-11489548137011 -51 27039114930946112;187965233177\
    3 -50 27039114930946049;-3374384228531 -50 27039114928881664;7732536901137 -50 27039114928\
    848904;-328488716871 -50 27039114926751808;-931964899007 -50 27039114807214592;-9720813091\
    35 -50 27039114796728321;-2225665055529 -49 27039114792566784;78843451799 -45 270391147925\
    34080;-6744970046363 -51 27036986858569728;-2208561025495 -50 27036986856472576;2127658340\
    367 -50 27036986852278272;29900542079 -49 27036986850152448;127153403415 -47 2703698684805\
    5296;-9802432624997 -51 27036986841792512;1502667303417 -50 27036986839695360;-21416516346\
    45 -49 27036986724352000;-2161347604257 -51 27036986722254848;-812765402487 -48 2703698671\
    8060544;564209044809 -49 27036986715963392;-14919755034915 -51 27036986715934720;-89829201\
    491 -46 27036986713866240;-1894177925839 -51 27036986713837568;3274171149647 -50 270369867\
    11740416;4771282971435 -51 27036986709643264;3649436488183 -51 27036986707574784;518532600\
    3093 -51 27036986705477632;156611316625 -49 27036986703380480;27241922253 -44 270369867012\
    83328;18984566710405 -51 27036847808970816;250716713263 -47 27036847806874112;717807844498\
    3 -51 27036847672656384;9263982942261 -51 27036847339241472;4276957648793 -51 270368473392\
    08768;-3270509865673 -51 27036847337144320;-496878058635 -49 27036847337112064;-9644918086\
    429 -51 27036847332950016;-15055372695773 -51 27036847328727040;5354217391313 -51 27036847\
    322464256;10493147493845 -51 27036847272099904;1519987586543 -49 27036847270003200;-308166\
    4917271 -50 27036847261618176;-876341717409 -47 27036847255355392;-8769599123257 -50 27036\
    847204991040;-670565569103 -49 27036847202894336;-11703037581809 -51 27036847202893888;-24\
    15095089771 -51 27036847198699584;2490184781965 -50 27036847196602432;6144544950399 -51 27\
    036847194509312;6975420023459 -51 27036847194505280;-4449427286947 -51 27036847190310976;-\
    793039805341 -49 27036847188246528;5514818203623 -51 27036847188213824;-9112325586995 -51 \
    27036847186116672;-435656427759 -49 27036847184019520;1835491059619 -51 27036847068708864;\
    12341252971153 -51 27036847068680192;-2126055748891 -51 27036847068676608;-171910219341 -4\
    9 27036847064485888;4265522126959 -50 27036847054028800;9502808743171 -50 2703684705400012\
    8;-1669257991341 -50 27036847051931648;-5158904026973 -51 27036847051902976;601064019781 -\
    48 27036847049834496;1324322579717 -48 27036847049805824;251792134767 -50 2703684704980179\
    2;-5079768809919 -50 27036847045611520;-3581286693397 -50 27035887212724224;605920348195 -\
    50 27035887210627072;-1057784834455 -50 27035887204306944;-3427680146495 -50 2703588720011\
    2640;-2316561361791 -51 27035887198015488;967825408683 -51 27035887195947008;-151330111199\
    89 -51 27035887191752704;-1600415182161 -50 27035887189655552;-5556406495431 -51 270347877\
    01096448;-1382153017753 -49 27034787694804992;4096932984201 -51 27034787692707840;-1224690\
    359571 -51 27034787688484864;2410846564031 -50 27034787686387712;8972308391811 -51 2703478\
    7684319232;-6776782345729 -51 27034787680124928;3182110198253 -50 27034787678027776;121463\
    42678641 -51 27034513091596288;93687348405 -45 27034513087401984;2224680499067 -51 2703451\
    3085304832;1038728169309 -51 27034513083207680;3159537191061 -50 27034513079013376;-256433\
    4556479 -51 27034513076916224;4402148253047 -51 27034513009807360;2356738771951 -51 270345\
    12942698496;414494570045 -49 27034512823189504;844280840915 -51 27034512818995200;-1736277\
    059709 -50 27034512816898048;-5046613701459 -50 27034512814800896;-1581234624275 -49 27034\
    512810606592;-3269870966091 -51 27034512810577920;-406520511799 -48 27034512808509440;3748\
    366771577 -51 27034512808480768;4755722930541 -51 27034512806412288;6007969010061 -51 2703\
    4512804315136;-357669617165 -48 27034512802217984;-168259752223 -48 27034512800120832;3827\
    54712019 -48 27034373773591040;-2019167475439 -50 27034373769396736;17555231401227 -51 270\
    34373767299584;7180838196563 -51 27034373700190720;15096340900385 -51 27034373498864128;92\
    91536699413 -51 27034373431755264;1203749341489 -51 27034373303861248;-89353683741 -46 270\
    34373299666944;928169264547 -50 27034373299634688;-4817174380461 -50 27034373297569792;-41\
    8269021399 -48 27034373297537536;-1134572449515 -49 27034373295472640;-4416032692795 -51 2\
    7034373289181184;-1970464199357 -49 27034373287084032;6922077777783 -51 27034373284986880;\
    9066995895377 -51 27034373282889728;-15796420325265 -51 27034373163319808;905448302837 -5\
    0 27034373148672000;-3502925748007 -51 27030318850506816;-4279563197215 -49 27030318848409\
    664;-590873523831 -47 27030318844215304;-336889007727 -46 27030318842118208;4838760373803 \
    -49 27030318835826696;6426053328007 -50 27030318833729600;7003905814447 -51 27030318699511\
    872;-1202917567063 -49 27025991670988800;-3638422718985 -51 27025991668891648;-77233355533\
    1 -49 27025991666794496;-1498920851715 -50 27025991664668672;12328116407817 -51 2702599166\
    2571520;426374078403 -51 27025991658405888;-7589743700655 -50 27025991656308736;5479361601\
    283 -51 27025991654211584;-7718284980837 -50 27025991601782784;-6353139463571 -50 27025991\
    599685632;-3493252734749 -51 27025991595491328;-7621641059799 -50 27025991595462656;-15629\
    829547713 -51 27025991593365504;1549701807947 -49 27025991591297024;-704679497451 -51 2702\
    5991587102720;-10605225262465 -51 27025991585005568;-11832756734115 -51 27025923421241352;\
    -7849009543889 -51 27025923419144256;-15568008293163 -51 27025923352035392;3410070498273 -\
    50 27025923219914760;3856487980523 -51 27025923217817664;-25211800453485 -51 2702592308359\
    9936;323170370155 -51 27025922951479360;11129010573637 -51 27025922951479304;-67539699521\
    9 -48 27025922949382208;1522600721719 -47 27025922947285056;310033972573 -50 2702592294518\
    7904;16274314713941 -51 27025922943090752;11927443765047 -51 27025922938896448;1070361982\
    7 -42 27025922936799240;16572739885207 -51 27025922934702144;-1583975487821 -49 2702592288\
    2273344;-7389830486317 -51 27025922867593280;4740644019045 -50 27025920803995712;-51392582\
    5381 -47 27025920801898560;11515494438235 -51 27025920799801408;-13844995600867 -51 270259\
    20797704200;-3297698639815 -51 27025920795607104;3957333805769 -50 27025920791412800;10179\
    83747279 -49 27025920789315592;-1198109409437 -50 27025920787218496;4005015934983 -51 2702\
    5920653000768;-478543309981 -49 27025715115328000;-2247794987521 -50 27025715113230848;890\
    2707737573 -51 27025715046121984;7185597508327 -50 27025714911904256;-744846589489 -49 270\
    25714846892544;-1018799973115 -48 27025714844795392;-655730888697 -49 27025714842698240;-2\
    781844318717 -51 27025714838503936;-8283458556143 -51 27025714836406784;264693131893 -46 2\
    7025714777686528;5674507374041 -50 27025714769297920;4352747877209 -51 27025714710577664;-\
    2709836363779 -51 27025714702189056;-1605846048579 -50 27025714645598208;-9389903368287 -5\
    1 27025714643501056;-7723629914345 -51 27025714643468800;-6828628774385 -51 27025714641403\
    904;-1151182984765 -48 27025714637209600;-2125370374559 -51 27025714635112448;313074138274\
    1 -49 27025714635080192;95309525143 -50 27025714633015296;-10254305840667 -51 270257146309\
    18144;-4577314468699 -51 27025714628820992;8079410852829 -51 27025714511380480;-6452756573\
    515 -51 27025714509283328;-2528455475471 -50 27025714509251072;-472139950825 -48 270257145\
    07186176;-5685548364835 -50 27025714502991872;3766196762527 -51 27025714500894720;-2769612\
    735547 -51 27025714500862464;-2322670705561 -50 27025714498797568;20103096315213 -51 27025\
    714496700416;-15543270808465 -51 27025714494603264;1463123496119 -51 27025714490408960;-88\
    6765694581 -51 27025437888610312;-3001368485619 -49 27025437886513216;-2395600432821 -50 2\
    7025437882318856;2500287304293 -51 27025437880221760;5651687870907 -51 27025437813112896;-\
    19530931640659 -51 27025437746004032;-3513188236027 -49 27025437613883400;1141350745275 -5\
    0 27025437611786304;388075750679 -48 27025358431719424;-8943300960047 -51 2702535842961868\
    8;-12205954666043 -51 27025358425427968;-10943902642359 -51 27025358423330816;-34196375122\
    31 -49 27025358289113088;-3963001063503 -51 27025358154895360;-4887418728797 -50 270253580\
    29066240;1697988564963 -49 27025358026969088;-8549947467995 -51 27025358026965504;89272961\
    7419 -48 27025358022774784;-27110183385 -45 27025358020677632;6319717962699 -50 2702535801\
    6483328;-1004197824063 -48 27025358012289024;5252746685295 -51 27025358010188288;-11033942\
    506923 -51 27025358008094720;-3597108413729 -50 27023792578527232;24934466250885 -51 27023\
    792574332928;2637147031075 -51 27023792572207104;2796651693995 -51 27023792570109952;74150\
    38312049 -51 27023792565944320;-1577928548057 -49 27023792563847168;10488553301675 -51 270\
    23792561750016;-3742344679197 -50 27023243091120128;-2294220596287 -51 27023243086925824;-\
    12483735427695 -51 27023243084828672;288557051563 -47 27023243082731520;2953029599607 -49 \
    27023243015622656;13870462483237 -51 27023242948513792;-3107685510811 -50 2702324282271334\
    4;7640992160403 -51 27023242818519040;-5013944877573 -51 27023242816421888;15404389592613 \
    -51 27023242816393216;-1020078014661 -50 27023242814324736;-5143598564195 -51 270232428142\
    96064;-5102648848075 -51 27023242812227584;5794822201105 -51 27023242810130432;-7970716842\
    093 -51 27023242805936128;477484797043 -48 22518543679496192;-3430210164973 -51 2251854367\
    9492608;-259760116831 -49 22518543679492160;-2591355123863 -50 22518543679492104;-26662465\
    59415 -49 22518543679492097;-7885862700869 -51 22518543677399040;14534888096829 -51 225185\
    43677395456;8991901211453 -51 22518543677395008;-28950224241 -47 22518543677394952;-331174\
    050089 -46 22518543677394945;-7461712706585 -51 22518543675298304;-3241609365513 -50 22518\
    543675294720;34797218685 -51 22518543675294272;-878041708837 -48 22518543675294216;-198009\
    1151583 -48 22518543675294209;4613072445241 -51 22518543673201152;6542662944201 -51 225185\
    43673197568;-859755271829 -50 22518543673197120;6745096383631 -51 22518543673197064;671669\
    3660955 -50 22518543673197057;10301246718039 -51 22518543671107584;8209017511315 -51 22518\
    543671104000;1365726394401 -49 22518543671103552;-665828870363 -47 22518543671103496;-9619\
    40664783 -49 22518543671103489;1088452547735 -48 22518543669006848;1382579045673 -50 22518\
    543669006344;-7931624358183 -51 22518543669006337;16161093626947 -51 22518543666913280;171\
    13322354541 -51 22518543666909696;-1093104282323 -49 22518543666909248;472699292171 -50 22\
    518543666909192;-6965166950643 -51 22518543666909185"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 9 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ)
    orbit (9 : Fin 339) 9 330 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (9 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (9 : Fin 339) 9 64 266 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (9 : Fin
      339) 73 64 202 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (9 : Fin
      339) 137 64 138 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (9 : Fin
      339) 201 64 74 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (9 : Fin
      339) 265 64 10 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq, part320_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 9 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 9 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows009Count001
