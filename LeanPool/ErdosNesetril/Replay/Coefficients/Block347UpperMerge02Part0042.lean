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
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.ZipColumns

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Block347UpperMerge02Part0042 -/
section
section
section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows336Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 336 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "14847022688861 -51 19371;4\
    737671065461 -50 19372;4739382043151 -51 19373;118446235349 -48 19374;-8460659655613 -51 1\
    9375;-3000624877675 -50 19376;-4200103004001 -50 19377;-1497987152037 -50 19378;6176449434\
    991 -51 19379;-1618083592521 -50 19380;-302750671861 -50 19381;-3179889539509 -51 19382;-8\
    252244276757 -51 19383;3929175665059 -51 19384;-2404364539785 -50 19385;12877507793577 -5\
    1 19374;547629481445 -49 19379;859885263871 -49 19380;2658555184849 -49 19381;-20246018955\
    29 -50 19375;8350832263251 -51 19376;9393104353773 -51 19377;10842300840759 -51 19378;-377\
    7406703703 -50 19382;-2036064283229 -50 19383;-3273552877277 -50 19384;1862696903887 -51 1\
    9385;-1368138864769 -50 19386;729990964311 -51 19387;-1726252789875 -51 19388;873344946479\
    3 -51 19389;3080149105185 -51 19390;-3963219651983 -51 19387;-7910559976727 -51 19388;-566\
    1333129099 -51 19389;-2244271520269 -49 19390;-165238342671 -46 19391;1239923435415 -51 19\
    392;4942672055103 -51 19393;-3189006332913 -50 19394"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-3189006332913 -50 19394;4942\
    672055103 -51 19393;1239923435415 -51 19392;-165238342671 -46 19391;-5896936975891 -51 19390;1\
    536058167847 -50 19389;-4818406383301 -50 19388;-404153585959 -48 19387;-1368138864769 -50 193\
    86;-2946032175683 -51 19385;-2617930089495 -51 19384;-12324372843215 -51 19383;-1073470294691\
    5 -51 19382;5014359697837 -50 19381;101686935221 -50 19380;8366967360771 -51 19379;78463265366\
    85 -51 19378;992898345771 -51 19377;2349582507901 -51 19376;-12509863446671 -51 19375;13825077\
    676369 -51 19374;4739382043151 -51 19373;4737671065461 -50 19372;14847022688861 -51 19371"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1536058167847 -50 534641999;-481840638330\
    1 -50 534641934;-404153585959 -48 534641930;-1368138864769 -50 534641871;-165238342671 -46 534\
    641866;-3189006332913 -50 534641738;-5896936975891 -51 534641679;4942672055103 -51 534641678;1\
    239923435415 -51 534641674;13825077676369 -51 469693585;7846326536685 -51 469693583;5014359697\
    837 -50 469693582;-2946032175683 -51 469693580;992898345771 -51 469693579;101686935221 -50 469\
    693578;8366967360771 -51 469693573;-2617930089495 -51 469693514;2349582507901 -51 469693513;-1\
    2324372843215 -51 469693509;-12509863446671 -51 469693508;-10734702946915 -51 469693444;473938\
    2043151 -51 436139086;4737671065461 -50 436139082;14847022688861 -51 436139077;-8633214705429 \
    -51 402584751;-826474082533 -49 402584747;-4694140711499 -51 402584650;-1993305252257 -51 4025\
    84645;-165238342671 -46 402584581;10835702106527 -50 134149295;7082687219991 -51 134149292;992\
    898345771 -51 134149291;-2414556219053 -51 134149226;-989351370611 -49 134149221;234958250790\
    1 -51 134149194;-12509863446671 -51 134149189;-10734702946915 -51 134149125;4739382043151 -51 \
    67040398;4737671065461 -50 67040394;14847022688861 -51 67040389"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 336 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (336 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (336 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (336 : Fin 376)) 4503599627370496 true 336 40 (by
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
    expand_routedSlice 336 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 336 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows336Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows337Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 337 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "10180421778507 -50 19371;60077\
    8993133 -51 19373;6698336492295 -51 19374;365559586731 -49 19376;-352819394153 -50 19375;-1051\
    25641709 -50 19377;-6666779358083 -51 19378;513266808237 -48 19380;-7517770066859 -51 19379;-3\
    64788942897 -50 19381;7960372633935 -51 19382;5804993726875 -51 19384;2851546646717 -49 19383;\
    -9562846724845 -51 19385;-4700977830515 -51 19374;3320914794271 -49 19380;8711004850189 -51 19\
    379;15666755644863 -51 19381;-4121191706445 -51 19376;4570879479821 -51 19375;271445720649 -4\
    8 19377;8129853043895 -51 19378;-2632689672057 -51 19382;-2548735070219 -51 19384;-46316526315\
    69 -51 19383;1672389065185 -51 19385;-3792927990497 -50 19386;3112907651909 -50 19388;17194102\
    83737 -49 19387;2933005599097 -50 19389;13497242418801 -51 19390;4448115114171 -51 19388;53585\
    03920957 -50 19387;-4521603530973 -50 19389;2525087216973 -51 19390;126167839559 -51 19391;237\
    9981726775 -50 19393;6319930699279 -51 19392;-2890454884851 -51 19394"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-2890454884851 -51 19394;\
    2379981726775 -50 19393;6319930699279 -51 19392;126167839559 -51 19391;8011164817887 -50 1\
    9390;-397149482969 -48 19389;10673930417989 -51 19388;8797324488431 -50 19387;-37929279904\
    97 -50 19386;-1972614414915 -49 19385;203516166041 -47 19384;6774533955299 -51 19383;26638\
    41480939 -50 19382;14937177759069 -51 19381;4347448410745 -49 19380;596617391665 -50 19379\
    \x3b365768421453 -49 19378;980657240887 -50 19377;-2658953359521 -51 19376;3865240691515 -\
    51 19375;499339665445 -49 19374;600778993133 -51 19373;10180421778507 -50 19371"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-397149482969 -48 534641999;1067393041798\
    9 -51 534641934;8797324488431 -50 534641930;-3792927990497 -50 534641871;126167839559 -51 5346\
    41866;-2890454884851 -51 534641738;8011164817887 -50 534641679;2379981726775 -50 534641678;631\
    9930699279 -51 534641674;499339665445 -49 469693585;365768421453 -49 469693583;14937177759069 \
    -51 469693582;-1972614414915 -49 469693580;980657240887 -50 469693579;4347448410745 -49 469693\
    578;596617391665 -50 469693573;203516166041 -47 469693514;-2658953359521 -51 469693513;6774533\
    955299 -51 469693509;3865240691515 -51 469693508;2663841480939 -50 469693444;600778993133 -51 \
    436139086;10180421778507 -50 436139077;2109118413695 -49 402584751;-6067650748603 -51 40258474\
    7;15433893871539 -51 402584650;23914579676141 -51 402584645;126167839559 -51 402584581;4325540\
    43449 -48 134149295;7046720099409 -51 134149292;980657240887 -50 134149291;5161513074909 -49 1\
    34149226;7967768738629 -51 134149221;-2658953359521 -51 134149194;3865240691515 -51 134149189;\
    2663841480939 -50 134149125;600778993133 -51 67040398;10180421778507 -50 67040389"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 337 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (337 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (337 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (337 : Fin 376)) 4503599627370496 true 337 39 (by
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
    expand_routedSlice 337 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 337 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows337Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0168



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows336Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows337Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-52539764029 -50 534641999;1037117651\
    387 -51 534641934;7180710144595 -50 534641930;-2580533427633 -49 534641871;-5161459125913 \
    -51 534641866;-9268467550677 -51 534641738;10125392659883 -51 534641679;9702635508653 -51 \
    534641678;3779927067347 -50 534641674;15822436338149 -51 469693585;9309400222497 -51 46969\
    3583;24965897154743 -51 469693582;-10836489835343 -51 469693580;2954212827545 -51 46969357\
    9;8796583756711 -50 469693578;9560202144101 -51 469693573;638328567161 -51 469693514;-7734\
    2712905 -49 469693513;-1387459721979 -49 469693509;-2161155688789 -49 469693508;-540701998\
    5037 -51 469693444;1335040259071 -49 436139086;4737671065461 -50 436139082;35207866245875 \
    -51 436139077;-196741050649 -51 402584751;-9373547078735 -51 402584747;1342469145005 -48 4\
    02584650;5480318605971 -49 402584645;-5161459125913 -51 402584581;12565918280323 -50 13414\
    9295;1766175914925 -48 134149292;2954212827545 -51 134149291;18231496080583 -51 134149226;\
    4010363256185 -51 134149221;-77342712905 -49 134149194;-2161155688789 -49 134149189;-54070\
    19985037 -51 134149125;1335040259071 -49 67040398;4737671065461 -50 67040394;3520786624587\
    5 -51 67040389"

theorem rowsMatch : ReplayPlan346350.merge 78 654834818922739764210346
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows336Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows337Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows336Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows337Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows336Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows337Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows336Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows337Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows336Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows337Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0168
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows338Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 338 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "11045098148463 -50 19395;-1954\
    699680855 -50 19396;-5982474603333 -50 19397;-10866523748405 -51 19397;-2169319707625 -51 1939\
    8;-2583628551625 -50 19399;1562673298797 -49 19400;-231987010387 -49 19400;-11762447266889 -5\
    1 19401;-46812167079 -51 19402;-10767267162939 -51 19403;10892948716977 -51 19403;361387373294\
    9 -51 19404;3644626019717 -51 19396;-2896553522929 -50 19400;-1518477439825 -49 19400;33279200\
    80447 -50 19401;2269255601471 -51 19397;-997175800139 -49 19397;12086867075501 -51 19398;10046\
    182537605 -50 19399;12686120978525 -51 19402;-2141607368211 -49 19403;1944013226503 -50 19403;\
    -2518948609555 -49 19404;-10995236051391 -51 19405;1518543373211 -51 19406;-3318350868253 -51 \
    19406;6516379348269 -50 19407;1800817693425 -51 19408;-1204406467707 -50 19406;-4017862054567 \
    -51 19406;349183095015 -48 19407;99498365469 -47 19408;5887314837445 -51 19409;7796559853265 -\
    50 19410;451549830957 -50 19410;16738945252981 -51 19411"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "16738945252981 -51 19411;4124\
    054842111 -49 19410;5887314837445 -51 19409;3392791540929 -51 19408;7913111728329 -50 19407;-8\
    226482485023 -51 19406;-10995236051391 -51 19405;-6461920705271 -51 19404;-569090183225 -48 19\
    403;6319654405723 -50 19402;-5106607105995 -51 19401;-3272135825759 -50 19400;1865638496495 -4\
    8 19399;2479386841969 -49 19398;-6137730138539 -49 19397;-264773341993 -51 19396;1104509814846\
    3 -50 19395"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "7913111728329 -50 534642001;-822648248502\
    3 -51 534641937;-2553960606973 -50 534641873;16738945252981 -51 534641745;19889010909373 -51 5\
    34641681;-264773341993 -51 469693873;1865638496495 -48 469693871;-5106607105995 -51 469693870;\
    -6461920705271 -51 469693806;2479386841969 -49 469693805;-3272135825759 -50 469693582;-5690901\
    83225 -48 469693518;-6137730138539 -49 469693517;6319654405723 -50 469693453;11045098148463 -5\
    0 436139374;-3801222255231 -50 402585039;32565168709639 -51 402584942;8269736883421 -51 402584\
    654;5887314837445 -51 402584590;14660334629967 -51 134149583;-5784263905633 -50 134149518;2479\
    386841969 -49 134149486;-5548496558659 -50 134149230;-6137730138539 -49 134149198;631965440572\
    3 -50 134149134;11045098148463 -50 67040686"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 338 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (338 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (338 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (338 : Fin 376)) 4503599627370496 true 338 38 (by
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
    expand_routedSlice 338 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 338 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows338Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows339Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 339 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "33808809772221 -52 19412;-\
    14133874504601 -51 19413;4849627437543 -50 19413;-18499343571723 -51 19414;-516980404321 -\
    48 19415;3043217460781 -51 19416;220949626765 -46 19416;27146335877 -45 19417;739561682694\
    1 -51 19418;-166621179347 -51 19419;4764163856311 -51 19419;14741690010535 -51 19420;-2474\
    940919217 -51 19421;-4260762995921 -50 19422;-8253655173895 -51 19422;3580555405865 -51 19\
    423;818399115819 -49 19424;3990848284239 -50 19424;-157025848925 -46 19425;1296401352211 -\
    49 19426;3720862170643 -50 19427;1137325772557 -50 19428;-5618129995081 -51 19428;18890944\
    31277 -49 19429;893644029289 -50 19430;-1163325459731 -51 19431;352657524381 -50 19431;269\
    6202572633 -49 19432;10708367804205 -51 19433;-3344048008037 -50 19434;19448617981 -43 194\
    34;-3998059480511 -51 19435;-6819790149683 -51 19436;203773875919 -46 19437;4641016799291 \
    -50 19438;1225840291995 -49 19438;-5054209946711 -51 19439"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-5054209946711 -51 19439;7092\
    697383281 -50 19438;203773875919 -46 19437;-6819790149683 -51 19436;-3998059480511 -51 19435;-\
    854624906469 -50 19434;10708367804205 -51 19433;2696202572633 -49 19432;-458010410969 -51 1943\
    1;893644029289 -50 19430;1889094431277 -49 19429;-3343478449967 -51 19428;3720862170643 -50 19\
    427;1296401352211 -49 19426;-157025848925 -46 19425;5627646515877 -50 19424;3580555405865 -51 \
    19423;-16775181165737 -51 19422;-2474940919217 -51 19421;14741690010535 -51 19420;114938566924\
    1 -49 19419;7395616826941 -51 19418;27146335877 -45 19417;10113605517261 -51 19416;-5169804043\
    21 -48 19415;-18499343571723 -51 19414;-4434619629515 -51 19413;33808809772221 -52 19412"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "203773875919 -46 534772786;-399805948051\
    1 -51 534772782;-854624906469 -50 534772780;-5054209946711 -51 534772778;7092697383281 -50 534\
    772776;-6819790149683 -51 534772774;2696202572633 -49 534772773;-458010410969 -51 534772771;89\
    3644029289 -50 534772769;10708367804205 -51 534772737;3720862170643 -50 534771762;188909443127\
    7 -49 534771754;-3343478449967 -51 534771752;-1444271759735 -51 534771749;-5519888133983 -51 5\
    34771747;1296401352211 -49 534771746;-2474940919217 -51 534771745;7395616826941 -51 534641746;\
    27146335877 -45 534641745;10113605517261 -51 534641743;14741690010535 -51 534641738;1149385669\
    241 -49 534641736;-18499343571723 -51 534641733;33808809772221 -52 534641730;203773875919 -46 \
    534641682;-5054209946711 -51 534641678;7092697383281 -50 534641676;-3998059480511 -51 53464167\
    4;-854624906469 -50 534641672;-6819790149683 -51 534641670;6350190661017 -51 534641669;-458010\
    410969 -51 534641667;-516980404321 -48 534641666;10708367804205 -51 534641665;893644029289 -5\
    0 534641664;1296401352211 -49 469693937;-2474940919217 -51 469693935;1889094431277 -49 4696938\
    71;-1444271759735 -51 469693807;-3343478449967 -51 469693583;-5519888133983 -51 469693519;3720\
    862170643 -50 469693455;14741690010535 -51 266206320;27146335877 -45 266206319;1149385669241 -\
    49 266206313;10113605517261 -51 266206312;7395616826941 -51 266206310;-516980404321 -48 266206\
    308;33808809772221 -52 266206307;-18499343571723 -51 266206275;-4434619629515 -51 266206211"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 339 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (339 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (339 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (339 : Fin 376)) 4503599627370496 true 339 37 (by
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
    expand_routedSlice 339 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 339 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows339Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0169



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows338Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows339Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "203773875919 -46 534772786;-399805948051\
    1 -51 534772782;-854624906469 -50 534772780;-5054209946711 -51 534772778;7092697383281 -50 534\
    772776;-6819790149683 -51 534772774;2696202572633 -49 534772773;-458010410969 -51 534772771;89\
    3644029289 -50 534772769;10708367804205 -51 534772737;3720862170643 -50 534771762;188909443127\
    7 -49 534771754;-3343478449967 -51 534771752;-1444271759735 -51 534771749;-5519888133983 -51 5\
    34771747;1296401352211 -49 534771746;-2474940919217 -51 534771745;7913111728329 -50 534642001;\
    -8226482485023 -51 534641937;-2553960606973 -50 534641873;7395616826941 -51 534641746;18476310\
    749109 -51 534641745;10113605517261 -51 534641743;14741690010535 -51 534641738;1149385669241 -\
    49 534641736;-18499343571723 -51 534641733;33808809772221 -52 534641730;203773875919 -46 53464\
    1682;19889010909373 -51 534641681;-5054209946711 -51 534641678;7092697383281 -50 534641676;-39\
    98059480511 -51 534641674;-854624906469 -50 534641672;-6819790149683 -51 534641670;63501906610\
    17 -51 534641669;-458010410969 -51 534641667;-516980404321 -48 534641666;10708367804205 -51 53\
    4641665;893644029289 -50 534641664;1296401352211 -49 469693937;-2474940919217 -51 469693935;-2\
    64773341993 -51 469693873;5620371424267 -49 469693871;-5106607105995 -51 469693870;-1444271759\
    735 -51 469693807;-6461920705271 -51 469693806;2479386841969 -49 469693805;-3343478449967 -51 \
    469693583;-3272135825759 -50 469693582;-5519888133983 -51 469693519;-569090183225 -48 46969351\
    8;-6137730138539 -49 469693517;3720862170643 -50 469693455;6319654405723 -50 469693453;1104509\
    8148463 -50 436139374;-3801222255231 -50 402585039;32565168709639 -51 402584942;8269736883421 \
    -51 402584654;5887314837445 -51 402584590;14741690010535 -51 266206320;27146335877 -45 2662063\
    19;1149385669241 -49 266206313;10113605517261 -51 266206312;7395616826941 -51 266206310;-51698\
    0404321 -48 266206308;33808809772221 -52 266206307;-18499343571723 -51 266206275;-443461962951\
    5 -51 266206211;14660334629967 -51 134149583;-5784263905633 -50 134149518;2479386841969 -49 13\
    4149486;-5548496558659 -50 134149230;-6137730138539 -49 134149198;6319654405723 -50 134149134;\
    11045098148463 -50 67040686"

theorem rowsMatch : ReplayPlan346350.merge 77 29037317895539912549426254821460123407701
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows338Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows339Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows338Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows339Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows338Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows339Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows338Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows339Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows338Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows339Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0169
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0084



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0168.source ++
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0169.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "203773875919 -46 534772786;-399805948051\
    1 -51 534772782;-854624906469 -50 534772780;-5054209946711 -51 534772778;7092697383281 -50 534\
    772776;-6819790149683 -51 534772774;2696202572633 -49 534772773;-458010410969 -51 534772771;89\
    3644029289 -50 534772769;10708367804205 -51 534772737;3720862170643 -50 534771762;188909443127\
    7 -49 534771754;-3343478449967 -51 534771752;-1444271759735 -51 534771749;-5519888133983 -51 5\
    34771747;1296401352211 -49 534771746;-2474940919217 -51 534771745;7913111728329 -50 534642001;\
    -52539764029 -50 534641999;-8226482485023 -51 534641937;1037117651387 -51 534641934;7180710144\
    595 -50 534641930;-2553960606973 -50 534641873;-2580533427633 -49 534641871;-5161459125913 -5\
    1 534641866;7395616826941 -51 534641746;18476310749109 -51 534641745;10113605517261 -51 534641\
    743;2736611229929 -50 534641738;1149385669241 -49 534641736;-18499343571723 -51 534641733;3380\
    8809772221 -52 534641730;203773875919 -46 534641682;19889010909373 -51 534641681;1012539265988\
    3 -51 534641679;2324212780971 -50 534641678;7092697383281 -50 534641676;3561794654183 -51 5346\
    41674;-854624906469 -50 534641672;-6819790149683 -51 534641670;6350190661017 -51 534641669;-45\
    8010410969 -51 534641667;-516980404321 -48 534641666;10708367804205 -51 534641665;89364402928\
    9 -50 534641664;1296401352211 -49 469693937;-2474940919217 -51 469693935;-264773341993 -51 469\
    693873;5620371424267 -49 469693871;-5106607105995 -51 469693870;-1444271759735 -51 469693807;-\
    6461920705271 -51 469693806;2479386841969 -49 469693805;15822436338149 -51 469693585;298296088\
    6265 -50 469693583;18421625503225 -51 469693582;-10836489835343 -51 469693580;2954212827545 -5\
    1 469693579;8796583756711 -50 469693578;9560202144101 -51 469693573;-5519888133983 -51 4696935\
    19;-569090183225 -48 469693518;-6137730138539 -49 469693517;638328567161 -51 469693514;-773427\
    12905 -49 469693513;-1387459721979 -49 469693509;-2161155688789 -49 469693508;3720862170643 -5\
    0 469693455;6319654405723 -50 469693453;-5407019985037 -51 469693444;11045098148463 -50 436139\
    374;1335040259071 -49 436139086;4737671065461 -50 436139082;35207866245875 -51 436139077;-3801\
    222255231 -50 402585039;32565168709639 -51 402584942;-196741050649 -51 402584751;-937354707873\
    5 -51 402584747;8269736883421 -51 402584654;1342469145005 -48 402584650;5480318605971 -49 4025\
    84645;5887314837445 -51 402584590;-5161459125913 -51 402584581;14741690010535 -51 266206320;27\
    146335877 -45 266206319;1149385669241 -49 266206313;10113605517261 -51 266206312;739561682694\
    1 -51 266206310;-516980404321 -48 266206308;33808809772221 -52 266206307;-18499343571723 -51 2\
    66206275;-4434619629515 -51 266206211;14660334629967 -51 134149583;-5784263905633 -50 13414951\
    8;2479386841969 -49 134149486;12565918280323 -50 134149295;1766175914925 -48 134149292;2954212\
    827545 -51 134149291;-5548496558659 -50 134149230;18231496080583 -51 134149226;4010363256185 -\
    51 134149221;-6137730138539 -49 134149198;-77342712905 -49 134149194;-2161155688789 -49 134149\
    189;6319654405723 -50 134149134;-5407019985037 -51 134149125;11045098148463 -50 67040686;13350\
    40259071 -49 67040398;4737671065461 -50 67040394;35207866245875 -51 67040389"

theorem rowsMatch : ReplayPlan346350.merge 115
    (certificateNumeral% "6999923077511713869810772828114010599558264149197905311466607957")
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0168.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0169.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0168.checked.append
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0169.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0168.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0169.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0168.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0169.keysMatch).trans
    (ReplayPlan346350.keys EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0168.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0169.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0084
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows340Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 340 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "45185909776575 -52 19440;12679\
    32937535 -49 19441;18101974896607 -51 19442;9370861059929 -51 19443;205779444599 -51 19444;-20\
    798756719599 -51 19445;-2220312892839 -51 19446;-178719193983 -48 19447;-334361461309 -50 1944\
    8;-2528981102255 -50 19449;-1137077421505 -51 19450;-6876674126391 -51 19424;-1436361547859 -5\
    0 19451;-1011574920461 -51 19452;-5266780812337 -51 19453;-6500337425011 -50 19454;-1009521884\
    2077 -50 19455;-5052408373615 -50 19456;-4437778827257 -50 19457;-17905390736197 -51 19458;387\
    7808433571 -51 19459;2478996973365 -51 19460;4610354972781 -51 19461;990264501655 -51 19462;13\
    611903304887 -51 19463;6086220050247 -51 19464;-4877133496469 -51 19465;-5459182532769 -50 194\
    66;-2461388360369 -51 19467;-1094229954977 -50 19468;1429901976583 -49 19469;2362410999433 -5\
    0 19470;-2512158272949 -49 19471;-5164923428453 -50 19472;-894941618049 -49 19473;-22989880620\
    35 -50 19474"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-2512158272949 -49 534772850;14299019\
    76583 -49 534772846;-1094229954977 -50 534772845;-2461388360369 -51 534772844;-22989880620\
    35 -50 534772842;-894941618049 -49 534772841;-5164923428453 -50 534772840;-4877133496469 -\
    51 534772837;6086220050247 -51 534772836;13611903304887 -51 534772835;2362410999433 -50 53\
    4772776;990264501655 -51 534772771;-5459182532769 -50 534772739;-17905390736197 -51 534771\
    826;-5052408373615 -50 534771822;-10095218842077 -50 534771821;-6500337425011 -50 53477182\
    0;4610354972781 -51 534771818;2478996973365 -51 534771817;3877808433571 -51 534771816;-526\
    6780812337 -51 534771813;-1011574920461 -51 534771812;-1436361547859 -50 534771811;-443777\
    8827257 -50 534771752;-6876674126391 -51 534771747;2362410999433 -50 534641682;-2220312892\
    839 -51 534641681;-15445639243 -51 534641679;-20798756719599 -51 534641678;-2706547146665 \
    -49 534641676;205779444599 -51 534641674;-13459958139893 -51 534641672;-2869596660915 -49 \
    534641670;-278619751977 -50 534641667;6612420700069 -50 534641666;11157951800387 -51 53464\
    1665;72409716386349 -52 534641664;-4437778827257 -50 469693522;-6876674126391 -51 46969351\
    9;4610354972781 -51 469693517;-5052408373615 -50 469693516;-5266780812337 -51 469693515;24\
    78996973365 -51 469693513;-10095218842077 -50 469693512;-1011574920461 -51 469693511;38778\
    08433571 -51 469693508;-6500337425011 -50 469693507;-1436361547859 -50 469693506;-17905390\
    736197 -51 469693442;-419673789293 -48 266206223;-25856718924109 -51 266206220;-4629434780\
    19 -51 266206216;-178719193983 -48 266206214;9370861059929 -51 266206211;18101974896607 -5\
    1 266206210;1267932937535 -49 266206209;45185909776575 -52 266206208"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 340 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (340 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (340 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (340 : Fin 376)) 4503599627370496 true 340 36 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 340 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 340 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows340Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows341Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 341 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "17520339277213 -51 19440;-4041\
    531541931 -51 19442;-3742476673903 -51 19443;6784224052159 -51 19445;-61545803319 -48 19444;52\
    09371259475 -51 19446;-3331674778985 -50 19447;-1969611889909 -51 19449;-4897245339933 -51 194\
    48;1283302998279 -51 19450;-12233929568583 -51 19424;549118073999 -49 19452;1077901369939 -51 \
    19451;1862037806131 -50 19453;-2663406896751 -51 19455;-372171750749 -51 19454;-1892234478645 \
    -48 19456;-2011533813709 -50 19457;4953492107961 -51 19458;-405085135927 -49 19460;-5714954858\
    559 -51 19459;376707486299 -48 19461;798450862965 -49 19462;7170257084745 -51 19464;4294750938\
    541 -51 19463;-299656855119 -51 19465;-1324293594197 -49 19466;-2086770699557 -48 19468;440816\
    356967 -50 19467;7941414682245 -51 19469;358293439047 -48 19470;-146819557401 -50 19471;-11933\
    805468237 -51 19473;-432976702627 -51 19472;-8748630185429 -51 19474"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-146819557401 -50 534772850;794141468224\
    5 -51 534772846;-2086770699557 -48 534772845;440816356967 -50 534772844;-8748630185429 -51 534\
    772842;-11933805468237 -51 534772841;-432976702627 -51 534772840;-299656855119 -51 534772837;7\
    170257084745 -51 534772836;4294750938541 -51 534772835;358293439047 -48 534772776;79845086296\
    5 -49 534772771;-1324293594197 -49 534772739;4953492107961 -51 534771826;-1892234478645 -48 53\
    4771822;-2663406896751 -51 534771821;-372171750749 -51 534771820;376707486299 -48 534771818;-4\
    05085135927 -49 534771817;-5714954858559 -51 534771816;1862037806131 -50 534771813;54911807399\
    9 -49 534771812;1077901369939 -51 534771811;-2011533813709 -50 534771752;-12233929568583 -51 5\
    34771747;358293439047 -48 534641682;5209371259475 -51 534641681;476087495095 -51 534641679;678\
    4224052159 -51 534641678;-15298791477301 -50 534641676;-61545803319 -48 534641674;-22242946643\
    13 -50 534641672;-1739247168193 -49 534641670;-5845847598831 -51 534641667;-2170594198525 -50 \
    534641666;7170257084745 -51 534641665;10907545107877 -50 534641664;-2011533813709 -50 46969352\
    2;-12233929568583 -51 469693519;376707486299 -48 469693517;-1892234478645 -48 469693516;186203\
    7806131 -50 469693515;-405085135927 -49 469693513;-2663406896751 -51 469693512;549118073999 -4\
    9 469693511;-5714954858559 -51 469693508;-372171750749 -51 469693507;1077901369939 -51 4696935\
    06;4953492107961 -51 469693442;3246337128877 -50 266206223;2407306081125 -50 266206220;-538961\
    1766485 -51 266206216;-3331674778985 -50 266206214;-3742476673903 -51 266206211;-404153154193\
    1 -51 266206210;17520339277213 -51 266206208"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 341 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (341 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (341 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (341 : Fin 376)) 4503599627370496 true 341 35 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 341 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 341 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows341Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0170



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows340Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows341Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-5171136103299 -50 534772850;136610225885\
    77 -51 534772846;-9441312753205 -50 534772845;-1579755646435 -51 534772844;-13346606309499 -5\
    1 534772842;-15513571940433 -51 534772841;-10762823559533 -51 534772840;-1294197587897 -49 534\
    772837;828529820937 -47 534772836;4476663560857 -49 534772835;3795584755621 -50 534772776;4184\
    067953515 -51 534772771;-8107769721163 -50 534772739;-3237974657059 -49 534771826;-12621346288\
    195 -50 534771822;-22853844580905 -51 534771821;-13372846600771 -51 534771820;7624014863173 -5\
    1 534771818;858656429657 -51 534771817;-459286606247 -49 534771816;-1542705200075 -51 53477181\
    3;1184897375535 -51 534771812;-1794821725779 -51 534771811;-3224656320483 -49 534771752;-95553\
    01847487 -50 534771747;3795584755621 -50 534641682;747264591659 -49 534641681;115160463963 -4\
    9 534641679;-875908291715 -47 534641678;-20711885770631 -50 534641676;-286586981953 -51 534641\
    674;-17908547468519 -51 534641672;-1152210957277 -47 534641670;-6403087102785 -51 534641667;55\
    5228312693 -47 534641666;4582052221283 -49 534641665;116039896817857 -52 534641664;-3224656320\
    483 -49 469693522;-9555301847487 -50 469693519;7624014863173 -51 469693517;-12621346288195 -5\
    0 469693516;-1542705200075 -51 469693515;858656429657 -51 469693513;-22853844580905 -51 469693\
    512;1184897375535 -51 469693511;-459286606247 -49 469693508;-13372846600771 -51 469693507;-179\
    4821725779 -51 469693506;-3237974657059 -49 469693442;1567641971705 -50 266206223;-21042106761\
    859 -51 266206220;-731569405563 -48 266206216;-4046551554917 -50 266206214;2814192193013 -50 2\
    66206211;3515110838669 -49 266206210;1267932937535 -49 266206209;80226588331001 -52 266206208"

theorem rowsMatch : ReplayPlan346350.merge 113 11249976526825459861816075379976874
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows340Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows341Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows340Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows341Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows340Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows341Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows340Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows341Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows340Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows341Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0170
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows342Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 342 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "5034340776391 -49 19475;467222\
    6380115 -51 19476;3623646524015 -51 19477;-7124602455365 -50 19477;-1425492499143 -49 19478;15\
    38141069793 -51 19479;1119684280293 -50 19480;-737402810725 -51 19480;2166930702597 -51 19481;\
    -4875575787735 -51 19425;493125995321 -50 19482;-2774465511383 -50 19482;-11184585916595 -51 1\
    9483;-1647568506037 -49 19456;-5904744712603 -50 19456;-3298199123249 -51 19484;-361034172161\
    3 -50 19485;-535446235855 -49 19486;-2308050933825 -49 19487;15602282137825 -51 19487;-4479095\
    830393 -50 19488;1050929694041 -51 19489;5322779279401 -51 19490;-4385504359493 -51 19490;-139\
    7812760151 -48 19491;-8421900130495 -51 19492;10486926723941 -50 19493;-1756727110113 -49 1949\
    3;6046596892329 -50 19494;2154377581981 -49 19495;2974523517473 -51 19496;-202147420007 -45 19\
    497;-651610403933 -47 19497;1262122473951 -49 19498"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "1262122473951 -49 19498;-\
    1460200083961 -47 19497;2974523517473 -51 19496;2154377581981 -49 19495;6046596892329 -50 \
    19494;6973472503715 -50 19493;-8421900130495 -51 19492;-1397812760151 -48 19491;2343187299\
    77 -49 19490;1050929694041 -51 19489;-4479095830393 -50 19488;6370078402525 -51 19487;-535\
    446235855 -49 19486;-3610341721613 -50 19485;-3298199123249 -51 19484;-11184585916595 -51 \
    19483;-1140669758031 -49 19482;2166930702597 -51 19481;1501965749861 -51 19480;15381410697\
    93 -51 19479;-1425492499143 -49 19478;-10625558386715 -51 19477;4672226380115 -51 19476;50\
    34340776391 -49 19475;-9199881724677 -50 19456;-4875575787735 -51 19425"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2974523517473 -51 534772914;604659689\
    2329 -50 534772910;6973472503715 -50 534772908;1262122473951 -49 534772906;-1397812760151 \
    -48 534772901;-1460200083961 -47 534772842;234318729977 -49 534772837;2154377581981 -49 53\
    4772778;1050929694041 -51 534772773;-8421900130495 -51 534772741;-535446235855 -49 5347718\
    90;-3298199123249 -51 534771886;-4479095830393 -50 534771882;-11184585916595 -51 534771877\
    \x3b-9199881724677 -50 534771822;6370078402525 -51 534771818;-1140669758031 -49 534771813;\
    -3610341721613 -50 534771754;-4875575787735 -51 534771749;2154377581981 -49 534641746;-142\
    5492499143 -49 534641745;19308614383059 -51 534641743;-10625558386715 -51 534641738;-79142\
    90586085 -51 534641736;2256332293633 -50 534641734;2238715256089 -49 534641730;-2698744056\
    339 -51 534641669;234318729977 -49 534641666;-3610341721613 -50 469693810;-4875575787735 -\
    51 469693807;-4479095830393 -50 469693805;-3298199123249 -51 469693804;-11184585916595 -5\
    1 469693803;6370078402525 -51 469693579;-9199881724677 -50 469693516;-1140669758031 -49 46\
    9693515;-535446235855 -49 469693451;-3535039293975 -51 266206287;-4561796318427 -50 266206\
    280;1538141069793 -51 266206278;4672226380115 -51 266206275;5034340776391 -49 266206274"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 342 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (342 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (342 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (342 : Fin 376)) 4503599627370496 true 342 34 (by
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
    expand_routedSlice 342 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 342 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows342Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows343Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 343 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "15548230279341 -51 19499;-9656\
    880889887 -51 19500;-5604754092811 -51 19500;4557629972699 -50 19501;-2173065105869 -50 19502;\
    6918091782633 -50 19503;-8301688646487 -51 19503;3916232999159 -51 19504;-40266183469 -50 1942\
    6;-812218961883 -49 19505;-2975078326221 -50 19505;-2894013067345 -50 19506;-4794973177265 -5\
    0 19457;-3058067354073 -49 19457;-2277984355425 -50 19485;-1377424144135 -51 19507;-1061297037\
    347 -51 19508;-7718461305195 -51 19509;-741105117155 -49 19509;-2916512779657 -50 19510;-39121\
    4951131 -50 19511;-9304105365335 -51 19512;-1183763419703 -48 19512;-4270791900329 -51 19513;-\
    359915893837 -50 19514;39431721643 -43 19515;386863177051 -47 19515;-5192391777415 -51 19516;-\
    2928640694589 -51 19517;-6648098766151 -51 19518;-18586700040393 -51 19519;-757587523 -41 1951\
    9;-1678984628351 -51 19520"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-1678984628351 -51 19520;-193\
    62469663945 -51 19519;-6648098766151 -51 19518;-2928640694589 -51 19517;-5192391777415 -51 195\
    16;1017770723339 -47 19515;-359915893837 -50 19514;-4270791900329 -51 19513;-18774212722959 -5\
    1 19512;-391214951131 -50 19511;-2916512779657 -50 19510;-10682881773815 -51 19509;-1061297037\
    347 -51 19508;-1377424144135 -51 19507;-2894013067345 -50 19506;-4599516249987 -50 19505;39162\
    32999159 -51 19504;5534494918779 -51 19503;-2173065105869 -50 19502;4557629972699 -50 19501;-7\
    630817491349 -50 19500;15548230279341 -51 19499;-2277984355425 -50 19485;-10911107885411 -50 1\
    9457;-40266183469 -50 19426"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-6648098766151 -51 534772786;-51923917774\
    15 -51 534772785;1017770723339 -47 534772783;-1678984628351 -51 534772778;-19362469663945 -51 \
    534772776;-2928640694589 -51 534772775;-4270791900329 -51 534772773;-18774212722959 -51 534772\
    771;-391214951131 -50 534772770;-359915893837 -50 534772737;-1061297037347 -51 534771762;-2597\
    248567541 -49 534771754;-32505097544637 -51 534771752;-1377424144135 -51 534771751;-2894013067\
    345 -50 534771749;-4599516249987 -50 534771747;-40266183469 -50 534771746;-6648098766151 -51 5\
    34641746;-3435688202883 -50 534641738;-3078138090521 -51 534641736;-2928640694589 -51 53464173\
    4;-4270791900329 -51 534641733;-2173065105869 -50 534641682;4557629972699 -50 534641681;-76308\
    17491349 -50 534641679;3916232999159 -51 534641678;5534494918779 -51 534641676;-1877421272295\
    9 -51 534641669;-93891355621 -47 534641666;15548230279341 -51 534641665;-1377424144135 -51 469\
    694002;-40266183469 -50 469693937;-2916512779657 -50 469693873;-2277984355425 -50 469693810;-2\
    894013067345 -50 469693809;-10682881773815 -51 469693585;-10911107885411 -50 469693522;-459951\
    6249987 -50 469693521;-1061297037347 -51 469693457;13031492944557 -51 266206320;-972714006391\
    9 -51 266206313;-2173065105869 -50 266206310;15548230279341 -51 266206308"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 343 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (343 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (343 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (343 : Fin 376)) 4503599627370496 true 343 33 (by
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
    expand_routedSlice 343 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 343 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows343Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0171



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows342Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows343Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2974523517473 -51 534772914;604659689\
    2329 -50 534772910;6973472503715 -50 534772908;1262122473951 -49 534772906;-1397812760151 \
    -48 534772901;-1460200083961 -47 534772842;234318729977 -49 534772837;-6648098766151 -51 5\
    34772786;-5192391777415 -51 534772785;1017770723339 -47 534772783;6938525699573 -51 534772\
    778;-19362469663945 -51 534772776;-2928640694589 -51 534772775;-201241387893 -47 534772773\
    \x3b-18774212722959 -51 534772771;-391214951131 -50 534772770;-8421900130495 -51 534772741\
    \x3b-359915893837 -50 534772737;-535446235855 -49 534771890;-3298199123249 -51 534771886;-\
    4479095830393 -50 534771882;-11184585916595 -51 534771877;-9199881724677 -50 534771822;637\
    0078402525 -51 534771818;-1140669758031 -49 534771813;-1061297037347 -51 534771762;-880483\
    8856695 -50 534771754;-32505097544637 -51 534771752;-1377424144135 -51 534771751;-10663601\
    922425 -51 534771749;-4599516249987 -50 534771747;-40266183469 -50 534771746;196941156177\
    3 -51 534641746;-1425492499143 -49 534641745;19308614383059 -51 534641743;-17496934792481 \
    -51 534641738;-5496214338303 -50 534641736;1584023892677 -51 534641734;-4270791900329 -51 \
    534641733;2238715256089 -49 534641730;-2173065105869 -50 534641682;4557629972699 -50 53464\
    1681;-7630817491349 -50 534641679;3916232999159 -51 534641678;5534494918779 -51 534641676;\
    -10736478389649 -50 534641669;-141246692507 -49 534641666;15548230279341 -51 534641665;-13\
    77424144135 -51 469694002;-40266183469 -50 469693937;-2916512779657 -50 469693873;-2944163\
    038519 -49 469693810;-2894013067345 -50 469693809;-4875575787735 -51 469693807;-4479095830\
    393 -50 469693805;-3298199123249 -51 469693804;-11184585916595 -51 469693803;-106828817738\
    15 -51 469693585;6370078402525 -51 469693579;-10911107885411 -50 469693522;-4599516249987 \
    -50 469693521;-9199881724677 -50 469693516;-1140669758031 -49 469693515;-1061297037347 -5\
    1 469693457;-535446235855 -49 469693451;13031492944557 -51 266206320;-9727140063919 -51 26\
    6206313;-2173065105869 -50 266206310;15548230279341 -51 266206308;-3535039293975 -51 26620\
    6287;-4561796318427 -50 266206280;1538141069793 -51 266206278;4672226380115 -51 266206275;\
    5034340776391 -49 266206274"

theorem rowsMatch : ReplayPlan346350.merge 85 115782757681151482105753865818129796775936
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows342Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows343Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows342Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows343Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows342Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows343Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows342Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows343Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows342Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows343Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0171
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0085



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0170.source ++
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0171.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2974523517473 -51 534772914;604659689232\
    9 -50 534772910;6973472503715 -50 534772908;1262122473951 -49 534772906;-1397812760151 -48 534\
    772901;-5171136103299 -50 534772850;13661022588577 -51 534772846;-9441312753205 -50 534772845;\
    -1579755646435 -51 534772844;-36709807652875 -51 534772842;-15513571940433 -51 534772841;-1076\
    2823559533 -51 534772840;-16560607155 -43 534772837;828529820937 -47 534772836;4476663560857 -\
    49 534772835;-6648098766151 -51 534772786;-5192391777415 -51 534772785;1017770723339 -47 53477\
    2783;6938525699573 -51 534772778;-11771300152703 -51 534772776;-2928640694589 -51 534772775;-2\
    01241387893 -47 534772773;-3647536192361 -49 534772771;-391214951131 -50 534772770;-8421900130\
    495 -51 534772741;-8107769721163 -50 534772739;-359915893837 -50 534772737;-535446235855 -49 5\
    34771890;-3298199123249 -51 534771886;-4479095830393 -50 534771882;-11184585916595 -51 5347718\
    77;-3237974657059 -49 534771826;-2727653501609 -47 534771822;-22853844580905 -51 534771821;-13\
    372846600771 -51 534771820;6997046632849 -50 534771818;858656429657 -51 534771817;-45928660624\
    7 -49 534771816;-6105384232199 -51 534771813;1184897375535 -51 534771812;-1794821725779 -51 53\
    4771811;-1061297037347 -51 534771762;-8804838856695 -50 534771754;-45403722826569 -51 53477175\
    2;-1377424144135 -51 534771751;-10663601922425 -51 534771749;-7077409048737 -49 534771747;-402\
    66183469 -50 534771746;1969411561773 -51 534641746;-1425492499143 -49 534641745;1930861438305\
    9 -51 534641743;-17496934792481 -51 534641738;-5496214338303 -50 534641736;1584023892677 -51 5\
    34641734;-4270791900329 -51 534641733;2238715256089 -49 534641730;202814956219 -47 534641682;6\
    052159156017 -50 534641681;-7400496563423 -50 534641679;-10098299668281 -51 534641678;-3588927\
    6622483 -51 534641676;-286586981953 -51 534641674;-17908547468519 -51 534641672;-115221095727\
    7 -47 534641670;-10736478389649 -50 534641669;-6403087102785 -51 534641667;2079666558265 -49 5\
    34641666;33876439164473 -51 534641665;116039896817857 -52 534641664;-1377424144135 -51 4696940\
    02;-40266183469 -50 469693937;-2916512779657 -50 469693873;-2944163038519 -49 469693810;-28940\
    13067345 -50 469693809;-4875575787735 -51 469693807;-4479095830393 -50 469693805;-329819912324\
    9 -51 469693804;-11184585916595 -51 469693803;-10682881773815 -51 469693585;6370078402525 -51 \
    469693579;-17360420526377 -50 469693522;-4599516249987 -50 469693521;-9555301847487 -50 469693\
    519;7624014863173 -51 469693517;-2727653501609 -47 469693516;-6105384232199 -51 469693515;8586\
    56429657 -51 469693513;-22853844580905 -51 469693512;1184897375535 -51 469693511;-45928660624\
    7 -49 469693508;-13372846600771 -51 469693507;-1794821725779 -51 469693506;-1061297037347 -51 \
    469693457;-535446235855 -49 469693451;-3237974657059 -49 469693442;13031492944557 -51 26620632\
    0;-9727140063919 -51 266206313;-2173065105869 -50 266206310;15548230279341 -51 266206308;-3535\
    039293975 -51 266206287;-4561796318427 -50 266206280;1538141069793 -51 266206278;467222638011\
    5 -51 266206275;5034340776391 -49 266206274;1567641971705 -50 266206223;-21042106761859 -51 26\
    6206220;-731569405563 -48 266206216;-4046551554917 -50 266206214;2814192193013 -50 266206211;3\
    515110838669 -49 266206210;1267932937535 -49 266206209;80226588331001 -52 266206208"

theorem rowsMatch : ReplayPlan346350.merge 131
    (certificateNumeral% "137124979288349857595834627376881988908481404585859777693221205")
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0170.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0171.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0170.checked.append
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0171.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0170.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0171.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0170.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0171.keysMatch).trans
    (ReplayPlan346350.keys EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0170.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0171.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0085
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge02Part0042



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0084.source ++
    EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0085.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2974523517473 -51 534772914;604659689232\
    9 -50 534772910;6973472503715 -50 534772908;1262122473951 -49 534772906;-1397812760151 -48 534\
    772901;-5171136103299 -50 534772850;13661022588577 -51 534772846;-9441312753205 -50 534772845;\
    -1579755646435 -51 534772844;-36709807652875 -51 534772842;-15513571940433 -51 534772841;-1076\
    2823559533 -51 534772840;-16560607155 -43 534772837;828529820937 -47 534772836;4476663560857 -\
    49 534772835;-127334736743 -51 534772786;-5192391777415 -51 534772785;1017770723339 -47 534772\
    783;-3998059480511 -51 534772782;-854624906469 -50 534772780;942157876431 -50 534772778;241409\
    4613859 -51 534772776;-2928640694589 -51 534772775;-6819790149683 -51 534772774;1891237021061 \
    -49 534772773;-15048155180413 -51 534772771;-391214951131 -50 534772770;893644029289 -50 53477\
    2769;-8421900130495 -51 534772741;-8107769721163 -50 534772739;9988536016531 -51 534772737;-53\
    5446235855 -49 534771890;-3298199123249 -51 534771886;-4479095830393 -50 534771882;-1118458591\
    6595 -51 534771877;-3237974657059 -49 534771826;-2727653501609 -47 534771822;-22853844580905 -\
    51 534771821;-13372846600771 -51 534771820;6997046632849 -50 534771818;858656429657 -51 534771\
    817;-459286606247 -49 534771816;-6105384232199 -51 534771813;1184897375535 -51 534771812;-1794\
    821725779 -51 534771811;6380427303939 -51 534771762;-5026649994141 -50 534771754;-609340015956\
    7 -48 534771752;-1377424144135 -51 534771751;-756742105135 -47 534771749;-33829524328931 -51 5\
    34771747;2552536520953 -50 534771746;-2474940919217 -51 534771745;7913111728329 -50 534642001;\
    -52539764029 -50 534641999;-8226482485023 -51 534641937;1037117651387 -51 534641934;7180710144\
    595 -50 534641930;-2553960606973 -50 534641873;-2580533427633 -49 534641871;-5161459125913 -5\
    1 534641866;4682514194357 -50 534641746;12774340752537 -51 534641745;919444371885 -46 53464174\
    3;-12023712332623 -51 534641738;-3197442999821 -50 534641736;1584023892677 -51 534641734;-5692\
    533868013 -49 534641733;51718531820933 -52 534641730;610362708057 -47 534641682;3199332922140\
    7 -51 534641681;-4675600466963 -51 534641679;-5449874106339 -51 534641678;-21703881855921 -51 \
    534641676;1637603836115 -50 534641674;-19617797281457 -51 534641672;-25255165466115 -51 534641\
    670;-15122766118281 -51 534641669;-3430548756877 -50 534641667;1045705749623 -49 534641666;222\
    92403484339 -50 534641665;119614472935013 -52 534641664;-1377424144135 -51 469694002;255253652\
    0953 -50 469693937;-2474940919217 -51 469693935;-6097798901307 -51 469693873;5620371424267 -4\
    9 469693871;-5106607105995 -51 469693870;-2944163038519 -49 469693810;-2894013067345 -50 46969\
    3809;-3159923773735 -50 469693807;-6461920705271 -51 469693806;479677853545 -50 469693805;-329\
    8199123249 -51 469693804;-11184585916595 -51 469693803;2569777282167 -50 469693585;29829608862\
    65 -50 469693583;18421625503225 -51 469693582;-10836489835343 -51 469693580;4662145615035 -50 \
    469693579;8796583756711 -50 469693578;9560202144101 -51 469693573;-17360420526377 -50 46969352\
    2;-4599516249987 -50 469693521;-24630491828957 -51 469693519;-569090183225 -48 469693518;-1692\
    6905690983 -51 469693517;-2727653501609 -47 469693516;-6105384232199 -51 469693515;63832856716\
    1 -51 469693514;549285578037 -51 469693513;-22853844580905 -51 469693512;1184897375535 -51 469\
    693511;-1387459721979 -49 469693509;-655110573759 -47 469693508;-13372846600771 -51 469693507;\
    -1794821725779 -51 469693506;-1061297037347 -51 469693457;3720862170643 -50 469693455;63196544\
    05723 -50 469693453;-535446235855 -49 469693451;-5407019985037 -51 469693444;-3237974657059 -4\
    9 469693442;11045098148463 -50 436139374;1335040259071 -49 436139086;4737671065461 -50 4361390\
    82;35207866245875 -51 436139077;-3801222255231 -50 402585039;32565168709639 -51 402584942;-196\
    741050649 -51 402584751;-9373547078735 -51 402584747;8269736883421 -51 402584654;134246914500\
    5 -48 402584650;5480318605971 -49 402584645;5887314837445 -51 402584590;-5161459125913 -51 402\
    584581;6943295738773 -49 266206320;27146335877 -45 266206319;-5129597386955 -51 266206313;1011\
    3605517261 -51 266206312;3049486615203 -51 266206310;11412387044773 -51 266206308;338088097722\
    21 -52 266206307;-3535039293975 -51 266206287;-4561796318427 -50 266206280;1538141069793 -51 2\
    66206278;-1728389648951 -48 266206275;5034340776391 -49 266206274;1567641971705 -50 266206223;\
    -21042106761859 -51 266206220;-731569405563 -48 266206216;-4046551554917 -50 266206214;1193764\
    756511 -51 266206211;3515110838669 -49 266206210;1267932937535 -49 266206209;80226588331001 -5\
    2 266206208;14660334629967 -51 134149583;-5784263905633 -50 134149518;2479386841969 -49 134149\
    486;12565918280323 -50 134149295;1766175914925 -48 134149292;2954212827545 -51 134149291;-5548\
    496558659 -50 134149230;18231496080583 -51 134149226;4010363256185 -51 134149221;-613773013853\
    9 -49 134149198;-77342712905 -49 134149194;-2161155688789 -49 134149189;6319654405723 -50 1341\
    49134;-5407019985037 -51 134149125;11045098148463 -50 67040686;1335040259071 -49 67040398;4737\
    671065461 -50 67040394;35207866245875 -51 67040389"

theorem rowsMatch : ReplayPlan346350.merge 222
    (certificateNumeral% "281383363072291593747229450305324385516508351158121629666627597862903\
    3427715877481371196020053")
    EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0084.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0085.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0084.checked.append
    EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0085.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0084.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0085.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0084.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0085.keysMatch).trans
    (ReplayPlan346350.keys EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0084.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0085.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge02Part0042
end
end

section
section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows344Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 344 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "35834985135069 -52 19521;-\
    2071548288731 -51 19522;-11274132183151 -51 19523;1957075214731 -50 19524;-6279062576367 -\
    51 19525;756883686567 -50 19526;698157858529 -49 19527;-4995728459265 -51 19422;-151437493\
    3511 -51 19528;-2067781973809 -49 19529;-2090470296091 -49 19530;3273493691955 -51 19451;-\
    1550921773363 -51 19452;2661761938567 -50 19482;-1046169552823 -50 19505;-1168785902453 -5\
    0 19531;-785672733611 -49 19532;9553881554125 -50 19533;14222390610121 -51 19534;-54039876\
    59627 -51 19535;4933332645589 -51 19536;601719678151 -50 19537;9780045132563 -51 19538;-73\
    14781527331 -51 19539;832475496949 -48 19540;-21167749671793 -51 19541;-218314843479 -50 1\
    9542;-8291810080185 -51 19543;1897212531121 -51 19544;-805163568577 -50 19545;-13784752493\
    09 -51 19546;-21793043209117 -51 19547"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1897212531121 -51 534773138;-21831484347\
    9 -50 534773134;-21167749671793 -51 534773133;832475496949 -48 534773132;-6006499038277 -50 53\
    4772908;-175035893007 -51 534772845;3323005508435 -51 534772844;-3423949434953 -49 534772780;-\
    7314781527331 -51 534772748;-1168785902453 -50 534771826;5860509425757 -51 534771822;541831760\
    6507 -50 534771821;-4657065867955 -51 534771820;2661761938567 -50 534771813;-1550921773363 -5\
    1 534771812;3273493691955 -51 534771811;-7088067564911 -51 534771747;-11274132183151 -51 53464\
    2001;698157858529 -49 534641999;-2071548288731 -51 534641998;35834985135069 -52 534641994;-202\
    79275835983 -51 534641934;-1378475249309 -51 534641933;-6715692263325 -51 534641930;-227780768\
    08947 -51 534641929;832475496949 -48 534641928;1957075214731 -50 534641866;-799324693633 -48 5\
    34641864;9780045132563 -51 534641736;-6111342171029 -51 534641676;-235327507019 -50 534641672;\
    -1046169552823 -50 469693521;-4995728459265 -51 469693519;14222390610121 -51 469693518;-209047\
    0296091 -49 469693516;2661761938567 -50 469693515;9553881554125 -50 469693514;-2067781973809 -\
    49 469693512;-1550921773363 -51 469693511;-785672733611 -49 469693509;-1514374933511 -51 46969\
    3507;3273493691955 -51 469693506;-1168785902453 -50 469693442;698157858529 -49 266206480;-1127\
    4132183151 -51 266206479;756883686567 -50 266206477;-2071548288731 -51 266206476;-627906257636\
    7 -51 266206473;35834985135069 -52 266206472;1957075214731 -50 266206408"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 344 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (344 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (344 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (344 : Fin 376)) 4503599627370496 true 344 32 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 344 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 344 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows344Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows345Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 345 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "49099813917201 -52 19521;2\
    25040523749 -51 19523;7559753487639 -51 19524;-1688249394893 -50 19526;161390877139 -49 19\
    525;3562655121845 -51 19527;1118357000949 -51 19422;2300320240799 -50 19529;-825757563587 \
    -49 19528;5009838854411 -50 19530;-392231631115 -51 19452;2929572107599 -49 19451;10053649\
    299697 -50 19482;-798432351455 -51 19505;-18678917441 -45 19531;3442120052711 -51 19533;13\
    54336244493 -49 19532;7927685319549 -50 19534;3048658477083 -51 19535;-1483832026453 -49 1\
    9537;-6330337963367 -51 19536;-2260560412621 -50 19538;13053060919163 -51 19539;6878855421\
    05 -51 19541;3940813499719 -51 19540;6162913140863 -51 19542;-4935085026901 -51 19543;5424\
    113149691 -51 19544;6921813398479 -50 19546;639637706575 -48 19545;-411794596427 -49 19547"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "5424113149691 -51 534773138;616291314086\
    3 -51 534773134;687885542105 -51 534773133;3940813499719 -51 534773132;-3084149605475 -50 5347\
    72908;3954149345573 -50 534772845;-1213236310767 -51 534772844;-943213274909 -50 534772780;130\
    53060919163 -51 534772748;-18678917441 -45 534771826;1617190521745 -47 534771822;804276053430\
    9 -51 534771821;264289340453 -48 534771820;10053649299697 -50 534771813;-392231631115 -51 5347\
    71812;2929572107599 -49 534771811;159962324747 -50 534771747;225040523749 -51 534642001;356265\
    5121845 -51 534641999;49099813917201 -52 534641994;-2511838587747 -50 534641934;6921813398479 \
    -50 534641933;6808476649419 -51 534641930;5804987194705 -51 534641929;3940813499719 -51 534641\
    928;7559753487639 -51 534641866;244514061395 -50 534641864;-2260560412621 -50 534641736;711773\
    2813351 -51 534641676;-820419871571 -49 534641672;-798432351455 -51 469693521;1118357000949 -5\
    1 469693519;7927685319549 -50 469693518;5009838854411 -50 469693516;10053649299697 -50 4696935\
    15;3442120052711 -51 469693514;2300320240799 -50 469693512;-392231631115 -51 469693511;1354336\
    244493 -49 469693509;-825757563587 -49 469693507;2929572107599 -49 469693506;-18678917441 -45 \
    469693442;3562655121845 -51 266206480;225040523749 -51 266206479;-1688249394893 -50 266206477;\
    161390877139 -49 266206473;49099813917201 -52 266206472;7559753487639 -51 266206408"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 345 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (345 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (345 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (345 : Fin 376)) 4503599627370496 true 345 31 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 345 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 345 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows345Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0172



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows344Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows345Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1830331420203 -49 534773138;572628345390\
    5 -51 534773134;-2559983016211 -48 534773133;10600617475311 -51 534773132;-1136331080469 -47 5\
    34772908;7733262798139 -51 534772845;527442299417 -49 534772844;-7791112144815 -50 534772780;7\
    17284923979 -48 534772748;-1766511260565 -50 534771826;31735557773677 -51 534771822;1887939574\
    7323 -51 534771821;-2542751144331 -51 534771820;1589426404783 -47 534771813;-971576702239 -50 \
    534771812;14991782122351 -51 534771811;-6768142915417 -51 534771747;-5524545829701 -50 5346420\
    01;6355286555961 -51 534641999;-2071548288731 -51 534641998;42467399526135 -51 534641994;-2530\
    2953011477 -51 534641934;12465151547649 -51 534641933;46392193047 -50 534641930;-848654480712\
    1 -50 534641929;10600617475311 -51 534641928;11473903917101 -51 534641866;-2952784713137 -50 5\
    34641864;5258924307321 -51 534641736;503195321161 -50 534641676;-1876167250161 -50 534641672;-\
    2890771457101 -51 469693521;-969342864579 -49 469693519;30077761249219 -51 469693518;828898262\
    229 -50 469693516;1589426404783 -47 469693515;22549883160961 -51 469693514;-1835243706819 -50 \
    469693512;-971576702239 -50 469693511;284331755441 -48 469693509;-4817405187859 -51 469693507;\
    14991782122351 -51 469693506;-1766511260565 -50 469693442;6355286555961 -51 266206480;-5524545\
    829701 -50 266206479;-465682854163 -49 266206477;-2071548288731 -51 266206476;-5633499067811 -\
    51 266206473;42467399526135 -51 266206472;11473903917101 -51 266206408"

theorem rowsMatch : ReplayPlan346350.merge 98 835196879837869891582186662570
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows344Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows345Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows344Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows345Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows344Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows345Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows344Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows345Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows344Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows345Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0172
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows346Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 346 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "8404859175451 -50 19548;-1\
    1122468746225 -51 19549;-692061969521 -49 19550;-8125187873979 -50 19550;-1139643653361 -5\
    1 19551;524745160061 -51 19423;984563576959 -48 19530;7689012146597 -51 19530;-4244142672\
    3 -48 19552;-1255362470841 -50 19453;12135122382531 -51 19453;-20494877773051 -51 19483;-4\
    341428695011 -51 19506;-3506918535255 -50 19553;-2682706057857 -50 19554;-14533768383947 -\
    51 19554;-8063335564857 -51 19555;12187180095149 -51 19556;-4719701716293 -50 19557;-63044\
    64706761 -51 19557;-5872579186961 -51 19558;3820087250001 -50 19559;274188414431 -47 19560\
    \x3b-2339138151033 -50 19560;-7058307366055 -51 19561;802033529405 -49 19562;-353731749668\
    9 -50 19563;-5713518641301 -51 19564;4235675740647 -50 19564;908122399023 -50 19565"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "908122399023 -50 19565;275783\
    2839993 -51 19564;-3537317496689 -50 19563;802033529405 -49 19562;-7058307366055 -51 19561;-14\
    5630835585 -50 19560;3820087250001 -50 19559;-5872579186961 -51 19558;-15743868139347 -51 1955\
    7;12187180095149 -51 19556;-8063335564857 -51 19555;-19899180499661 -51 19554;-3506918535255 -\
    50 19553;-42441426723 -48 19552;-1139643653361 -51 19551;-9509311813021 -50 19550;-11122468746\
    225 -51 19549;8404859175451 -50 19548;15565520762269 -51 19530;-4341428695011 -51 19506;-20494\
    877773051 -51 19483;9624397440849 -51 19453;524745160061 -51 19423"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-3537317496689 -50 534773202;-7058307\
    366055 -51 534773198;-145630835585 -50 534773134;-4056334388915 -51 534772910;-64930176496\
    77 -50 534772846;15395314212769 -51 534772782;3820087250001 -50 534772750;-3506918535255 -\
    50 534771890;-8402866978641 -51 534771886;-20494877773051 -51 534771877;-270853733587 -47 \
    534771822;9624397440849 -51 534771813;-1908341767475 -50 534771749;8404859175451 -50 53464\
    2225;-1139643653361 -51 534642001;908122399023 -50 534641998;-7058307366055 -51 534641994;\
    -9509311813021 -50 534641937;2757832839993 -51 534641934;-145630835585 -50 534641930;-1112\
    2468746225 -51 534641873;-3537317496689 -50 534641871;802033529405 -49 534641866;-58725791\
    86961 -51 534641743;-15743868139347 -51 534641679;3820087250001 -50 534641678;121871800951\
    49 -51 534641674;-4341428695011 -51 469693809;524745160061 -51 469693807;-8063335564857 -5\
    1 469693806;-42441426723 -48 469693804;-20494877773051 -51 469693803;-19899180499661 -51 4\
    69693580;15565520762269 -51 469693516;9624397440849 -51 469693515;-3506918535255 -50 46969\
    3451;-1139643653361 -51 266206704;8404859175451 -50 266206703;-9509311813021 -50 266206480\
    \x3b-11122468746225 -51 266206415"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 346 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (346 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (346 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (346 : Fin 376)) 4503599627370496 true 346 30 (by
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
    expand_routedSlice 346 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 346 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows346Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows347Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 347 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "7190239343101 -50 19566;11\
    024871319 -51 19567;1512894230147 -48 19567;1021087141211 -50 19568;5622956455745 -51 1942\
    7;10596377146533 -51 19531;-5949198499799 -51 19531;564388490135 -51 19553;-3392508416087 \
    -51 19458;326674436697 -47 19458;6927059640797 -51 19486;8091387184025 -51 19508;-63470159\
    3633 -48 19569;8754444922441 -51 19570;8939327529647 -50 19570;240410740905 -51 19571;-213\
    1590600911 -49 19572;5091176833045 -51 19573;-1691098659719 -50 19573;3146047638869 -50 19\
    574;-1740971003711 -51 19575;3810456098297 -51 19576;-1492550608095 -51 19576;18591353028\
    1 -46 19577;1085573091711 -51 19578;12043159470039 -51 19579;621275004477 -47 19580;-11344\
    6931849 -49 19580;-239930736483 -47 19581"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-239930736483 -47 19581;23716\
    53086059 -49 19580;12043159470039 -51 19579;1085573091711 -51 19578;185913530281 -46 19577;115\
    8952745101 -50 19576;-1740971003711 -51 19575;3146047638869 -50 19574;1708979513607 -51 19573;\
    -2131590600911 -49 19572;240410740905 -51 19571;26633099981735 -51 19570;-634701593633 -48 195\
    69;1021087141211 -50 19568;12114178712495 -51 19567;7190239343101 -50 19566;564388490135 -51 1\
    9553;2323589323367 -50 19531;8091387184025 -51 19508;6927059640797 -51 19486;1834282571065 -5\
    1 19458;5622956455745 -51 19427"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "12043159470039 -51 534773330;18591353028\
    1 -46 534773202;1158952745101 -50 534773138;1226601747005 -50 534772914;11195591857843 -51 534\
    772850;-7440789311933 -51 534772786;-1740971003711 -51 534772754;-634701593633 -48 534772306;7\
    731858871837 -51 534771890;16557280599767 -50 534771826;6857171819885 -50 534771762;1085573091\
    711 -51 534641874;2076257733843 -50 534641871;23918696546933 -51 534641864;26423638156241 -51 \
    534641862;3146047638869 -50 534641734;-10267333407355 -51 534641682;1708979513607 -51 53464167\
    0;8091387184025 -51 469693457;5622956455745 -51 469693455;240410740905 -51 469693453;187286203\
    2733 -49 469693451;26633099981735 -51 469693444;6481461217799 -51 469693442;-634701593633 -48 \
    469693440;1021087141211 -50 266206415;12114178712495 -51 266206408;7190239343101 -50 266206406"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 347 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (347 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (347 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (347 : Fin 376)) 4503599627370496 true 347 29 (by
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
    expand_routedSlice 347 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 347 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows347Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0173



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows346Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows347Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "12043159470039 -51 534773330;-56270101219\
    3 -50 534773202;-7058307366055 -51 534773198;1158952745101 -50 534773138;-145630835585 -50 534\
    773134;1226601747005 -50 534772914;-4056334388915 -51 534772910;11195591857843 -51 534772850;-\
    6493017649677 -50 534772846;-7440789311933 -51 534772786;15395314212769 -51 534772782;-1740971\
    003711 -51 534772754;3820087250001 -50 534772750;-634701593633 -48 534772306;718021801327 -51 \
    534771890;-8402866978641 -51 534771886;-20494877773051 -51 534771877;16557280599767 -50 534771\
    826;-270853733587 -47 534771822;9624397440849 -51 534771813;6857171819885 -50 534771762;-19083\
    41767475 -50 534771749;8404859175451 -50 534642225;-1139643653361 -51 534642001;908122399023 -\
    50 534641998;-7058307366055 -51 534641994;-9509311813021 -50 534641937;2757832839993 -51 53464\
    1934;-145630835585 -50 534641930;1085573091711 -51 534641874;-11122468746225 -51 534641873;-73\
    0529881423 -49 534641871;802033529405 -49 534641866;23918696546933 -51 534641864;2642363815624\
    1 -51 534641862;-5872579186961 -51 534641743;3146047638869 -50 534641734;-10267333407355 -51 5\
    34641682;-15743868139347 -51 534641679;3820087250001 -50 534641678;12187180095149 -51 53464167\
    4;1708979513607 -51 534641670;-4341428695011 -51 469693809;524745160061 -51 469693807;-8063335\
    564857 -51 469693806;-42441426723 -48 469693804;-20494877773051 -51 469693803;-19899180499661 \
    -51 469693580;15565520762269 -51 469693516;9624397440849 -51 469693515;8091387184025 -51 46969\
    3457;5622956455745 -51 469693455;240410740905 -51 469693453;238805530211 -50 469693451;2663309\
    9981735 -51 469693444;6481461217799 -51 469693442;-634701593633 -48 469693440;-1139643653361 -\
    51 266206704;8404859175451 -50 266206703;-9509311813021 -50 266206480;-9080294463803 -51 26620\
    6415;12114178712495 -51 266206408;7190239343101 -50 266206406"

theorem rowsMatch : ReplayPlan346350.merge 68 2665459761140952406808241275192755273
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows346Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows347Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows346Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows347Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows346Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows347Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows346Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows347Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows346Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows347Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0173
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0086



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0172.source ++
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0173.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "12043159470039 -51 534773330;-5627010\
    12193 -50 534773202;-7058307366055 -51 534773198;4819615585507 -50 534773138;543502178273\
    5 -51 534773134;-2559983016211 -48 534773133;10600617475311 -51 534773132;1226601747005 -5\
    0 534772914;-4056334388915 -51 534772910;-1136331080469 -47 534772908;11195591857843 -51 5\
    34772850;-6493017649677 -50 534772846;7733262798139 -51 534772845;527442299417 -49 5347728\
    44;-7440789311933 -51 534772786;15395314212769 -51 534772782;-7791112144815 -50 534772780;\
    -1740971003711 -51 534772754;3820087250001 -50 534772750;717284923979 -48 534772748;-63470\
    1593633 -48 534772306;718021801327 -51 534771890;-8402866978641 -51 534771886;-20494877773\
    051 -51 534771877;7395384669601 -49 534771826;27401898036285 -51 534771822;18879395747323 \
    -51 534771821;-2542751144331 -51 534771820;35055219917377 -51 534771813;-971576702239 -50 \
    534771812;14991782122351 -51 534771811;6857171819885 -50 534771762;-1908341767475 -50 5347\
    71749;-6768142915417 -51 534771747;8404859175451 -50 534642225;-12188735312763 -51 5346420\
    01;6355286555961 -51 534641999;-255303490685 -51 534641998;2213068260005 -47 534641994;-95\
    09311813021 -50 534641937;-5636280042871 -49 534641934;12465151547649 -51 534641933;-49619\
    321269 -49 534641930;-8486544807121 -50 534641929;10600617475311 -51 534641928;10855730917\
    11 -51 534641874;-11122468746225 -51 534641873;-730529881423 -49 534641871;14682038034721 \
    -51 534641866;18013127120659 -51 534641864;26423638156241 -51 534641862;-5872579186961 -5\
    1 534641743;5258924307321 -51 534641736;3146047638869 -50 534641734;-10267333407355 -51 53\
    4641682;-15743868139347 -51 534641679;3820087250001 -50 534641678;503195321161 -50 5346416\
    76;12187180095149 -51 534641674;-1876167250161 -50 534641672;1708979513607 -51 534641670;-\
    4341428695011 -51 469693809;524745160061 -51 469693807;-8063335564857 -51 469693806;-42441\
    426723 -48 469693804;-20494877773051 -51 469693803;-19899180499661 -51 469693580;-28907714\
    57101 -51 469693521;-969342864579 -49 469693519;30077761249219 -51 469693518;1722331728672\
    7 -51 469693516;35055219917377 -51 469693515;22549883160961 -51 469693514;-1835243706819 -\
    50 469693512;-971576702239 -50 469693511;284331755441 -48 469693509;-4817405187859 -51 469\
    693507;14991782122351 -51 469693506;8091387184025 -51 469693457;5622956455745 -51 46969345\
    5;240410740905 -51 469693453;238805530211 -50 469693451;26633099981735 -51 469693444;29484\
    38696669 -51 469693442;-634701593633 -48 469693440;-1139643653361 -51 266206704;8404859175\
    451 -50 266206703;-12663337070081 -51 266206480;-5524545829701 -50 266206479;-46568285416\
    3 -49 266206477;-2071548288731 -51 266206476;-5633499067811 -51 266206473;42467399526135 -\
    51 266206472;-9080294463803 -51 266206415;5897020657399 -49 266206408;7190239343101 -50 26\
    6206406"

theorem rowsMatch : ReplayPlan346350.merge 113
    (certificateNumeral% "882773397277683501570514969826992609567816339285479604885")
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0172.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0173.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0172.checked.append
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0173.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0172.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0173.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0172.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0173.keysMatch).trans
    (ReplayPlan346350.keys EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0172.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0173.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0086
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows348Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 348 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "19759081030975 -51 19582;-\
    4003100284127 -51 19583;-2471929386327 -51 19584;-1796057215229 -49 19428;-1981351030153 -\
    49 19532;11324427909969 -51 19533;-4985452487291 -50 19554;-5234739276455 -51 19459;-25691\
    59958491 -49 19460;5220652064641 -51 19487;-13346192971859 -51 19509;1389997889519 -51 195\
    70;959919200467 -50 19585;-2821198488531 -51 19586;7304049811545 -51 19587;-8479210565861 \
    -51 19588;-11704267039595 -51 19589;-3067012263031 -50 19590;-781148116187 -50 19591;-5047\
    82463249 -50 19592;7779692689295 -51 19593;7801299948571 -50 19594;-14918649286567 -51 195\
    95;-5048184140963 -51 19596;-3904085913753 -51 19597;-13938759718657 -51 19598;-6610050274\
    349 -51 19599;-778735884069 -49 19600"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-3904085913753 -51 534773138;-1491864\
    9286567 -51 534773137;7801299948571 -50 534773136;7779692689295 -51 534773135;-23386198843\
    25 -50 534772908;-12744074800411 -51 534772845;-6410756689563 -49 534772844;-169092433835\
    3 -48 534772783;-504782463249 -50 534772748;1389997889519 -51 534771826;-2666855163037 -5\
    1 534771822;4251614710719 -50 534771821;-3002782859839 -50 534771820;5220652064641 -51 534\
    771818;-2569159958491 -49 534771817;-5234739276455 -51 534771816;-20530421832775 -51 53477\
    1752;-18033592822843 -51 534641999;3260310118233 -50 534641934;-4003100284127 -51 53464193\
    3;-3079533514681 -50 534641930;19759081030975 -51 534641929;-5048184140963 -51 534641871;-\
    3904085913753 -51 534641866;-781148116187 -50 534641738;-9488775492359 -51 534641679;-3067\
    012263031 -50 534641678;-11704267039595 -51 534641674;-13346192971859 -51 469693585;-17960\
    57215229 -49 469693583;7304049811545 -51 469693582;-4985452487291 -50 469693580;5220652064\
    641 -51 469693579;-2821198488531 -51 469693578;959919200467 -50 469693573;11324427909969 -\
    51 469693514;-2569159958491 -49 469693513;-1981351030153 -49 469693509;-5234739276455 -51 \
    469693508;1389997889519 -51 469693444;-2471929386327 -51 266206480;-4003100284127 -51 2662\
    06477;19759081030975 -51 266206473"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 348 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (348 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (348 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (348 : Fin 376)) 4503599627370496 true 348 28 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 348 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 348 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows348Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows349Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 349 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "360920226941 -46 19582;-359664\
    240329 -51 19584;4970245736091 -51 19428;1215237011325 -50 19533;-1161525589483 -50 19532;7951\
    136747201 -51 19554;-635281112857 -51 19460;1518373592413 -51 19459;4050297830045 -49 19487;35\
    42792111103 -49 19509;6098116355847 -51 19570;-437586232375 -49 19586;2326951932499 -50 19585;\
    -9205447130815 -51 19587;-8670015419305 -51 19588;5346188529231 -51 19590;10571667682759 -51 1\
    9589;667630262027 -48 19591;8771944711591 -51 19592;-2405123206893 -50 19594;3791121746305 -5\
    0 19593;4164728869945 -50 19595;-525645667185 -51 19596;7088318680363 -51 19597;573969339575 -\
    47 19599;-1508331726519 -51 19598;1202772365819 -51 19600"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "7088318680363 -51 534773138;416472886994\
    5 -50 534773137;-2405123206893 -50 534773136;3791121746305 -50 534773135;6543814462035 -51 534\
    772908;14529697962431 -51 534772845;566458497265 -47 534772844;-4597830543245 -50 534772783;87\
    71944711591 -51 534772748;6098116355847 -51 534771826;-627155191807 -50 534771822;34006454657\
    5 -50 534771821;145678292877 -47 534771820;4050297830045 -49 534771818;-635281112857 -51 53477\
    1817;1518373592413 -51 534771816;19141414180503 -51 534771752;9532230105709 -51 534641999;4013\
    598779085 -51 534641934;6073911766091 -51 534641930;360920226941 -46 534641929;-525645667185 -\
    51 534641871;7088318680363 -51 534641866;667630262027 -48 534641738;50964646143 -50 534641679;\
    5346188529231 -51 534641678;10571667682759 -51 534641674;3542792111103 -49 469693585;497024573\
    6091 -51 469693583;-9205447130815 -51 469693582;7951136747201 -51 469693580;4050297830045 -49 \
    469693579;-437586232375 -49 469693578;2326951932499 -50 469693573;1215237011325 -50 469693514;\
    -635281112857 -51 469693513;-1161525589483 -50 469693509;1518373592413 -51 469693508;609811635\
    5847 -51 469693444;-359664240329 -51 266206480;360920226941 -46 266206473"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 349 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (349 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (349 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (349 : Fin 376)) 4503599627370496 true 349 27 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 349 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 349 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows349Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0174



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows348Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows349Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1592116383305 -50 534773138;-658919154667\
    7 -51 534773137;2698088370839 -49 534773136;15361936181905 -51 534773135;1866574693385 -51 534\
    772908;446405790505 -49 534772845;-4144922700503 -49 534772844;-11361527896657 -50 534772783;7\
    762379785093 -51 534772748;3744057122683 -50 534771826;-3921165546651 -51 534771822;2295839628\
    647 -49 534771821;-1837356516823 -50 534771820;21421843384821 -51 534771818;-10911920946821 -5\
    1 534771817;-1858182842021 -50 534771816;-86812978267 -47 534771752;-4250681358567 -50 5346419\
    99;10534219015551 -51 534641934;-4003100284127 -51 534641933;-85155263271 -51 534641930;313085\
    28293087 -51 534641929;-1393457452037 -49 534641871;1592116383305 -50 534641866;1889372931921 \
    -50 534641738;-9386846200073 -51 534641679;-787835996831 -51 534641678;-283149839209 -49 53464\
    1674;824975472553 -51 469693585;-2213983124825 -51 469693583;-950698659635 -50 469693582;-2019\
    768227381 -51 469693580;21421843384821 -51 469693579;-4571543418031 -51 469693578;164343556648\
    3 -49 469693573;13754901932619 -51 469693514;-10911920946821 -51 469693513;-5124227649789 -50 \
    469693509;-1858182842021 -50 469693508;3744057122683 -50 469693444;-88487300833 -46 266206480;\
    -4003100284127 -51 266206477;31308528293087 -51 266206473"

theorem rowsMatch : ReplayPlan346350.merge 84 41909428413306594967333546
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows348Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows349Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows348Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows349Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows348Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows349Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows348Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows349Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows348Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows349Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0174
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows350Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 350 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "31079853670679 -52 19601;-6916\
    488624933 -51 19429;-19211287772589 -51 19534;-11426604539881 -51 19534;-12915692798969 -51 19\
    555;479462968193 -50 19461;-6608153899629 -51 19461;562688632485 -49 19488;-3000278195833 -50 \
    19510;3978007046807 -51 19571;-4150598835477 -51 19587;-2005287246459 -50 19587;2024082981801 \
    -49 19602;54344613547 -50 19603;-247246251835 -47 19604;-9979174786821 -51 19604;-152398133095\
    7 -51 19605;-234690899463 -51 19606;4125638493837 -51 19607;-973493229855 -48 19607;3474723402\
    221 -50 19608;-2581206069395 -51 19609;-4348812854391 -51 19610;-872635271035 -50 19611;-12015\
    3956867 -48 19611;2211008931879 -50 19612"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "2211008931879 -50 19612;-1353\
    251098503 -50 19611;-4348812854391 -51 19610;-2581206069395 -51 19609;3474723402221 -50 19608;\
    -3662307345003 -51 19607;-234690899463 -51 19606;-1523981330957 -51 19605;-13935114816181 -51 \
    19604;54344613547 -50 19603;2024082981801 -49 19602;31079853670679 -52 19601;-8161173328395 -5\
    1 19587;3978007046807 -51 19571;-12915692798969 -51 19555;-15318946156235 -50 19534;-300027819\
    5833 -50 19510;562688632485 -49 19488;-5649227963243 -51 19461;-6916488624933 -51 19429"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-4348812854391 -51 534773202;347472340222\
    1 -50 534773201;-3662307345003 -51 534773137;2898036532801 -51 534772910;-16641617013187 -51 5\
    34772846;-2472516842301 -51 534772785;-234690899463 -51 534772750;3978007046807 -51 534771890;\
    -4819360871765 -51 534771886;562688632485 -49 534771882;-38799065640865 -51 534771822;-5649227\
    963243 -51 534771818;-12917045016599 -51 534771754;1421433083525 -48 534642001;31079853670679 \
    -52 534641998;-6368809542009 -51 534641937;-3465009461893 -50 534641873;-1523981330957 -51 534\
    641745;-7030558244275 -50 534641681;-3000278195833 -50 469693873;-6916488624933 -51 469693871;\
    2024082981801 -49 469693870;-12915692798969 -51 469693806;562688632485 -49 469693805;-81611733\
    28395 -51 469693582;-15318946156235 -50 469693518;-5649227963243 -51 469693517;3978007046807 -\
    51 469693453;31079853670679 -52 266206704"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 350 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (350 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (350 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (350 : Fin 376)) 4503599627370496 true 350 26 (by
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
    expand_routedSlice 350 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 350 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows350Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows351Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 351 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "25944939683207 -52 19412;4\
    9991712841 -45 19416;-1103872641137 -51 19416;2255366140871 -50 19417;371091989181 -50 194\
    13;13620408752169 -51 19413;5950350374271 -51 19414;4615565158589 -50 19415;-967723743891 \
    -48 19418;-1179626445375 -49 19419;88610500991 -49 19419;-4850974252321 -50 19420;-6188292\
    0745 -49 19430;-606672193769 -49 19434;3955243136849 -51 19434;5964475222589 -51 19435;262\
    5791681739 -50 19436;-6808645608787 -51 19431;-481766372939 -48 19431;-1458327321011 -50 1\
    9432;-7286072631 -43 19433;255765945669 -48 19437;2807157368325 -51 19438;12931015997 -45 \
    19438;-4888304521737 -51 19439"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-4888304521737 -51 19439;\
    3634742392133 -51 19438;255765945669 -48 19437;2625791681739 -50 19436;5964475222589 -51 1\
    9435;1528554361773 -51 19434;-7286072631 -43 19433;-1458327321011 -50 19432;-1066277659229\
    9 -51 19431;-61882920745 -49 19430;-4850974252321 -50 19420;-17047124131 -43 19419;-967723\
    743891 -48 19418;2255366140871 -50 19417;2095596980687 -51 19416;4615565158589 -50 19415;5\
    950350374271 -51 19414;14362592730531 -51 19413;25944939683207 -52 19412"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "255765945669 -48 534772786;5964475222\
    589 -51 534772782;1528554361773 -51 534772780;-4888304521737 -51 534772778;3634742392133 -\
    51 534772776;2625791681739 -50 534772774;-1458327321011 -50 534772773;-10662776592299 -51 \
    534772771;-61882920745 -49 534772769;-7286072631 -43 534772737;-967723743891 -48 534641746\
    \x3b2255366140871 -50 534641745;2095596980687 -51 534641743;-4850974252321 -50 534641738;-\
    17047124131 -43 534641736;5950350374271 -51 534641733;25944939683207 -52 534641730;2557659\
    45669 -48 534641682;-4888304521737 -51 534641678;3634742392133 -51 534641676;596447522258\
    9 -51 534641674;1528554361773 -51 534641672;2625791681739 -50 534641670;11445938088509 -5\
    1 534641669;-10662776592299 -51 534641667;4615565158589 -50 534641666;-7286072631 -43 5346\
    41665;-61882920745 -49 534641664;-4850974252321 -50 266206320;2255366140871 -50 266206319;\
    -17047124131 -43 266206313;2095596980687 -51 266206312;-967723743891 -48 266206310;4615565\
    158589 -50 266206308;25944939683207 -52 266206307;5950350374271 -51 266206275;143625927305\
    31 -51 266206211"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 351 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (351 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (351 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (351 : Fin 376)) 4503599627370496 true 351 25 (by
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
    expand_routedSlice 351 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 351 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows351Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0175



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows350Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows351Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-4348812854391 -51 534773202;347472340222\
    1 -50 534773201;-3662307345003 -51 534773137;2898036532801 -51 534772910;-16641617013187 -51 5\
    34772846;255765945669 -48 534772786;-2472516842301 -51 534772785;5964475222589 -51 534772782;1\
    528554361773 -51 534772780;-4888304521737 -51 534772778;3634742392133 -51 534772776;2625791681\
    739 -50 534772774;-1458327321011 -50 534772773;-10662776592299 -51 534772771;-61882920745 -49 \
    534772769;-234690899463 -51 534772750;-7286072631 -43 534772737;3978007046807 -51 534771890;-4\
    819360871765 -51 534771886;562688632485 -49 534771882;-38799065640865 -51 534771822;-564922796\
    3243 -51 534771818;-12917045016599 -51 534771754;1421433083525 -48 534642001;31079853670679 -5\
    2 534641998;-6368809542009 -51 534641937;-3465009461893 -50 534641873;-967723743891 -48 534641\
    746;2986750950785 -51 534641745;2095596980687 -51 534641743;-4850974252321 -50 534641738;-1704\
    7124131 -43 534641736;5950350374271 -51 534641733;25944939683207 -52 534641730;255765945669 -4\
    8 534641682;-7030558244275 -50 534641681;-4888304521737 -51 534641678;3634742392133 -51 534641\
    676;5964475222589 -51 534641674;1528554361773 -51 534641672;2625791681739 -50 534641670;114459\
    38088509 -51 534641669;-10662776592299 -51 534641667;4615565158589 -50 534641666;-7286072631 -\
    43 534641665;-61882920745 -49 534641664;-3000278195833 -50 469693873;-6916488624933 -51 469693\
    871;2024082981801 -49 469693870;-12915692798969 -51 469693806;562688632485 -49 469693805;-8161\
    173328395 -51 469693582;-15318946156235 -50 469693518;-5649227963243 -51 469693517;39780070468\
    07 -51 469693453;31079853670679 -52 266206704;-4850974252321 -50 266206320;2255366140871 -50 2\
    66206319;-17047124131 -43 266206313;2095596980687 -51 266206312;-967723743891 -48 266206310;46\
    15565158589 -50 266206308;25944939683207 -52 266206307;5950350374271 -51 266206275;14362592730\
    531 -51 266206211"

theorem rowsMatch : ReplayPlan346350.merge 66 1650585538521605781641839616
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows350Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows351Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows350Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows351Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows350Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows351Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows350Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows351Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows350Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows351Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0175
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0087



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0174.source ++
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0175.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-4348812854391 -51 534773202;347472340222\
    1 -50 534773201;1592116383305 -50 534773138;-320359340365 -46 534773137;2698088370839 -49 5347\
    73136;15361936181905 -51 534773135;2898036532801 -51 534772910;1866574693385 -51 534772908;-16\
    641617013187 -51 534772846;446405790505 -49 534772845;-4144922700503 -49 534772844;25576594566\
    9 -48 534772786;-2472516842301 -51 534772785;-11361527896657 -50 534772783;5964475222589 -51 5\
    34772782;1528554361773 -51 534772780;-4888304521737 -51 534772778;3634742392133 -51 534772776;\
    2625791681739 -50 534772774;-1458327321011 -50 534772773;-10662776592299 -51 534772771;-618829\
    20745 -49 534772769;-234690899463 -51 534772750;7762379785093 -51 534772748;-7286072631 -43 53\
    4772737;3978007046807 -51 534771890;-4819360871765 -51 534771886;562688632485 -49 534771882;37\
    44057122683 -50 534771826;-10680057796879 -49 534771822;2295839628647 -49 534771821;-183735651\
    6823 -50 534771820;7886307710789 -50 534771818;-10911920946821 -51 534771817;-1858182842021 -5\
    0 534771816;-12917045016599 -51 534771754;-86812978267 -47 534771752;1421433083525 -48 5346420\
    01;-4250681358567 -50 534641999;31079853670679 -52 534641998;-6368809542009 -51 534641937;1053\
    4219015551 -51 534641934;-4003100284127 -51 534641933;-85155263271 -51 534641930;3130852829308\
    7 -51 534641929;-3465009461893 -50 534641873;-1393457452037 -49 534641871;1592116383305 -50 53\
    4641866;-967723743891 -48 534641746;2986750950785 -51 534641745;2095596980687 -51 534641743;-1\
    85100082525 -46 534641738;-17047124131 -43 534641736;5950350374271 -51 534641733;2594493968320\
    7 -52 534641730;255765945669 -48 534641682;-7030558244275 -50 534641681;-9386846200073 -51 534\
    641679;-709517564821 -48 534641678;3634742392133 -51 534641676;4831875865753 -51 534641674;152\
    8554361773 -51 534641672;2625791681739 -50 534641670;11445938088509 -51 534641669;-10662776592\
    299 -51 534641667;4615565158589 -50 534641666;-7286072631 -43 534641665;-61882920745 -49 53464\
    1664;-3000278195833 -50 469693873;-6916488624933 -51 469693871;2024082981801 -49 469693870;-12\
    915692798969 -51 469693806;562688632485 -49 469693805;824975472553 -51 469693585;-221398312482\
    5 -51 469693583;-10062570647665 -51 469693582;-2019768227381 -51 469693580;21421843384821 -51 \
    469693579;-4571543418031 -51 469693578;1643435566483 -49 469693573;-15318946156235 -50 4696935\
    18;-5649227963243 -51 469693517;13754901932619 -51 469693514;-10911920946821 -51 469693513;-51\
    24227649789 -50 469693509;-1858182842021 -50 469693508;3978007046807 -51 469693453;37440571226\
    83 -50 469693444;31079853670679 -52 266206704;-88487300833 -46 266206480;-4003100284127 -51 26\
    6206477;31308528293087 -51 266206473;-4850974252321 -50 266206320;2255366140871 -50 266206319;\
    -17047124131 -43 266206313;2095596980687 -51 266206312;-967723743891 -48 266206310;46155651585\
    89 -50 266206308;25944939683207 -52 266206307;5950350374271 -51 266206275;14362592730531 -51 2\
    66206211"

theorem rowsMatch : ReplayPlan346350.merge 108
    101774592403041800249784530520968547289316554080063621
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0174.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0175.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0174.checked.append
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0175.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0174.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0175.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0174.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0175.keysMatch).trans
    (ReplayPlan346350.keys EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0174.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0175.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0087
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge02Part0043



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0086.source ++
    EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0087.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "12043159470039 -51 534773330;-5474214\
    878777 -51 534773202;3474723402221 -50 534773201;-7058307366055 -51 534773198;160293299220\
    3 -48 534773138;-320359340365 -46 534773137;2698088370839 -49 534773136;15361936181905 -5\
    1 534773135;5435021782735 -51 534773134;-2559983016211 -48 534773133;10600617475311 -51 53\
    4773132;1226601747005 -50 534772914;-579148928057 -50 534772910;-16314722594119 -51 534772\
    908;11195591857843 -51 534772850;-29627652312541 -51 534772846;9518885960159 -51 534772845\
    \x3b-1808740200543 -48 534772844;-5394661746581 -51 534772786;-2472516842301 -51 534772785\
    \x3b-11361527896657 -50 534772783;10679894717679 -50 534772782;-14053669927857 -51 5347727\
    80;-4888304521737 -51 534772778;3634742392133 -51 534772776;2625791681739 -50 534772774;-1\
    458327321011 -50 534772773;-10662776592299 -51 534772771;-61882920745 -49 534772769;-17409\
    71003711 -51 534772754;7405483600539 -51 534772750;13500659176925 -51 534772748;-728607263\
    1 -43 534772737;-634701593633 -48 534772306;2348014424067 -50 534771890;-6611113925203 -5\
    0 534771886;562688632485 -49 534771882;-20494877773051 -51 534771877;18534826461885 -50 53\
    4771826;-15318333151231 -51 534771822;28062754261911 -51 534771821;-6217464177977 -51 5347\
    71820;7886307710789 -50 534771818;-10911920946821 -51 534771817;-1858182842021 -50 5347718\
    16;35055219917377 -51 534771813;-971576702239 -50 534771812;14991782122351 -51 534771811;6\
    857171819885 -50 534771762;-12917045016599 -51 534771754;-86812978267 -47 534771752;-19083\
    41767475 -50 534771749;-6768142915417 -51 534771747;8404859175451 -50 534642225;-817270644\
    563 -51 534642001;-2146076161173 -51 534641999;30569246689309 -52 534641998;2213068260005 \
    -47 534641994;-25387433168051 -51 534641937;-12010901155933 -51 534641934;4231025631761 -5\
    0 534641933;-283632548347 -51 534641930;14335438678845 -51 534641929;10600617475311 -51 53\
    4641928;1085573091711 -51 534641874;-18052487670011 -51 534641873;-530996833365 -47 534641\
    871;17866270801331 -51 534641866;18013127120659 -51 534641864;26423638156241 -51 534641862\
    \x3b-967723743891 -48 534641746;2986750950785 -51 534641745;-1888491103137 -50 534641743;-\
    185100082525 -46 534641738;894860529785 -51 534641736;3146047638869 -50 534641734;59503503\
    74271 -51 534641733;25944939683207 -52 534641730;-8221205842003 -51 534641682;-70305582442\
    75 -50 534641681;-6282678584855 -49 534641679;982016990717 -50 534641678;4641133034455 -5\
    1 534641676;8509527980451 -50 534641674;-2223780138549 -51 534641672;6960562877085 -51 534\
    641670;11445938088509 -51 534641669;-10662776592299 -51 534641667;4615565158589 -50 534641\
    666;-7286072631 -43 534641665;-61882920745 -49 534641664;-3000278195833 -50 469693873;-691\
    6488624933 -51 469693871;2024082981801 -49 469693870;-4341428695011 -51 469693809;52474516\
    0061 -51 469693807;-10489514181913 -50 469693806;562688632485 -49 469693805;-42441426723 -\
    48 469693804;-20494877773051 -51 469693803;824975472553 -51 469693585;-2213983124825 -51 4\
    69693583;-10062570647665 -51 469693582;-10959474363521 -50 469693580;21421843384821 -51 46\
    9693579;-4571543418031 -51 469693578;1643435566483 -49 469693573;-2890771457101 -51 469693\
    521;-969342864579 -49 469693519;-560131063251 -51 469693518;-5649227963243 -51 469693517;1\
    7223317286727 -51 469693516;35055219917377 -51 469693515;9076196273395 -49 469693514;-1091\
    1920946821 -51 469693513;-1835243706819 -50 469693512;-971576702239 -50 469693511;-3986900\
    628025 -50 469693509;-1858182842021 -50 469693508;-4817405187859 -51 469693507;14991782122\
    351 -51 469693506;8091387184025 -51 469693457;5622956455745 -51 469693455;65912777933 -45 \
    469693453;238805530211 -50 469693451;34121214227101 -51 469693444;2948438696669 -51 469693\
    442;-634701593633 -48 469693440;28800566363957 -52 266206704;8404859175451 -50 266206703;-\
    15494930696737 -51 266206480;-5524545829701 -50 266206479;-5865831700779 -51 266206477;-20\
    71548288731 -51 266206476;6418757306319 -49 266206473;42467399526135 -51 266206472;-908029\
    4463803 -51 266206415;5897020657399 -49 266206408;7190239343101 -50 266206406;-48509742523\
    21 -50 266206320;2255366140871 -50 266206319;-17047124131 -43 266206313;2095596980687 -51 \
    266206312;-967723743891 -48 266206310;4615565158589 -50 266206308;25944939683207 -52 26620\
    6307;5950350374271 -51 266206275;14362592730531 -51 266206211"

theorem rowsMatch : ReplayPlan346350.merge 197
    (certificateNumeral% "101179512058117336079182011980354490754200449478426116275339403438970\
    6713948247576")
    EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0086.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0087.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0086.checked.append
    EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0087.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0086.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0087.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0086.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0087.keysMatch).trans
    (ReplayPlan346350.keys EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0086.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0087.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge02Part0043
end
end

section
section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows352Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 352 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "39799699941235 -52 19521;87066\
    29989569 -51 19522;503871647897 -46 19523;-762140522519 -49 19444;10594699242989 -51 19445;-50\
    00228830869 -51 19477;830569063093 -48 19500;2605204916095 -51 19524;267802956253 -50 19525;54\
    95758717499 -51 19526;-6743467090735 -51 19527;-3569560834747 -51 19535;9262607443041 -51 1954\
    0;775005758103 -50 19541;-3531590903635 -50 19542;-1490005971133 -50 19543;1636546180693 -51 1\
    9536;-876605565195 -51 19537;-1639963096567 -50 19538;4511998376711 -50 19539;755183218047 -5\
    1 19544;5711885691913 -51 19545;1153952590369 -50 19546;-1502785982333 -49 19547"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "755183218047 -51 534773138;-353159090363\
    5 -50 534773134;775005758103 -50 534773133;9262607443041 -51 534773132;-4645535061233 -50 5347\
    72908;1431299615543 -51 534772845;3674215936303 -50 534772844;-6549572777013 -51 534772780;451\
    1998376711 -50 534772748;503871647897 -46 534642001;-6743467090735 -51 534641999;870662998956\
    9 -51 534641998;39799699941235 -52 534641994;-515385211833 -51 534641934;1153952590369 -50 534\
    641933;-1631893973691 -49 534641930;7261897208119 -51 534641929;9262607443041 -51 534641928;26\
    05204916095 -51 534641866;-2224828724219 -51 534641864;-5000228830869 -51 534641738;-163996309\
    6567 -50 534641736;830569063093 -48 534641679;10594699242989 -51 534641678;8147391188227 -51 5\
    34641676;-762140522519 -49 534641674;-966507327027 -50 534641672;-6743467090735 -51 266206480;\
    503871647897 -46 266206479;5495758717499 -51 266206477;8706629989569 -51 266206476;26780295625\
    3 -50 266206473;39799699941235 -52 266206472;2605204916095 -51 266206408;830569063093 -48 2662\
    06313;-5000228830869 -51 266206280;10594699242989 -51 266206220;-762140522519 -49 266206216"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 352 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (352 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (352 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (352 : Fin 376)) 4503599627370496 true 352 24 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 352 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 352 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows352Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows353Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 353 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "20644678108661 -51 19521;15158\
    4670239 -51 19523;-5935712347263 -51 19445;538714402039 -48 19444;1672268433249 -50 19477;-463\
    5752531287 -51 19500;697208116577 -51 19524;-3556382446441 -51 19526;-4760454736987 -50 19525;\
    3527321170757 -51 19527;-650378447695 -49 19535;2628606562231 -50 19541;-10435016714101 -51 19\
    540;-2779004671103 -50 19542;502713592003 -51 19543;2116578364745 -51 19537;-438165155755 -50 \
    19536;-3500006040335 -49 19538;1075661144059 -50 19539;-15989363137093 -51 19544;548338422391\
    3 -51 19546;-3007284307331 -51 19545;5734656275927 -51 19547"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-15989363137093 -51 534773138;-2779004671\
    103 -50 534773134;2628606562231 -50 534773133;-10435016714101 -51 534773132;-8265367885413 -5\
    1 534772908;3799981294329 -50 534772845;-3883614618841 -51 534772844;-2098800198777 -51 534772\
    780;1075661144059 -50 534772748;151584670239 -51 534642001;3527321170757 -51 534641999;2064467\
    8108661 -51 534641994;1089136914743 -50 534641934;5483384223913 -51 534641933;-3769729704045 -\
    49 534641930;2249928817131 -51 534641929;-10435016714101 -51 534641928;697208116577 -51 534641\
    866;-7743324772545 -50 534641864;1672268433249 -50 534641738;-3500006040335 -49 534641736;-463\
    5752531287 -51 534641679;-5935712347263 -51 534641678;4267900652863 -51 534641676;53871440203\
    9 -48 534641674;-1738922051145 -50 534641672;3527321170757 -51 266206480;151584670239 -51 2662\
    06479;-3556382446441 -51 266206477;-4760454736987 -50 266206473;20644678108661 -51 266206472;6\
    97208116577 -51 266206408;-4635752531287 -51 266206313;1672268433249 -50 266206280;-5935712347\
    263 -51 266206220;538714402039 -48 266206216"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 353 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (353 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (353 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (353 : Fin 376)) 4503599627370496 true 353 23 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 353 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 353 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows353Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0176



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows352Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows353Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-7617089959523 -50 534773138;-31552977873\
    69 -49 534773134;1701806160167 -49 534773133;-293102317765 -49 534773132;-17556438007879 -51 5\
    34772908;9031262204201 -51 534772845;3464817253765 -51 534772844;-4324186487895 -50 534772780;\
    2793829760385 -49 534772748;16275477402943 -51 534642001;-1608072959989 -50 534641999;87066299\
    89569 -51 534641998;81089056158557 -52 534641994;1662888617653 -51 534641934;7791289404651 -5\
    1 534641933;-675202959717 -46 534641930;4755913012625 -50 534641929;-293102317765 -49 53464192\
    8;103200407271 -46 534641866;-17711478269309 -51 534641864;-1655691964371 -51 534641738;-86399\
    75177237 -50 534641736;2008799973457 -51 534641679;2329493447863 -50 534641678;6207645920545 -\
    50 534641676;315288281559 -49 534641674;-676357344543 -48 534641672;-1608072959989 -50 2662064\
    80;16275477402943 -51 266206479;969688135529 -50 266206477;8706629989569 -51 266206476;-224632\
    5890367 -49 266206473;81089056158557 -52 266206472;103200407271 -46 266206408;2008799973457 -5\
    1 266206313;-1655691964371 -51 266206280;2329493447863 -50 266206220;315288281559 -49 26620621\
    6"

theorem rowsMatch : ReplayPlan346350.merge 74 50369603307600326863530
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows352Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows353Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows352Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows353Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows352Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows353Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows352Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows353Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows352Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows353Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0176
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows354Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 354 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "16588616245753 -51 19548;-\
    2344955795317 -50 19446;6028848883387 -51 19446;554857937699 -50 19478;13142711172141 -51 \
    19501;7407340619693 -51 19549;739658115311 -51 19550;-8433284378145 -51 19550;-17678569350\
    15 -51 19551;113896590141 -51 19556;7460801531941 -51 19560;1770980530321 -50 19560;211673\
    1283529 -50 19561;459711808479 -47 19562;-20303816937489 -51 19557;3575658197375 -49 19557\
    \x3b-4520080839805 -51 19558;3535985916673 -51 19559;1944582422163 -51 19563;1182437243377\
    1 -51 19564;7205317520831 -51 19564;4180032861343 -51 19565"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "4180032861343 -51 19565;9\
    514844977301 -50 19564;1944582422163 -51 19563;459711808479 -47 19562;2116731283529 -50 19\
    561;11002762592583 -51 19560;3535985916673 -51 19559;-4520080839805 -51 19558;-60011841479\
    89 -51 19557;113896590141 -51 19556;-1767856935015 -51 19551;-3846813131417 -50 19550;7407\
    340619693 -51 19549;16588616245753 -51 19548;13142711172141 -51 19501;554857937699 -50 194\
    78;1338937292753 -51 19446"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1944582422163 -51 534773202;211673128\
    3529 -50 534773198;11002762592583 -51 534773134;-170023989231 -50 534772910;1302850580661\
    3 -51 534772846;7469285525805 -51 534772782;3535985916673 -51 534772750;16588616245753 -5\
    1 534642225;-1767856935015 -51 534642001;4180032861343 -51 534641998;2116731283529 -50 534\
    641994;-3846813131417 -50 534641937;9514844977301 -50 534641934;11002762592583 -51 5346419\
    30;7407340619693 -51 534641873;1944582422163 -51 534641871;459711808479 -47 534641866;5548\
    57937699 -50 534641745;-4520080839805 -51 534641743;7240824232447 -50 534641681;-600118414\
    7989 -51 534641679;3535985916673 -51 534641678;113896590141 -51 534641674;-1767856935015 -\
    51 266206704;16588616245753 -51 266206703;-3846813131417 -50 266206480;7407340619693 -51 2\
    66206415;13142711172141 -51 266206320;554857937699 -50 266206287;1338937292753 -51 2662062\
    23"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 354 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (354 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (354 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (354 : Fin 376)) 4503599627370496 true 354 22 (by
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
    expand_routedSlice 354 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 354 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows354Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows355Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 355 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "3042625362337 -49 19440;92\
    7378114391 -48 19441;-2971213811161 -51 19442;-2869342708779 -50 19443;11148161622701 -51 \
    19447;28609836715 -50 19448;-3772621025645 -51 19449;774783198645 -51 19450;3598236705805 \
    -51 19462;-2711447291993 -50 19467;5096110093407 -50 19468;-1164545964729 -50 19469;142755\
    922881 -50 19470;-1525817360655 -50 19463;1370872774337 -51 19464;-1150910568721 -49 19465\
    \x3b560620910617 -48 19466;2772889331227 -51 19471;-1652641928019 -51 19472;263709789881 -\
    49 19473;-1266434424241 -51 19474"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2772889331227 -51 534772850;-116454596472\
    9 -50 534772846;5096110093407 -50 534772845;-2711447291993 -50 534772844;-1266434424241 -51 53\
    4772842;263709789881 -49 534772841;-1652641928019 -51 534772840;-1150910568721 -49 534772837;1\
    370872774337 -51 534772836;-1525817360655 -50 534772835;142755922881 -50 534772776;35982367058\
    05 -51 534772771;560620910617 -48 534772739;142755922881 -50 534641682;-1410371577527 -50 5346\
    41679;7474438320693 -51 534641676;-7018316838575 -51 534641672;1740131369241 -48 534641670;234\
    4518573183 -51 534641667;-7574856086045 -51 534641666;8789897689465 -51 534641665;455943336401\
    9 -50 534641664;774783198645 -51 266206223;-3772621025645 -51 266206220;28609836715 -50 266206\
    216;11148161622701 -51 266206214;-2869342708779 -50 266206211;-2971213811161 -51 266206210;927\
    378114391 -48 266206209;3042625362337 -49 266206208"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 355 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (355 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (355 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (355 : Fin 376)) 4503599627370496 true 355 21 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 355 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 355 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows355Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0177



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows354Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows355Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1944582422163 -51 534773202;211673128352\
    9 -50 534773198;11002762592583 -51 534773134;-170023989231 -50 534772910;2772889331227 -51 534\
    772850;10699413877155 -51 534772846;5096110093407 -50 534772845;-2711447291993 -50 534772844;-\
    1266434424241 -51 534772842;263709789881 -49 534772841;-1652641928019 -51 534772840;-115091056\
    8721 -49 534772837;1370872774337 -51 534772836;-1525817360655 -50 534772835;7469285525805 -51 \
    534772782;142755922881 -50 534772776;3598236705805 -51 534772771;3535985916673 -51 534772750;5\
    60620910617 -48 534772739;16588616245753 -51 534642225;-1767856935015 -51 534642001;4180032861\
    343 -51 534641998;2116731283529 -50 534641994;-3846813131417 -50 534641937;9514844977301 -50 5\
    34641934;11002762592583 -51 534641930;7407340619693 -51 534641873;1944582422163 -51 534641871;\
    459711808479 -47 534641866;554857937699 -50 534641745;-4520080839805 -51 534641743;14275592288\
    1 -50 534641682;7240824232447 -50 534641681;-8821927303043 -51 534641679;3535985916673 -51 534\
    641678;7474438320693 -51 534641676;113896590141 -51 534641674;-7018316838575 -51 534641672;174\
    0131369241 -48 534641670;2344518573183 -51 534641667;-7574856086045 -51 534641666;878989768946\
    5 -51 534641665;4559433364019 -50 534641664;-1767856935015 -51 266206704;16588616245753 -51 26\
    6206703;-3846813131417 -50 266206480;7407340619693 -51 266206415;13142711172141 -51 266206320;\
    554857937699 -50 266206287;1056860245699 -50 266206223;-3772621025645 -51 266206220;2860983671\
    5 -50 266206216;11148161622701 -51 266206214;-2869342708779 -50 266206211;-2971213811161 -51 2\
    66206210;927378114391 -48 266206209;3042625362337 -49 266206208"

theorem rowsMatch : ReplayPlan346350.merge 60 633851085567888428410911152384
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows354Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows355Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows354Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows355Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows354Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows355Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows354Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows355Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows354Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows355Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0177
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0088



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0176.source ++
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0177.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1944582422163 -51 534773202;211673128352\
    9 -50 534773198;-7617089959523 -50 534773138;-1618428556893 -51 534773134;1701806160167 -49 53\
    4773133;-293102317765 -49 534773132;-170023989231 -50 534772910;-17556438007879 -51 534772908;\
    2772889331227 -51 534772850;10699413877155 -51 534772846;19223482391015 -51 534772845;-1958077\
    330221 -51 534772844;-1266434424241 -51 534772842;263709789881 -49 534772841;-1652641928019 -5\
    1 534772840;-1150910568721 -49 534772837;1370872774337 -51 534772836;-1525817360655 -50 534772\
    835;7469285525805 -51 534772782;-4324186487895 -50 534772780;142755922881 -50 534772776;359823\
    6705805 -51 534772771;3535985916673 -51 534772750;2793829760385 -49 534772748;560620910617 -4\
    8 534772739;16588616245753 -51 534642225;1813452558491 -48 534642001;-1608072959989 -50 534641\
    999;402708214091 -46 534641998;89555981292673 -52 534641994;-3846813131417 -50 534641937;20692\
    578572255 -51 534641934;7791289404651 -51 534641933;-10603732118361 -51 534641930;475591301262\
    5 -50 534641929;-293102317765 -49 534641928;7407340619693 -51 534641873;1944582422163 -51 5346\
    41871;666112623021 -47 534641866;-17711478269309 -51 534641864;554857937699 -50 534641745;-452\
    0080839805 -51 534641743;-1655691964371 -51 534641738;-8639975177237 -50 534641736;14275592288\
    1 -50 534641682;7240824232447 -50 534641681;-3406563664793 -50 534641679;8194972812399 -51 534\
    641678;19889730161783 -51 534641676;1375049716377 -51 534641674;-12429175594919 -51 534641672;\
    1740131369241 -48 534641670;2344518573183 -51 534641667;-7574856086045 -51 534641666;878989768\
    9465 -51 534641665;4559433364019 -50 534641664;-1767856935015 -51 266206704;16588616245753 -5\
    1 266206703;-2727443045703 -49 266206480;16275477402943 -51 266206479;969688135529 -50 2662064\
    77;8706629989569 -51 266206476;-2246325890367 -49 266206473;81089056158557 -52 266206472;74073\
    40619693 -51 266206415;103200407271 -46 266206408;13142711172141 -51 266206320;2008799973457 -\
    51 266206313;554857937699 -50 266206287;-1655691964371 -51 266206280;1056860245699 -50 2662062\
    23;886365870081 -51 266206220;659186399833 -50 266206216;11148161622701 -51 266206214;-2869342\
    708779 -50 266206211;-2971213811161 -51 266206210;927378114391 -48 266206209;3042625362337 -4\
    9 266206208"

theorem rowsMatch : ReplayPlan346350.merge 95 57238556851251575839282441464074584646291589
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0176.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0177.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0176.checked.append
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0177.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0176.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0177.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0176.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0177.keysMatch).trans
    (ReplayPlan346350.keys EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0176.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0177.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0088
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows356Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 356 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "27016352294553 -52 19440;-6784\
    95361569 -49 19442;6010183115221 -51 19443;-4613860730233 -51 19447;-1097309113729 -51 19449;-\
    2076109668699 -51 19448;-3606300750439 -50 19450;6106678420629 -51 19462;-4899653060191 -51 19\
    468;325735123893 -48 19467;3444105775583 -51 19469;11774728503667 -51 19470;-2342896486453 -5\
    1 19464;-2159111489141 -50 19463;-319253026749 -50 19465;1471228503679 -51 19466;351133758865\
    3 -50 19471;426755420173 -47 19473;7349742475755 -51 19472;-3409251760637 -51 19474"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "3511337588653 -50 534772850;344410577558\
    3 -51 534772846;-4899653060191 -51 534772845;325735123893 -48 534772844;-3409251760637 -51 534\
    772842;426755420173 -47 534772841;7349742475755 -51 534772840;-319253026749 -50 534772837;-234\
    2896486453 -51 534772836;-2159111489141 -50 534772835;11774728503667 -51 534772776;61066784206\
    29 -51 534772771;1471228503679 -51 534772739;11774728503667 -51 534641682;-1794436871483 -49 5\
    34641679;51945284303 -47 534641676;984939224775 -48 534641672;2408814447073 -51 534641670;1358\
    8090039529 -51 534641667;-1676243749887 -50 534641666;-2342896486453 -51 534641665;18379906337\
    989 -52 534641664;-3606300750439 -50 266206223;-1097309113729 -51 266206220;-2076109668699 -5\
    1 266206216;-4613860730233 -51 266206214;6010183115221 -51 266206211;-678495361569 -49 2662062\
    10;27016352294553 -52 266206208"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 356 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (356 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (356 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (356 : Fin 376)) 4503599627370496 true 356 20 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 356 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 356 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows356Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows357Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 357 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "40143038391823 -52 19475;29444\
    78534781 -50 19476;-534852483845 -48 19479;-693191810727 -49 19480;2240987321043 -50 19480;521\
    4971003259 -50 19481;-6033280692021 -50 19489;-383503889029 -49 19493;5817810120447 -51 19493;\
    17249611689 -48 19494;4477568239433 -50 19495;4213397715337 -51 19490;1363957671229 -51 19490;\
    3944866769355 -51 19491;-11474028980123 -51 19492;-2033946150749 -51 19496;8143340306667 -51 1\
    9497;-4690011102623 -51 19497;-3844601605655 -51 19498"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-3844601605655 -51 19498;8633\
    32301011 -49 19497;-2033946150749 -51 19496;4477568239433 -50 19495;17249611689 -48 19494;4283\
    794564331 -51 19493;-11474028980123 -51 19492;3944866769355 -51 19491;2788677693283 -50 19490;\
    -6033280692021 -50 19489;5214971003259 -50 19481;854603699589 -50 19480;-534852483845 -48 1947\
    9;2944478534781 -50 19476;40143038391823 -52 19475"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-2033946150749 -51 534772914;17249611689 \
    -48 534772910;4283794564331 -51 534772908;-3844601605655 -51 534772906;3944866769355 -51 53477\
    2901;863332301011 -49 534772842;2788677693283 -50 534772837;4477568239433 -50 534772778;-60332\
    80692021 -50 534772773;-11474028980123 -51 534772741;4477568239433 -50 534641746;672333729437\
    5 -51 534641743;9446331167553 -51 534641736;-6312766021509 -51 534641734;48032771930533 -52 53\
    4641730;-17651633294603 -51 534641669;2788677693283 -50 534641666;5214971003259 -50 266206287;\
    854603699589 -50 266206280;-534852483845 -48 266206278;2944478534781 -50 266206275;40143038391\
    823 -52 266206274"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 357 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (357 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (357 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (357 : Fin 376)) 4503599627370496 true 357 19 (by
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
    expand_routedSlice 357 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 357 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows357Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0178



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows356Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows357Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-2033946150749 -51 534772914;17249611689 \
    -48 534772910;4283794564331 -51 534772908;-3844601605655 -51 534772906;3944866769355 -51 53477\
    2901;3511337588653 -50 534772850;3444105775583 -51 534772846;-4899653060191 -51 534772845;3257\
    35123893 -48 534772844;44077443407 -51 534772842;426755420173 -47 534772841;7349742475755 -51 \
    534772840;1234712333267 -49 534772837;-2342896486453 -51 534772836;-2159111489141 -50 53477283\
    5;4477568239433 -50 534772778;11774728503667 -51 534772776;-6033280692021 -50 534772773;610667\
    8420629 -51 534772771;-11474028980123 -51 534772741;1471228503679 -51 534772739;4477568239433 \
    -50 534641746;6723337294375 -51 534641743;9446331167553 -51 534641736;-6312766021509 -51 53464\
    1734;48032771930533 -52 534641730;11774728503667 -51 534641682;-1794436871483 -49 534641679;51\
    945284303 -47 534641676;984939224775 -48 534641672;2408814447073 -51 534641670;-1765163329460\
    3 -51 534641669;13588090039529 -51 534641667;278108485849 -48 534641666;-2342896486453 -51 534\
    641665;18379906337989 -52 534641664;5214971003259 -50 266206287;854603699589 -50 266206280;-53\
    4852483845 -48 266206278;2944478534781 -50 266206275;40143038391823 -52 266206274;-36063007504\
    39 -50 266206223;-1097309113729 -51 266206220;-2076109668699 -51 266206216;-4613860730233 -51 \
    266206214;6010183115221 -51 266206211;-678495361569 -49 266206210;27016352294553 -52 266206208"

theorem rowsMatch : ReplayPlan346350.merge 51 1610479157797184147554645
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows356Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows357Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows356Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows357Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows356Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows357Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows356Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows357Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows356Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows357Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0178
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows358Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 358 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "8463216424409 -50 19499;-8\
    77580320937 -51 19502;-165383063537 -47 19503;3970470985105 -51 19503;-2300265485111 -48 1\
    9504;-3290858171401 -51 19511;3523986165553 -50 19515;7346411444745 -51 19515;52986767007 \
    -43 19516;4099821145625 -50 19517;-264508196063 -48 19512;238046993065 -49 19512;882151112\
    4659 -51 19513;-266166598979 -47 19514;3880858689657 -49 19518;13828093210767 -51 19519;80\
    5174161113 -50 19519;8854824245035 -51 19520"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "8854824245035 -51 19520;15438\
    441532993 -51 19519;3880858689657 -49 19518;4099821145625 -50 19517;52986767007 -43 19516;1439\
    4383775851 -51 19515;-266166598979 -47 19514;8821511124659 -51 19513;-290969399061 -49 19512;-\
    3290858171401 -51 19511;-2300265485111 -48 19504;1324341968513 -51 19503;-877580320937 -51 195\
    02;8463216424409 -50 19499"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "3880858689657 -49 534772786;52986767007 -\
    43 534772785;14394383775851 -51 534772783;8854824245035 -51 534772778;15438441532993 -51 53477\
    2776;4099821145625 -50 534772775;8821511124659 -51 534772773;-290969399061 -49 534772771;-3290\
    858171401 -51 534772770;-266166598979 -47 534772737;3880858689657 -49 534641746;2241943659882\
    7 -51 534641738;7458206327211 -49 534641736;4099821145625 -50 534641734;8821511124659 -51 5346\
    41733;-877580320937 -51 534641682;-2300265485111 -48 534641678;1324341968513 -51 534641676;-29\
    0969399061 -49 534641669;-7549523755065 -51 534641666;8463216424409 -50 534641665;-23002654851\
    11 -48 266206320;1324341968513 -51 266206313;-877580320937 -51 266206310;8463216424409 -50 266\
    206308"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 358 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (358 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (358 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (358 : Fin 376)) 4503599627370496 true 358 18 (by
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
    expand_routedSlice 358 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 358 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows358Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows359Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 359 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "20836854234657 -51 19566;-\
    9870015271633 -51 19567;-1563503796769 -51 19567;-5952733241969 -51 19568;-1676380301933 -\
    50 19572;487364961695 -50 19576;-4835430375129 -50 19576;-3900709838257 -51 19577;-1795646\
    257167 -51 19578;-3293772130683 -51 19573;12435905880373 -51 19573;-3830599508687 -50 1957\
    4;8786142881377 -51 19575;-650121026579 -50 19579;1791610356447 -50 19580;-1429280471479 -\
    50 19580;9952349399713 -51 19581"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "9952349399713 -51 19581;4\
    5291235621 -47 19580;-650121026579 -50 19579;-1795646257167 -51 19578;-3900709838257 -51 1\
    9577;-2174032706717 -49 19576;8786142881377 -51 19575;-3830599508687 -50 19574;45710668748\
    45 -50 19573;-1676380301933 -50 19572;-5952733241969 -51 19568;-5716759534201 -50 19567;20\
    836854234657 -51 19566"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-650121026579 -50 534773330;-390070983825\
    7 -51 534773202;-2174032706717 -49 534773138;2291150382339 -51 534772914;4933396759813 -50 534\
    772850;-5148406861033 -51 534772786;8786142881377 -51 534772754;-1795646257167 -51 534641874;9\
    8906319487 -51 534641871;-9702495062667 -50 534641864;19536612181499 -51 534641862;-3830599508\
    687 -50 534641734;5433382277511 -51 534641682;4571066874845 -50 534641670;-5952733241969 -51 2\
    66206415;-5716759534201 -50 266206408;20836854234657 -51 266206406"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 359 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (359 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (359 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (359 : Fin 376)) 4503599627370496 true 359 17 (by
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
    expand_routedSlice 359 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 359 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows359Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0179



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows358Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows359Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-650121026579 -50 534773330;-390070983825\
    7 -51 534773202;-2174032706717 -49 534773138;2291150382339 -51 534772914;4933396759813 -50 534\
    772850;10375027897595 -51 534772786;52986767007 -43 534772785;14394383775851 -51 534772783;885\
    4824245035 -51 534772778;15438441532993 -51 534772776;4099821145625 -50 534772775;882151112465\
    9 -51 534772773;-290969399061 -49 534772771;-3290858171401 -51 534772770;8786142881377 -51 534\
    772754;-266166598979 -47 534772737;-1795646257167 -51 534641874;98906319487 -51 534641871;-970\
    2495062667 -50 534641864;19536612181499 -51 534641862;3880858689657 -49 534641746;224194365988\
    27 -51 534641738;7458206327211 -49 534641736;134610818469 -49 534641734;8821511124659 -51 5346\
    41733;2277900978287 -50 534641682;-2300265485111 -48 534641678;1324341968513 -51 534641676;457\
    1066874845 -50 534641670;-290969399061 -49 534641669;-7549523755065 -51 534641666;846321642440\
    9 -50 534641665;-5952733241969 -51 266206415;-5716759534201 -50 266206408;20836854234657 -51 2\
    66206406;-2300265485111 -48 266206320;1324341968513 -51 266206313;-877580320937 -51 266206310;\
    8463216424409 -50 266206308"

theorem rowsMatch : ReplayPlan346350.merge 42 387456076044581210453
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows358Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows359Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows358Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows359Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows358Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows359Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows358Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows359Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows358Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows359Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0179
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0089



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0178.source ++
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0179.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-650121026579 -50 534773330;-390070983825\
    7 -51 534773202;-2174032706717 -49 534773138;128602115795 -50 534772914;17249611689 -48 534772\
    910;4283794564331 -51 534772908;-3844601605655 -51 534772906;3944866769355 -51 534772901;42223\
    67174233 -49 534772850;3444105775583 -51 534772846;-4899653060191 -51 534772845;325735123893 -\
    48 534772844;44077443407 -51 534772842;426755420173 -47 534772841;7349742475755 -51 534772840;\
    1234712333267 -49 534772837;-2342896486453 -51 534772836;-2159111489141 -50 534772835;10375027\
    897595 -51 534772786;52986767007 -43 534772785;14394383775851 -51 534772783;17809960723901 -5\
    1 534772778;6803292509165 -49 534772776;4099821145625 -50 534772775;-3245050259383 -51 5347727\
    73;4942800824385 -51 534772771;-3290858171401 -51 534772770;8786142881377 -51 534772754;-11474\
    028980123 -51 534772741;1471228503679 -51 534772739;-266166598979 -47 534772737;-179564625716\
    7 -51 534641874;98906319487 -51 534641871;-9702495062667 -50 534641864;19536612181499 -51 5346\
    41862;12239285618747 -50 534641746;6723337294375 -51 534641743;22419436598827 -51 534641738;39\
    279156476397 -51 534641736;-5774322747633 -51 534641734;8821511124659 -51 534641733;4803277193\
    0533 -52 534641730;16330530460241 -51 534641682;-1794436871483 -49 534641679;-2300265485111 -4\
    8 534641678;2155466517361 -51 534641676;984939224775 -48 534641672;11550948196763 -51 53464167\
    0;-18815510890847 -51 534641669;13588090039529 -51 534641667;-5324655868273 -51 534641666;1458\
    3536362365 -51 534641665;18379906337989 -52 534641664;-5952733241969 -51 266206415;-5716759534\
    201 -50 266206408;20836854234657 -51 266206406;-2300265485111 -48 266206320;1324341968513 -51 \
    266206313;-877580320937 -51 266206310;8463216424409 -50 266206308;5214971003259 -50 266206287;\
    854603699589 -50 266206280;-534852483845 -48 266206278;2944478534781 -50 266206275;40143038391\
    823 -52 266206274;-3606300750439 -50 266206223;-1097309113729 -51 266206220;-2076109668699 -5\
    1 266206216;-4613860730233 -51 266206214;6010183115221 -51 266206211;-678495361569 -49 2662062\
    10;27016352294553 -52 266206208"

theorem rowsMatch : ReplayPlan346350.merge 87 443061832784612519593064757066858645
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0178.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0179.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0178.checked.append
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0179.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0178.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0179.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0178.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0179.keysMatch).trans
    (ReplayPlan346350.keys EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0178.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0179.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0089
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge02Part0044



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0088.source ++
    EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0089.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-650121026579 -50 534773330;-97806370804\
    7 -50 534773202;2116731283529 -50 534773198;-11965155372957 -50 534773138;-1618428556893 -51 5\
    34773134;1701806160167 -49 534773133;-293102317765 -49 534773132;128602115795 -50 534772914;-1\
    01025542475 -50 534772910;-3318160860887 -49 534772908;-3844601605655 -51 534772906;3944866769\
    355 -51 534772901;19662358028159 -51 534772850;7071759826369 -50 534772846;1790478666353 -48 5\
    34772845;647803660923 -51 534772844;-611178490417 -50 534772842;1970731470573 -49 534772841;71\
    2137568467 -48 534772840;41900882273 -48 534772837;-243005928029 -49 534772836;-921232212449 -\
    48 534772835;10375027897595 -51 534772786;52986767007 -43 534772785;14394383775851 -51 5347727\
    83;7469285525805 -51 534772782;-4324186487895 -50 534772780;17809960723901 -51 534772778;13749\
    340941211 -50 534772776;4099821145625 -50 534772775;-3245050259383 -51 534772773;427051876509\
    5 -50 534772771;-3290858171401 -51 534772770;8786142881377 -51 534772754;3535985916673 -51 534\
    772750;2793829760385 -49 534772748;-11474028980123 -51 534772741;5956195788615 -51 534772739;-\
    266166598979 -47 534772737;16588616245753 -51 534642225;1813452558491 -48 534642001;-160807295\
    9989 -50 534641999;402708214091 -46 534641998;89555981292673 -52 534641994;-3846813131417 -50 \
    534641937;20692578572255 -51 534641934;7791289404651 -51 534641933;-10603732118361 -51 5346419\
    30;4755913012625 -50 534641929;-293102317765 -49 534641928;-1795646257167 -51 534641874;740734\
    0619693 -51 534641873;1021744370825 -50 534641871;666112623021 -47 534641866;-37116468394643 -\
    51 534641864;19536612181499 -51 534641862;12239285618747 -50 534641746;554857937699 -50 534641\
    745;1101628227285 -50 534641743;2595468079307 -48 534641738;21999206121923 -51 534641736;-5774\
    322747633 -51 534641734;8821511124659 -51 534641733;48032771930533 -52 534641730;1661604230600\
    3 -51 534641682;7240824232447 -50 534641681;-6995437407759 -50 534641679;-10207151068489 -51 5\
    34641678;2755649584893 -48 534641676;1375049716377 -51 534641674;-4549661796719 -51 534641672;\
    25471999150691 -51 534641670;-18815510890847 -51 534641669;1991576076589 -48 534641667;-644975\
    5977159 -50 534641666;11686717025915 -50 534641665;36617639794065 -52 534641664;-176785693501\
    5 -51 266206704;16588616245753 -51 266206703;-2727443045703 -49 266206480;16275477402943 -51 2\
    66206479;969688135529 -50 266206477;8706629989569 -51 266206476;-2246325890367 -49 266206473;8\
    1089056158557 -52 266206472;363651844431 -49 266206415;-4065553017865 -50 266206408;2083685423\
    4657 -51 266206406;-5259412708747 -51 266206320;1666570970985 -50 266206313;-877580320937 -51 \
    266206310;8463216424409 -50 266206308;2884914470479 -49 266206287;53515434807 -51 266206280;-5\
    34852483845 -48 266206278;2944478534781 -50 266206275;40143038391823 -52 266206274;-6373601261\
    85 -48 266206223;-1647994091 -44 266206220;-757736869033 -51 266206216;1633575223117 -49 26620\
    6214;271497697663 -51 266206211;-5685195257437 -51 266206210;927378114391 -48 266206209;513573\
    55193249 -52 266206208"

theorem rowsMatch : ReplayPlan346350.merge 150
    (certificateNumeral% "891306722165538260743188982564499293465980498734785328917921929")
    EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0088.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0089.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0088.checked.append
    EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0089.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0088.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0089.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0088.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0089.keysMatch).trans
    (ReplayPlan346350.keys EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0088.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0089.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge02Part0044
end
end
end

/- ENReplay.Coefficients.Block347UpperMerge02Part0045 -/
section
section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows360Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 360 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "13670350857207 -51 19582;19837\
    49618799 -50 19583;481929198147 -47 19584;11260865759 -47 19588;615865074067 -51 19593;1510194\
    855545 -51 19594;4408816417869 -51 19595;-10101175910955 -51 19596;-9285289882245 -51 19589;18\
    46002555497 -50 19590;3690292401827 -51 19591;-69080662237 -46 19592;7948296306675 -51 19597;5\
    020199866335 -50 19598;3228502811147 -51 19599;2643142246975 -51 19600"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "7948296306675 -51 534773138;440881641786\
    9 -51 534773137;1510194855545 -51 534773136;615865074067 -51 534773135;3166717324401 -50 53477\
    2908;6920507922141 -51 534772845;755109850425 -51 534772844;-9921002058811 -51 534772783;-6908\
    0662237 -46 534772748;1762989666211 -49 534641999;3112391209261 -49 534641934;1983749618799 -5\
    0 534641933;10656264806737 -51 534641930;13670350857207 -51 534641929;-10101175910955 -51 5346\
    41871;7948296306675 -51 534641866;3690292401827 -51 534641738;-126900458715 -47 534641679;1846\
    002555497 -50 534641678;-9285289882245 -51 534641674;481929198147 -47 266206480;1983749618799 \
    -50 266206477;13670350857207 -51 266206473"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 360 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (360 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (360 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (360 : Fin 376)) 4503599627370496 true 360 16 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 360 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 360 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows360Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows361Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 361 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "18965966585675 -51 19582;-3826\
    2441671 -47 19584;-2395975695533 -51 19588;5467884119443 -51 19594;-10209915963771 -51 19593;5\
    987480290881 -51 19595;-9080186622421 -51 19596;2192224681441 -48 19590;-3273155840631 -49 195\
    89;8626895763541 -51 19591;-538499303447 -49 19592;1974612688827 -48 19597;5786486906633 -51 1\
    9599;-4990898988603 -51 19598;-7165639419707 -51 19600"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1974612688827 -48 534773138;598748029\
    0881 -51 534773137;5467884119443 -51 534773136;-10209915963771 -51 534773135;730628171917 \
    -50 534772908;23324284358161 -51 534772845;-18083522351127 -51 534772844;-5738081158977 -5\
    0 534772783;-538499303447 -49 534772748;-589079564413 -50 534641999;2660542989835 -49 5346\
    41934;-7600407476187 -50 534641930;18965966585675 -51 534641929;-9080186622421 -51 5346418\
    71;1974612688827 -48 534641866;8626895763541 -51 534641738;-4549972909321 -51 534641679;21\
    92224681441 -48 534641678;-3273155840631 -49 534641674;-38262441671 -47 266206480;18965966\
    585675 -51 266206473"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 361 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (361 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (361 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (361 : Fin 376)) 4503599627370496 true 361 15 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 361 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 361 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows361Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0180



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows360Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows361Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "23745197817291 -51 534773138;51981483\
    54375 -50 534773137;1744519743747 -49 534773136;-1199256361213 -48 534773135;194867274815\
    9 -49 534772908;15122396140151 -50 534772845;-8664206250351 -50 534772844;-21397164376765 \
    -51 534772783;-1091144601343 -49 534772748;2936899768009 -50 534641999;721616774887 -46 53\
    4641934;1983749618799 -50 534641933;-4544550145637 -51 534641930;16318158721441 -50 534641\
    929;-18731799349 -41 534641871;23745197817291 -51 534641866;1539648520671 -48 534641738;-6\
    580380248761 -51 534641679;10614901281261 -50 534641678;-22377913244769 -51 534641674;1109\
    16689119 -45 266206480;1983749618799 -50 266206477;16318158721441 -50 266206473"

theorem rowsMatch : ReplayPlan346350.merge 44 38116394707626
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows360Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows361Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows360Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows361Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows360Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows361Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows360Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows361Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows360Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows361Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0180
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows362Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 362 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "42020964025173 -52 19601;-1565\
    785057487 -50 19603;2519055094607 -50 19607;-5188266828527 -51 19607;-1223771955671 -51 19608;\
    -5495500006721 -51 19609;-64269760175 -49 19604;-659514134159 -48 19604;-6681722579121 -50 196\
    05;-8740697511697 -51 19606;-12912291571775 -51 19610;6056293117907 -51 19611;-245283795539 -5\
    1 19611;-3738374059445 -49 19612"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-3738374059445 -49 19612;4539\
    8510331 -44 19611;-12912291571775 -51 19610;-5495500006721 -51 19609;-1223771955671 -51 19608;\
    -150156639313 -51 19607;-8740697511697 -51 19606;-6681722579121 -50 19605;-1383298028493 -49 1\
    9604;-1565785057487 -50 19603;42020964025173 -52 19601"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-12912291571775 -51 534773202;-1223771955\
    671 -51 534773201;-150156639313 -51 534773137;-14158470698011 -50 534772910;69454302099 -49 53\
    4772846;-8627070121695 -51 534772785;-8740697511697 -51 534772750;-16177268193451 -51 53464200\
    1;42020964025173 -52 534641998;5660852683055 -51 534641937;-143810871707 -44 534641873;-668172\
    2579121 -50 534641745;-17405459740643 -51 534641681;42020964025173 -52 266206704"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 362 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (362 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (362 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (362 : Fin 376)) 4503599627370496 true 362 14 (by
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
    expand_routedSlice 362 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 362 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows362Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows363Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 363 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "18191278181961 -52 19613;-3428\
    356892903 -51 19614;16935306223 -48 19614;-3655496920325 -51 19615;1849405140777 -51 19616;-25\
    77955348089 -51 19614;-3871501291575 -51 19614;-69080386861 -50 19615;-201151037529 -49 19616;\
    1551029225101 -50 19617;-1356246394961 -50 19618;1420001277679 -51 19618;614195531237 -49 1961\
    9"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "614195531237 -49 19619;-12924\
    91512243 -51 19618;1551029225101 -50 19617;1044800990661 -51 19616;-3793657694047 -51 19615;-9\
    742331082783 -51 19614;18191278181961 -52 19613"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1551029225101 -50 536869906;614195531237 \
    -49 536869902;-1292491512243 -51 536869900;-3793657694047 -51 536869893;-9742331082783 -51 536\
    869891;1044800990661 -51 536869889;18191278181961 -52 536869888;1551029225101 -50 534772754;61\
    4195531237 -49 534772750;-1292491512243 -51 534772748;-3793657694047 -51 534772741;-9742331082\
    783 -51 534772739;1044800990661 -51 534772737;18191278181961 -52 534772736"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 363 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (363 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (363 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (363 : Fin 376)) 4503599627370496 true 363 13 (by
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
    expand_routedSlice 363 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 363 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows363Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0181



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows362Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows363Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1551029225101 -50 536869906;614195531237 \
    -49 536869902;-1292491512243 -51 536869900;-3793657694047 -51 536869893;-9742331082783 -51 536\
    869891;1044800990661 -51 536869889;18191278181961 -52 536869888;-12912291571775 -51 534773202;\
    -1223771955671 -51 534773201;-150156639313 -51 534773137;-14158470698011 -50 534772910;6945430\
    2099 -49 534772846;-8627070121695 -51 534772785;1551029225101 -50 534772754;-6283915386749 -5\
    1 534772750;-1292491512243 -51 534772748;-3793657694047 -51 534772741;-9742331082783 -51 53477\
    2739;1044800990661 -51 534772737;18191278181961 -52 534772736;-16177268193451 -51 534642001;42\
    020964025173 -52 534641998;5660852683055 -51 534641937;-143810871707 -44 534641873;-6681722579\
    121 -50 534641745;-17405459740643 -51 534641681;42020964025173 -52 266206704"

theorem rowsMatch : ReplayPlan346350.merge 28 366749947221
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows362Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows363Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows362Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows363Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows362Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows363Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows362Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows363Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows362Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows363Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0181
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0090



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0180.source ++
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0181.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1551029225101 -50 536869906;614195531237 \
    -49 536869902;-1292491512243 -51 536869900;-3793657694047 -51 536869893;-9742331082783 -51 536\
    869891;1044800990661 -51 536869889;18191278181961 -52 536869888;-12912291571775 -51 534773202;\
    -1223771955671 -51 534773201;23745197817291 -51 534773138;10246140069437 -51 534773137;1744519\
    743747 -49 534773136;-1199256361213 -48 534773135;-14158470698011 -50 534772910;1948672748159 \
    -49 534772908;69454302099 -49 534772846;15122396140151 -50 534772845;-8664206250351 -50 534772\
    844;-8627070121695 -51 534772785;-21397164376765 -51 534772783;1551029225101 -50 534772754;-62\
    83915386749 -51 534772750;-5657069917615 -51 534772748;-3793657694047 -51 534772741;-974233108\
    2783 -51 534772739;1044800990661 -51 534772737;18191278181961 -52 534772736;-16177268193451 -5\
    1 534642001;2936899768009 -50 534641999;42020964025173 -52 534641998;5660852683055 -51 5346419\
    37;721616774887 -46 534641934;1983749618799 -50 534641933;-4544550145637 -51 534641930;1631815\
    8721441 -50 534641929;-143810871707 -44 534641873;-18731799349 -41 534641871;23745197817291 -5\
    1 534641866;-6681722579121 -50 534641745;1539648520671 -48 534641738;-17405459740643 -51 53464\
    1681;-6580380248761 -51 534641679;10614901281261 -50 534641678;-22377913244769 -51 534641674;4\
    2020964025173 -52 266206704;110916689119 -45 266206480;1983749618799 -50 266206477;16318158721\
    441 -50 266206473"

theorem rowsMatch : ReplayPlan346350.merge 50 310770675561494703950091605
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0180.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0181.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0180.checked.append
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0181.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0180.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0181.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0180.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0181.keysMatch).trans
    (ReplayPlan346350.keys EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0180.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0181.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0090
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows364Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 364 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "22589839376133 -52 19620;59837\
    8057185 -48 19621;-19964625837 -51 19622;-1225471407499 -49 19623;-1994614667151 -51 19624;-27\
    08463617089 -51 19625;2897827835137 -50 19626;1174305251413 -49 19627;-604554808569 -51 19628;\
    12169703283195 -51 19629;-942920182765 -49 19630;275602184237 -51 19631"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-604554808569 -51 536870002;607125785451\
    1 -51 536869994;-6480144348149 -51 536869993;2543772154011 -49 536869992;-19964625837 -51 5368\
    69989;598378057185 -48 536869988;22589839376133 -52 536869987;1174305251413 -49 536869900;-122\
    5471407499 -49 536869891;-604554808569 -51 534772850;275602184237 -51 534772846;-942920182765 \
    -49 534772845;12169703283195 -51 534772844;2897827835137 -50 534772842;-2708463617089 -51 5347\
    72841;-1994614667151 -51 534772840;-19964625837 -51 534772837;598378057185 -48 534772836;22589\
    839376133 -52 534772835;1174305251413 -49 534772776;-1225471407499 -49 534772771"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 364 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (364 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (364 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (364 : Fin 376)) 4503599627370496 true 364 12 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 364 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 364 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows364Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows365Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 365 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "47606415198355 -52 19620;-3492\
    2367213 -47 19622;11763161039803 -51 19623;-12486581935775 -51 19625;4999694308937 -50 19624;7\
    466063173105 -51 19626;-1367890787179 -50 19627;7423520330911 -51 19628;-178230093049 -51 1963\
    0;-2925686642957 -51 19629;-12534710562011 -51 19631"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "7423520330911 -51 536870002;-253432369445\
    3 -50 536869994;-1583101503603 -48 536869993;7073701974917 -51 536869992;-34922367213 -47 5368\
    69989;47606415198355 -52 536869987;-1367890787179 -50 536869900;11763161039803 -51 536869891;7\
    423520330911 -51 534772850;-12534710562011 -51 534772846;-178230093049 -51 534772845;-29256866\
    42957 -51 534772844;7466063173105 -51 534772842;-12486581935775 -51 534772841;4999694308937 -5\
    0 534772840;-34922367213 -47 534772837;47606415198355 -52 534772835;-1367890787179 -50 5347727\
    76;11763161039803 -51 534772771"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 365 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (365 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (365 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (365 : Fin 376)) 4503599627370496 true 365 11 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 365 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 365 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows365Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0182



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows364Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows365Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "3409482761171 -50 536870002;100261046560\
    5 -51 536869994;-19144956376973 -51 536869993;17248790590961 -51 536869992;-578722501245 -51 5\
    36869989;598378057185 -48 536869988;8774531821811 -49 536869987;980719715647 -50 536869900;686\
    1275409807 -51 536869891;3409482761171 -50 534772850;-6129554188887 -50 534772846;-39499108241\
    09 -51 534772845;4622008320119 -50 534772844;13261718843379 -51 534772842;-474845173527 -46 53\
    4772841;8004773950723 -51 534772840;-578722501245 -51 534772837;598378057185 -48 534772836;877\
    4531821811 -49 534772835;980719715647 -50 534772776;6861275409807 -51 534772771"

theorem rowsMatch : ReplayPlan346350.merge 40 2897671266986
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows364Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows365Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows364Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows365Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows364Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows365Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows364Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows365Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows364Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows365Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0182
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows366Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 366 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "10519229892789 -51 19632;1\
    10210289879 -51 19633;-9691131474967 -51 19626;-1997842825769 -50 19626;-997434479861 -49 \
    19634;-7958903092271 -51 19635;9475088348639 -51 19636;7718498711903 -51 19637;33460366033\
    89 -51 19637;-3010218196647 -51 19638"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-3010218196647 -51 19638;2766\
    133828823 -49 19637;9475088348639 -51 19636;-7958903092271 -51 19635;-997434479861 -49 19634;1\
    10210289879 -51 19633;10519229892789 -51 19632;-13686817126505 -51 19626"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "9475088348639 -51 536870066;-699995611609\
    1 -51 536870058;10519229892789 -51 536870053;-2622281811213 -51 536869994;-7958903092271 -51 5\
    36869902;110210289879 -51 536869893;9475088348639 -51 534772914;-3010218196647 -51 534772910;2\
    766133828823 -49 534772908;-997434479861 -49 534772906;10519229892789 -51 534772901;-136868171\
    26505 -51 534772842;-7958903092271 -51 534772778;110210289879 -51 534772773"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 366 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (366 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (366 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (366 : Fin 376)) 4503599627370496 true 366 10 (by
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
    expand_routedSlice 366 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 366 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows366Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows367Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 367 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "32424930798323 -52 19639;10218\
    169440317 -51 19627;14461884768009 -51 19627;2511834407235 -51 19635;-525122122521 -50 19640;2\
    269785817813 -51 19641;4704445036279 -50 19642;4008426792825 -50 19642;1520114142621 -51 19643"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "1520114142621 -51 19643;54455\
    4489319 -46 19642;2269785817813 -51 19641;-525122122521 -50 19640;32424930798323 -52 19639;251\
    1834407235 -51 19635;12340027104163 -50 19627"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2269785817813 -51 536869906;125998392183 \
    -46 536869902;21052898933267 -50 536869900;-525122122521 -50 536869899;32424930798323 -52 5368\
    69889;2269785817813 -51 534772786;1520114142621 -51 534772785;544554489319 -46 534772783;25118\
    34407235 -51 534772778;12340027104163 -50 534772776;-525122122521 -50 534772775;3242493079832\
    3 -52 534772770"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 367 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (367 : Fin
    376)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (367 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (367 : Fin 376)) 4503599627370496 true 367 9 (by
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
    expand_routedSlice 367 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 367 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows367Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0183



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows366Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows367Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "9475088348639 -51 536870066;-699995611609\
    1 -51 536870058;10519229892789 -51 536870053;-2622281811213 -51 536869994;2269785817813 -51 53\
    6869906;-3926954542415 -51 536869902;21052898933267 -50 536869900;-525122122521 -50 536869899;\
    110210289879 -51 536869893;32424930798323 -52 536869889;9475088348639 -51 534772914;-301021819\
    6647 -51 534772910;2766133828823 -49 534772908;-997434479861 -49 534772906;10519229892789 -51 \
    534772901;-13686817126505 -51 534772842;2269785817813 -51 534772786;1520114142621 -51 53477278\
    5;544554489319 -46 534772783;-1361767171259 -49 534772778;12340027104163 -50 534772776;-525122\
    122521 -50 534772775;110210289879 -51 534772773;32424930798323 -52 534772770"

theorem rowsMatch : ReplayPlan346350.merge 26 6137508550912
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows366Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows367Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows366Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows367Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows366Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows367Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource347UpperRows366Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource347UpperRows367Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows366Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource347UpperRows367Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0183
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0091



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0182.source ++
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0183.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "9475088348639 -51 536870066;-699995611609\
    1 -51 536870058;10519229892789 -51 536870053;3409482761171 -50 536870002;-202458918201 -48 536\
    869994;-19144956376973 -51 536869993;17248790590961 -51 536869992;-578722501245 -51 536869989;\
    598378057185 -48 536869988;8774531821811 -49 536869987;2269785817813 -51 536869906;-3926954542\
    415 -51 536869902;11016809324457 -49 536869900;-525122122521 -50 536869899;110210289879 -51 53\
    6869893;6861275409807 -51 536869891;32424930798323 -52 536869889;9475088348639 -51 534772914;-\
    3010218196647 -51 534772910;2766133828823 -49 534772908;-997434479861 -49 534772906;1051922989\
    2789 -51 534772901;3409482761171 -50 534772850;-6129554188887 -50 534772846;-3949910824109 -5\
    1 534772845;4622008320119 -50 534772844;-212549141563 -50 534772842;-474845173527 -46 53477284\
    1;8004773950723 -51 534772840;-578722501245 -51 534772837;598378057185 -48 534772836;877453182\
    1811 -49 534772835;2269785817813 -51 534772786;1520114142621 -51 534772785;544554489319 -46 53\
    4772783;-1361767171259 -49 534772778;6660373409905 -49 534772776;-525122122521 -50 534772775;1\
    10210289879 -51 534772773;6861275409807 -51 534772771;32424930798323 -52 534772770"

theorem rowsMatch : ReplayPlan346350.merge 45 105460044882459766030869
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0182.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0183.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0182.checked.append
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0183.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0182.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0183.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0182.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0183.keysMatch).trans
    (ReplayPlan346350.keys EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0182.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge00Part0183.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0091
end

section
namespace EN.Certificate.ReplayResidualRows.Block347UpperMerge02Part0045



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0090.source ++
    EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0091.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "9475088348639 -51 536870066;-69999561\
    16091 -51 536870058;10519229892789 -51 536870053;3409482761171 -50 536870002;-20245891820\
    1 -48 536869994;-19144956376973 -51 536869993;17248790590961 -51 536869992;-578722501245 -\
    51 536869989;598378057185 -48 536869988;8774531821811 -49 536869987;5371844268015 -51 5368\
    69906;-1470172417467 -51 536869902;42774745785585 -51 536869900;-525122122521 -50 53686989\
    9;-460430925521 -48 536869893;-180065979561 -47 536869891;34514532779645 -52 536869889;181\
    91278181961 -52 536869888;-12912291571775 -51 534773202;-1223771955671 -51 534773201;23745\
    197817291 -51 534773138;10246140069437 -51 534773137;1744519743747 -49 534773136;-11992563\
    61213 -48 534773135;9475088348639 -51 534772914;-31327159592669 -51 534772910;235740328849\
    1 -48 534772908;-997434479861 -49 534772906;10519229892789 -51 534772901;3409482761171 -5\
    0 534772850;-5990645584689 -50 534772846;26294881456193 -51 534772845;-505274741279 -47 53\
    4772844;-212549141563 -50 534772842;-474845173527 -46 534772841;8004773950723 -51 53477284\
    0;-578722501245 -51 534772837;598378057185 -48 534772836;8774531821811 -49 534772835;22697\
    85817813 -51 534772786;-3553477989537 -50 534772785;-3971420718557 -51 534772783;-13617671\
    71259 -49 534772778;6660373409905 -49 534772776;-525122122521 -50 534772775;110210289879 -\
    51 534772773;6861275409807 -51 534772771;32424930798323 -52 534772770;1551029225101 -50 53\
    4772754;-6283915386749 -51 534772750;-5657069917615 -51 534772748;-3793657694047 -51 53477\
    2741;-9742331082783 -51 534772739;1044800990661 -51 534772737;18191278181961 -52 534772736\
    \x3b-16177268193451 -51 534642001;2936899768009 -50 534641999;42020964025173 -52 534641998\
    \x3b5660852683055 -51 534641937;721616774887 -46 534641934;1983749618799 -50 534641933;-45\
    44550145637 -51 534641930;16318158721441 -50 534641929;-143810871707 -44 534641873;-187317\
    99349 -41 534641871;23745197817291 -51 534641866;-6681722579121 -50 534641745;153964852067\
    1 -48 534641738;-17405459740643 -51 534641681;-6580380248761 -51 534641679;10614901281261 \
    -50 534641678;-22377913244769 -51 534641674;42020964025173 -52 266206704;110916689119 -45 \
    266206480;1983749618799 -50 266206477;16318158721441 -50 266206473"

theorem rowsMatch : ReplayPlan346350.merge 89 26415432158069739626393064789
    EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0090.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0091.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0090.checked.append
    EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0091.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0090.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0091.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0090.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0091.keysMatch).trans
    (ReplayPlan346350.keys EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0090.rows
      EN.Certificate.ReplayResidualRows.Block347UpperMerge01Part0091.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block347UpperMerge02Part0045
end
end

/- ENReplay.Coefficients.BlockSource347UpperRows008Count001 -/
section
/- ENReplay.Coefficients.BlockSource347UpperRows008Count001 -/
section
section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows008Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 8 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "7363942941879 -50 887;5020643\
    177667 -51 888;-979522899745 -48 889;-86954413217 -50 890;-5084534787211 -51 889;-61498199\
    96575 -51 890;-13862432989631 -51 891;1497498569425 -50 892;1877930043911 -51 893;-2701358\
    367799 -49 894;-2751636583823 -51 895;-4279562544763 -50 894;-6853372127311 -51 895;-24587\
    7772119 -48 896;776586926631 -50 897;-45521003525 -43 898;6949764146821 -50 899;-273140926\
    2035 -51 900;13523013931623 -51 901;-310911142759 -49 902;17782954076003 -51 903;-40748063\
    62159 -50 902;877676904359 -50 903;-13693572865073 -51 904;-2440694365409 -49 905;-1314653\
    44387 -51 906;-6239707048227 -51 907;733728440185 -50 906;5922452832573 -51 907;-878255929\
    4287 -51 908;-6384225022419 -50 909;-2557593829323 -51 910;13173814575951 -51 911;35873260\
    9921 -46 912;2942696999489 -50 913;6392503280563 -50 914;6762490631497 -51 914;35679525441\
    41 -50 915;-318114270025 -49 916;-2475909106077 -50 917;-2123639113459 -51 917;17756441645\
    27 -50 918;4882847395741 -51 919;1848977808107 -51 920;8311276509733 -51 921;-32674060669\
    7 -50 922;-59629774775 -45 923;1430744854723 -51 924;703258044393 -50 925;-4301284402673 -\
    51 926;-6293078104587 -50 927;-5711000398123 -50 928;2637618072619 -50 929;-1739687181817 \
    -49 930;2111874200025 -51 931;-12910199199601 -51 932;13388582966867 -51 933;580238277157 \
    -51 934;-795992916433 -49 935;-5036032633427 -51 936;5589148825535 -51 937;1140633599833 -\
    48 938;4397433544917 -50 939;-241551976103 -51 940"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (8 : Fin 376) 8 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (8 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (8 : Fin 376)) 4503599627370496 true 8 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "1018771853577 -51 941;1628680\
    8696607 -51 942;161825975805 -46 943;5322467717689 -51 944;-36010880091 -45 945;-258734860\
    7221 -51 946;4570575657407 -51 947;-3532435749143 -50 948;-104519369331 -51 949;-414041637\
    2703 -51 950;420999650501 -48 951;-2728437442215 -51 952;-6716612909757 -51 953;-153469576\
    863 -48 954;989887739971 -51 955;1755403957399 -49 956;6105665901647 -51 957;116951388108\
    3 -50 958;1191906751489 -51 959;3359773086577 -50 960;-517836278903 -50 961;9178696990277 \
    -51 962;54474816291 -43 963;-224715411307 -49 964;-155546202831 -51 965;488989385427 -51 9\
    66;-1970263764727 -51 967;-23777759451 -44 968;5670138715519 -50 921;-60856760383 -48 922;\
    -3098540978983 -50 925;5628161598369 -51 926;216714761795 -48 923;649809303399 -48 924;-24\
    14986236583 -51 927;17326061337 -50 928;3980288339089 -50 931;-4072207412625 -50 932;45834\
    28451379 -51 929;4305704190367 -51 930;-8150330722319 -51 933;-871340140703 -51 934;498139\
    162621 -51 935;-2694555054117 -49 936;-6121195023479 -51 937;-2852873354487 -50 938;101506\
    39705483 -51 940;792642273579 -50 939;2427511146245 -51 941;-8775617770151 -51 942;5398868\
    17245 -50 944;905658224697 -49 943;-843056470929 -48 945;-3001458446547 -50 946;-520646886\
    3195 -51 947;6912632961943 -51 948;198455286701 -48 950;547111499639 -48 949;109532812279\
    3 -49 951;-5999274254335 -50 953;1341615312031 -51 952;-6393564004751 -51 954;979643925678\
    5 -51 955;1372083870581 -50 956"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (8 : Fin 376) 72 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (8 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (8 : Fin 376)) 4503599627370496 true 72 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-3983854385809 -51 957;330694\
    222245 -48 958;1164786806041 -49 960;-2049149839977 -50 959;1544025568617 -50 961;13229777\
    1387 -46 962;2522246094449 -50 964;-1449309281369 -51 963;-1905904840181 -51 965;-17291516\
    32861 -51 966;-7814885498757 -51 967;7436789489897 -50 968;9543014541703 -51 969;-32337937\
    02151 -51 970;776317289881 -48 970;-970252905279 -49 971;-2725997353335 -48 972;2902652885\
    501 -50 972;-3755605731845 -51 973;793222255209 -49 974;-4804603557289 -50 975;-2883138843\
    131 -51 975;-14159972530751 -51 976;-7230421336753 -50 977;-532495453355 -51 977;-76714458\
    51169 -50 978;-5294185615907 -51 979;16977037915229 -51 980;-4461461729651 -50 980;3617047\
    061089 -51 981;5113026645475 -51 982;257934141711 -51 983;-9707264219103 -51 983;-99101382\
    19065 -51 984;-380375625485 -51 985;4193769137833 -51 985;2928366807109 -51 986;-189961360\
    2537 -50 987;-126924600323 -45 987;-1614343713689 -50 988;12940798213813 -51 989;-73653281\
    0739 -50 990;1199920021623 -51 991;-4013611607451 -50 991;202951790017 -50 992;23291809238\
    79 -50 993;-6729654098993 -51 993;5268643740399 -51 994;15150049477 -42 995;-970468557350\
    7 -51 996;-5656882058649 -51 996;8391033215163 -51 997;-5630523048299 -50 998;-34535398439\
    83 -51 999;-3966573825247 -50 1000;-1815586835009 -49 1000;-1068194743233 -51 1001;1097460\
    528001 -49 1002;-822817224989 -50 1003;-2409210390817 -50 1004;-440668448553 -50 1003;-507\
    8530541237 -51 1004;24729696886573 -51 1005;670262025011 -50 1006"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (8 : Fin 376) 136 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (8 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (8 : Fin 376)) 4503599627370496 true 136 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "1575912980939 -50 1007;-784374708\
    1213 -51 1008;1717321501287 -48 1007;-1520206366359 -48 1008;-1378163971729 -49 1009;-47058303\
    685 -48 1010;128347124027 -45 1011;-4365682947143 -51 1012;-299667486921 -50 1013;117522463525\
    7 -49 1014;1299964924693 -50 1015;1676453599575 -51 1015;2860232850189 -50 1016;-841223603735 \
    -51 1017;1202302325579 -50 1018;-12451466455117 -51 1018;63022366239 -47 1019;391394689471 -5\
    0 1020;1414291146109 -49 1021;3669380354515 -51 1022;10710287434955 -51 1023;4113765101141 -5\
    1 1023;-5444117495351 -51 1024;37718273543 -51 1025;-1300791348609 -49 1025;415271845083 -48 1\
    026;4418121681825 -50 1027;-1560045892307 -50 1028;-254492917307 -48 1029;5643517928937 -51 10\
    30;-1264239997085 -51 1031;-4102168475091 -50 1031;-1847058819469 -50 1032;-2699713922415 -49 \
    1033;-5116255540125 -51 1034;-1720572028303 -50 1034;1701805867639 -51 1035;-1228647852103 -4\
    9 1036;-353889177727 -47 1037;280233117139 -47 1038;9870182431827 -51 1039;-10568007173303 -5\
    0 1040;4130522493735 -50 1041;-152218892385 -45 1042;-829454308685 -49 1043;4037339625103 -51 \
    1044;-2555797066325 -49 1045;-764054389899 -51 1046;8876089923777 -51 1047;9189692670055 -51 1\
    048;2158447019089 -49 1049;-3434310869 -46 1050;479497701777 -51 1051;-6494395010597 -51 1052;\
    4349462057821 -51 1053;-328791748993 -47 1054;-10122086520783 -51 1055;1396715177807 -50 1056;\
    5129502312681 -50 1057;-2929453774753 -50 1058;6912344175163 -51 1059;-9784807858913 -51 1060;\
    12060926309825 -51 1061;8074521691847 -50 1062"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (8 : Fin 376) 200 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (8 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (8 : Fin 376)) 4503599627370496 true 200 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-7417600195393 -51 1063;20648\
    75985703 -51 1064;8139762802111 -51 1065;594412449467 -49 1066;4569002226299 -51 1067;4541\
    122410687 -51 1068;3844981738465 -51 1069;-769433881067 -48 1070;-986650201933 -49 1071;10\
    677619805765 -51 1072;-2902780728335 -50 1073;178589039613 -50 1074;869017514687 -48 1075;\
    -241359012877 -49 1076;8026769570617 -51 1077;-1583286923105 -50 1078;-297095742001 -48 10\
    79;-1115506822401 -49 1080;52689778249 -49 1081;4869309999633 -50 1082;-880966120741 -49 1\
    039;4197854099599 -51 1041;4219354970389 -50 1040;2134230936255 -49 1042;-1939796257909 -5\
    0 1044;2760030075493 -50 1043;-1933162179895 -50 1045;-115674494105 -48 1046;-59688591951\
    7 -51 1047;-72483662741 -49 1048;1251837840543 -51 1049;-772221983937 -48 1051;-5903012546\
    067 -51 1050;-523517684627 -48 1052;9657642246807 -51 1053;869932138377 -49 1055;-90766094\
    035 -50 1054;5178909589561 -51 1056;-7517668828515 -51 1057;172949920323 -50 1058;-1458382\
    3223075 -51 1059;3217509582877 -51 1060;1491668779677 -51 1062;-4421881055493 -50 1061;-48\
    22353197995 -50 1063;-5400533836151 -51 1065;-1963877228451 -50 1064;408363053899 -47 1066\
    \x3b2757253469215 -51 1067;-11578979557207 -51 1068;3990380365033 -51 1069;8045895300463 -\
    51 1070;7314178624475 -51 1071;5842371195787 -51 1073;-4264054923449 -51 1072;139730771492\
    05 -51 1074;8434833197589 -51 1075;-11940223607683 -51 1077;-3689788528787 -50 1076;-70383\
    27313543 -51 1078;3352390070337 -50 1079;11780225589161 -51 1080;590203578211 -50 1081;138\
    02853466631 -51 1082"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (8 : Fin 376) 264 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (8 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (8 : Fin 376)) 4503599627370496 true 264 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "-3124654136607 -50 1083;478423685\
    77 -44 1084;5884664715311 -50 1084;-11707504405307 -51 1085;-4326262286743 -51 1086;-101689729\
    1187 -48 1086;-11625509361211 -51 1087;10966104891773 -51 1088;695901585763 -49 1089;-13427788\
    2621 -51 1089;-1323735198219 -50 1090;325751983323 -48 1091;-5608323096725 -51 1092;1934122280\
    2497 -51 1092;-1375031564197 -50 1093;-6246022417077 -51 1094;1475584395525 -50 1095;779740414\
    295 -48 1095;3118944228773 -50 1096;-217057010327 -46 1097;-9178701134037 -51 1098;-2017999582\
    993 -49 1098;-3636007303373 -51 1099;-2209997132407 -51 1100;3531760426001 -50 1101;-344257777\
    4555 -50 1101;14020920302441 -51 1102;5655836448483 -51 1103;7537833968179 -51 1103;-140385913\
    42545 -51 1104;-1999248360961 -50 1105;3268437976245 -50 1106;-89772492545 -47 1107;-606963591\
    3185 -51 1107;2379290099549 -51 1108;1727896654465 -49 1109;55127951621 -48 1110;-97892599310\
    3 -50 1110;-103327585425 -50 1111;-6316574094673 -51 1112;-18755838764873 -51 1113;28146209347\
    3 -51 1113;685631811687 -51 1114;3427807367167 -50 1115;1117936190229 -50 1116;-4998535174685 \
    -50 1117;2271713524605 -50 1117;-1381154744587 -50 1118"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (8 : Fin 376) 328 48 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (8 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (8 : Fin 376)) 4503599627370496 true 328 48 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-1381154744587 -50 1118;-\
    85213176565 -45 1117;1117936190229 -50 1116;3427807367167 -50 1115;685631811687 -51 1114;-\
    2309297083925 -48 1113;-6316574094673 -51 1112;-103327585425 -50 1111;-758414186619 -50 11\
    10;1727896654465 -49 1109;2379290099549 -51 1108;-7505995793905 -51 1107;3268437976245 -5\
    0 1106;-1999248360961 -50 1105;-14038591342545 -51 1104;6596835208331 -50 1103;14020920302\
    441 -51 1102;44591325723 -49 1101;-2209997132407 -51 1100;-3636007303373 -51 1099;-1725069\
    9466009 -51 1098;-217057010327 -46 1097;3118944228773 -50 1096;4594546052705 -50 1095;-624\
    6022417077 -51 1094;-1375031564197 -50 1093;3433224926443 -49 1092;325751983323 -48 1091;-\
    1323735198219 -50 1090;2649328460431 -51 1089;10966104891773 -51 1088;-11625509361211 -51 \
    1087;-12461440616239 -51 1086;-11707504405307 -51 1085;8946576304239 -50 1084;-31246541366\
    07 -50 1083;23541473465897 -51 1082;695583134709 -50 1081;7318198299557 -51 1080;216400710\
    2333 -50 1079;-10204901159753 -51 1078;-1956727018533 -50 1077;-4172506554541 -50 1076;153\
    86973315085 -51 1075;14330255228431 -51 1074;36809739117 -51 1073;1603391220579 -49 1072;3\
    367577816743 -51 1071;1890424251927 -51 1070;3917681051749 -50 1069;-879732143315 -48 1068\
    \x3b3663127847757 -50 1067;2227864665063 -49 1066;342403620745 -48 1065;-1862878471199 -5\
    1 1064;-17062306591383 -51 1063;17640712163371 -51 1062;3217164198839 -51 1061;-1641824569\
    009 -49 1060;-958934880989 -48 1059;-1378251927215 -49 1058;2741335796847 -51 1057;7972339\
    945175 -51 1056;-6642357967275 -51 1055;-2721100085979 -50 1054;3501776076157 -49 1053;-10\
    682536487613 -51 1052;-5698278169719 -51 1051;-6012910493875 -51 1050;9885625916899 -51 10\
    49;8899758019091 -51 1048;2069801001065 -49 1047;-1689450342739 -51 1046;-7044756312545 -5\
    0 1045;157747109285 -51 1044;1101121458123 -50 1043;-301271341905 -49 1042;12458899087069 \
    -51 1041;-3174326101457 -49 1040;6346317948863 -51 1039;280233117139 -47 1038;-35388917772\
    7 -47 1037;-1228647852103 -49 1036;1701805867639 -51 1035;-8557399596731 -51 1034;-2699713\
    922415 -49 1033;-1847058819469 -50 1032;-9468576947267 -51 1031;5643517928937 -51 1030;-25\
    4492917307 -48 1029;-1560045892307 -50 1028;4418121681825 -50 1027;415271845083 -48 1026;-\
    5165447120893 -51 1025;-5444117495351 -51 1024;463251641753 -46 1023;3669380354515 -51 102\
    2;1414291146109 -49 1021;391394689471 -50 1020;63022366239 -47 1019;-10046861803959 -51 10\
    18;-841223603735 -51 1017;2860232850189 -50 1016;4276383448961 -51 1015;1175224635257 -49 \
    1014;-299667486921 -50 1013;-4365682947143 -51 1012;128347124027 -45 1011;-47058303685 -4\
    8 1010;-1378163971729 -49 1009;-20005398012085 -51 1008;8445198986087 -50 1007;67026202501\
    1 -50 1006;24729696886573 -51 1005;-9896951322871 -51 1004;-631742836771 -49 1003;10974605\
    28001 -49 1002;-1068194743233 -51 1001;-7597747495265 -50 1000;-3453539843983 -51 999;-563\
    0523048299 -50 998;8391033215163 -51 997;-3840391908039 -49 996;15150049477 -42 995;526864\
    3740399 -51 994;-2071292251235 -51 993;202951790017 -50 992;-6827303193279 -51 991;-736532\
    810739 -50 990;12940798213813 -51 989;-1614343713689 -50 988;-5961200812873 -50 987;292836\
    6807109 -51 986;953348378087 -49 985;-9910138219065 -51 984;-590583129837 -47 983;51130266\
    45475 -51 982;3617047061089 -51 981;8054114455927 -51 980;-5294185615907 -51 979;-76714458\
    51169 -50 978;-14993338126861 -51 977;-14159972530751 -51 976;-12492345957709 -51 975;7932\
    22255209 -49 974;-3755605731845 -51 973;-8001336527839 -50 972;-970252905279 -49 971;29767\
    44616897 -51 970;9543014541703 -51 969;5915012885033 -50 968;-2446287315871 -49 967;-62008\
    1123717 -50 966;-515362760753 -49 965;2072815271835 -50 964;12496243689127 -51 963;1341222\
    5674661 -51 962;513094644857 -49 961;5689346698659 -50 960;-2906392928465 -51 959;24922907\
    70063 -50 958;1060905757919 -50 957;4882891785379 -50 956;2696581749189 -49 955;-762132061\
    9655 -51 954;-18715161418427 -51 953;-173352766273 -48 952;1937327423795 -49 951;-25527740\
    79095 -51 950;4272372627781 -51 949;-152238536343 -51 948;-158973301447 -49 947;-859026550\
    0315 -51 946;-1131143511657 -48 945;6402241352179 -51 944;2200266031137 -49 943;9388988658\
    07 -48 942;1723141499911 -50 941;2477271932345 -49 940;10136866833 -41 939;1709661044845 -\
    50 938;-66505774743 -48 937;-15814252849895 -51 936;-2685832503111 -51 935;-145550931773 -\
    50 934;1309563061137 -49 933;-21054614024851 -51 932;10072450878203 -51 931;-265304453690\
    1 -51 930;9858664596617 -51 929;-2846837168393 -49 928;-15001142445757 -51 927;8292982473\
    1 -47 926;-1197641467295 -49 925;6629219281915 -51 924;-260323436405 -48 923;-57016764822\
    9 -50 922;19651553940771 -51 921;1848977808107 -51 920;4882847395741 -51 919;177564416452\
    7 -50 918;-7075457325613 -51 917;-318114270025 -49 916;3567952544141 -50 915;1954749719262\
    3 -51 914;2942696999489 -50 913;358732609921 -46 912;13173814575951 -51 911;-255759382932\
    3 -51 910;-6384225022419 -50 909;-8782559294287 -51 908;-158627107827 -50 907;133599153598\
    3 -51 906;-2440694365409 -49 905;-13693572865073 -51 904;19538307884721 -51 903;-469662864\
    7677 -50 902;13523013931623 -51 901;-2731409262035 -51 900;6949764146821 -50 899;-45521003\
    525 -43 898;776586926631 -50 897;-245877772119 -48 896;-4802504355567 -50 895;-96822792803\
    61 -50 894;1877930043911 -51 893;1497498569425 -50 892;-13862432989631 -51 891;-6323728823\
    009 -51 890;-12920717985171 -51 889;5020643177667 -51 888;7363942941879 -50 887"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1117936190229 -50 27039187827953664;-\
    1381154744587 -50 27039187825856512;-85213176565 -45 27039187821662208;-103327585425 -50 2\
    7039187811205120;685631811687 -51 27039187811176448;-758414186619 -50 27039187807010816;-2\
    309297083925 -48 27039187806982144;-6316574094673 -51 27039187804913664;3427807367167 -50 \
    27039187804881408;1727896654465 -49 27039187802787840;-217057010327 -46 27039119108505600;\
    3268437976245 -50 27039119108476928;-3636007303373 -51 27039119106408448;2379290099549 -5\
    1 27039119106379776;-17250699466009 -51 27039119102214144;-7505995793905 -51 2703911910218\
    5472;3118944228773 -50 27039119100116992;14020920302441 -51 27039119100088320;459454605270\
    5 -50 27039119095922688;44591325723 -49 27039119095894016;-1375031564197 -50 2703911909172\
    8384;-14038591342545 -51 27039119091699712;3433224926443 -49 27039119087534080;65968352083\
    31 -50 27039119087505408;-6246022417077 -51 27039119085436928;-1999248360961 -50 270391190\
    85404672;325751983323 -48 27039119083339776;-2209997132407 -51 27039119083311104;109661048\
    91773 -51 27039114813505544;-1323735198219 -50 27039114811412480;2649328460431 -51 2703911\
    4807218176;-11707504405307 -51 27039114796761088;-11625509361211 -51 27039114796732416;894\
    6576304239 -50 27039114792566784;-12461440616239 -51 27039114792538112;-3124654136607 -50 \
    27039114788343808;15429835882727 -50 27036988802600960;695583134709 -50 27036988798406656;\
    3591766241887 -49 27036988785852416;-14118355196819 -51 27036988785823744;21800538197401 -\
    51 27036988781658112;-125531215763 -46 27036988781629440;3367577816743 -51 270369887795322\
    88;-958934880989 -48 27036851365773312;1890424251927 -51 27036851365744640;2741335796847 -\
    51 27036851363676160;-879732143315 -48 27036851363647488;-1378251927215 -49 27036851359481\
    856;3917681051749 -50 27036851359453184;-6642357967275 -51 27036851357384704;1764071216337\
    1 -51 27036851357356032;7972339945175 -51 27036851355287552;-17062306591383 -51 2703685135\
    5258880;-2721100085979 -50 27036851351093248;3217164198839 -51 27036851351064576;-56982781\
    69719 -51 27036851348996096;342403620745 -48 27036851348967424;-10682536487613 -51 2703685\
    1346898944;2227864665063 -49 27036851346870272;3501776076157 -49 27036851344801792;3663127\
    847757 -50 27036851344773120;-6012910493875 -51 27036851342704640;-1862878471199 -51 27036\
    851342672384;9885625916899 -51 27036851340607488;-1641824569009 -49 27036851340578816;-184\
    14015147 -45 27035889290973184;-23961550275865 -51 27035889270030336;-367818285547 -46 270\
    35889270001664;5643517928937 -51 27035889267904512;-18649034834513 -51 27034789775151104;5\
    268643740399 -51 27034789764694016;8391033215163 -51 27034789764665344;5685533080989 -51 2\
    7034789758402560;-13311306864377 -50 27034789758373888;202951790017 -50 27034789756276736;\
    -590583129837 -47 27034514899369984;-6827303193279 -51 27034514899341312;5113026645475 -5\
    1 27034514897272832;-736532810739 -50 27034514897244160;3617047061089 -51 2703451489517568\
    0;2928366807109 -51 27034514895147008;8054114455927 -51 27034514888884224;953348378087 -4\
    9 27034514888855552;-7671445851169 -50 27034514886787072;-1614343713689 -50 27034514886758\
    400;-5294185615907 -51 27034514884689920;12940798213813 -51 27034514884661248;-14993338126\
    861 -51 27034514880495616;-5961200812873 -50 27034514880466944;-14159972530751 -51 2703451\
    4878398464;-9910138219065 -51 27034514878369792;12458899087069 -51 27034513355833856;15774\
    7109285 -51 27034513355833408;6346317948863 -51 27034513353736256;8899758019091 -51 270345\
    13286627392;-301271341905 -49 27034513085301248;-7044756312545 -50 27034513085300800;20698\
    01001065 -49 27034513018191936;-1689450342739 -51 27034512951083072;-3174326101457 -49 270\
    34512816865792;1101121458123 -50 27034512816865344;-12492345957709 -51 27034497719472128;7\
    93222255209 -49 27034497717370944;-970252905279 -49 27034497706917888;-3755605731845 -51 2\
    7034497706889216;2976744616897 -51 27034497700626432;-8001336527839 -50 27034497700597760;\
    9543014541703 -51 27034497698500608;391394689471 -50 27034377531719680;-1560045892307 -50 \
    27034377531687424;-10046861803959 -51 27034377525428224;463251641753 -46 27034377525395968\
    \x3b1414291146109 -49 27034377523331072;-254492917307 -48 27034377523298816;63022366239 -4\
    7 27034377517039616;-5444117495351 -51 27034377517007360;-841223603735 -51 270343775149424\
    64;4418121681825 -50 27034377514910208;4276383448961 -51 27034377510748160;-5165447120893 \
    -51 27034377510715904;1175224635257 -49 27034377508651008;3669380354515 -51 27034377508618\
    752;2860232850189 -50 27034377441542144;415271845083 -48 27034377441509888;-4365682947143 \
    -51 27034214591365632;-9896951322871 -51 27034214578786304;-20005398012085 -51 27034214578\
    782720;1097460528001 -49 27034214576685568;-299667486921 -50 27034214509576704;67026202501\
    1 -50 27034214241144832;-47058303685 -48 27034214241141248;1022438253291 -50 2702599368212\
    8896;513094644857 -49 27025993671671808;-515362760753 -49 27025993671643136;2479091907197\
    9 -51 27025993667477504;726367074059 -49 27025993667448832;-2906392928465 -51 270259936653\
    80352;12496243689127 -51 27025993665351680;2492290770063 -50 27025993663254528;-1589733014\
    47 -49 27025718806347776;1060905757919 -50 27025718806319104;-8590265500315 -51 2702571880\
    4250624;4882891785379 -50 27025718804221952;-1131143511657 -48 27025718802153472;193732742\
    3795 -49 27025718802124800;6402241352179 -51 27025718797959168;-2552774079095 -51 27025718\
    797930496;2200266031137 -49 27025718795862016;4272372627781 -51 27025718795833344;17231414\
    99911 -50 27025718793764864;-7621320619655 -51 27025718793736192;938898865807 -48 27025718\
    791667712;2696581749189 -49 27025718791639040;2477271932345 -49 27025718789570560;-1871516\
    1418427 -51 27025718789541888;10136866833 -41 27025718787473408;-173352766273 -48 27025718\
    787441152;1709661044845 -50 27025718785376256;-152238536343 -51 27025718785347584;-2846837\
    168393 -49 27025427077795840;-145550931773 -50 27025427077792256;82929824731 -47 270254270\
    75698688;-21054614024851 -51 27025427075695104;-570167648229 -50 27025427073597952;-665057\
    74743 -48 27025427006489088;-15814252849895 -51 27025426872271360;6629219281915 -51 270254\
    26738057216;-2653044536901 -51 27025426738053632;1848977808107 -51 27023794658873344;29317\
    24004091 -50 27023794646319104;8434135724795 -51 27023794646290432;19547497192623 -51 2702\
    3794642124800;-7075457325613 -51 27023794642096128;2942696999489 -50 27023794639998976;694\
    9764146821 -50 27023244903088128;358732609921 -46 27023244903059456;776586926631 -50 27023\
    244898893824;-2440694365409 -49 27023244898865152;-4802504355567 -50 27023244894699520;195\
    38307884721 -51 27023244894670848;1877930043911 -51 27023244892602368;-2557593829323 -51 2\
    7023244892573696;1497498569425 -50 27023244890505216;-6384225022419 -50 27023244890476544;\
    -6323728823009 -51 27023244886310912;-158627107827 -50 27023244886282240;5020643177667 -5\
    1 27023244884213760;13523013931623 -51 27023244884185088;13173814575951 -51 22518545759867\
    392;-45521003525 -43 22518545759863808;-2685832503111 -51 22518545759863304;128347124027 -\
    45 22518545759863297;-13862432989631 -51 22518545751482368;-175594782495 -44 2251854575147\
    8784;-15001142445757 -51 22518545751478280;24729696886573 -51 22518545751478273;-245877772\
    119 -48 22518545751475200;1309563061137 -49 22518545751474696;-1378163971729 -49 225185457\
    51474689;-12920717985171 -51 22518545747288064;-8057265759371 -51 22518545747284480;-26032\
    3436405 -48 22518545747284032;-1197641467295 -49 22518545747283976;-631742836771 -49 22518\
    545747283969;-9682279280361 -50 22518545747280896;9858664596617 -51 22518545747280448;1007\
    2450878203 -51 22518545747280392;8445198986087 -50 22518545747280385;-2731409262035 -51 22\
    518545745187328;7363942941879 -50 22518545745183744;19651553940771 -51 22518545745183240;-\
    1068194743233 -51 22518545745183233"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 8 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ)
    orbit (8 : Fin 376) 8 368 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (8 : Fin 376)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (8 : Fin 376) 8 64 304 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (8 : Fin
      376) 72 64 240 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (8 : Fin
      376) 136 64 176 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (8 : Fin
      376) 200 64 112 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (8 : Fin
      376) 264 64 48 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq, part320_eq]

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 8 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 8 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows008Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows009Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 9 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "21065133967881 -52 1119;-11495039\
    26117 -49 1120;-1500511885631 -51 1121;1961842977805 -51 1120;-7625506290661 -51 1121;-1186192\
    461455 -49 1122;-1265269802531 -49 1123;2678474614653 -50 1124;-3271509333875 -51 1125;-217027\
    2209999 -51 1126;2472234201631 -51 1125;-4826517056249 -51 1126;1642276347415 -50 1127;3804563\
    973279 -51 1128;-4654661873781 -51 1129;-693521608549 -50 1130;-14538770432631 -51 901;1062542\
    123281 -49 1131;-1465001558483 -50 1132;267789691915 -51 1133;161014346747 -48 1132;1215969631\
    807 -51 1133;-5170169831667 -51 1134;-5988938250763 -51 1135;1266326234225 -50 1136;3332553937\
    187 -51 1137;-722042641101 -50 1136;-2107079408917 -51 1137;-821444954927 -51 1138;-3946751536\
    069 -49 1139;4318286534737 -51 1140;-1755689460827 -51 1141;531350221053 -49 1142;-37330787961\
    5 -49 1143;-4823675981355 -50 1144;699113545437 -49 1144;-4356379969693 -51 1145;-705586516524\
    3 -51 1146;-290922887519 -49 1147;3159795583997 -51 1147;264546028299 -47 1148;172999394935 -4\
    8 1149;-1039894023453 -49 1150;1351653726787 -49 1151;4639260041897 -51 1152;-8568063126267 -5\
    1 1153;9431973353061 -51 1154;-4511005958807 -51 1155;5321166211053 -50 1156;832125471143 -49 \
    1157;1416771912053 -51 1158;2466499497365 -51 1159;172190053761 -50 1160;-288366989689 -49 116\
    1;-7492227934797 -50 1162;1672764209397 -48 1163;-8257297914863 -51 1164;-5217613449077 -50 11\
    65;-7243256909171 -51 1166;1185856963021 -50 1167;6021007857815 -51 1168;-6942130498105 -51 11\
    69;332399981357 -50 1170;4327778793821 -50 1171"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (9 : Fin 376) 9 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (9 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (9 : Fin 376)) 4503599627370496 true 9 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "3550000834975 -51 1172;-32380\
    6117971 -50 1173;-1242268885139 -49 1174;-1445030630227 -49 1175;-9905844397677 -51 1176;2\
    944121464489 -51 1177;1096655696565 -48 1178;50874038715 -46 1179;76255522003 -44 1180;-39\
    04895652279 -51 1181;7767883762471 -51 1182;12740389796751 -51 1183;3559796415299 -51 1184\
    \x3b685216957423 -50 1185;231244708259 -50 1186;-62858418603 -49 1187;1590010009281 -50 11\
    88;-16090489333 -49 1189;1469475225087 -48 1190;-203314533973 -50 1191;-1192732885157 -49 \
    1192;-637965033569 -51 1193;4100802945397 -50 1194;-5047090485047 -51 1195;-8423708981769 \
    -51 1196;1146898517017 -50 1197;5306509416653 -51 1198;-1791888328057 -51 1151;-2625499268\
    697 -50 1152;23155506945 -46 1155;-425688764411 -50 1156;-10511070069781 -51 1153;54112406\
    0319 -48 1154;2658144880493 -50 1157;4342272820095 -51 1158;22744425677 -48 1161;-24849433\
    47579 -50 1162;4001378887529 -51 1159;-2383174662305 -50 1160;-281096120195 -49 1163;24014\
    5110729 -47 1164;-1195393681981 -49 1165;-771211393759 -49 1166;1831308015819 -49 1167;256\
    3599194883 -51 1168;3635255652063 -50 1170;-1636355006947 -49 1169;6246861365525 -51 1171;\
    -6936880378445 -51 1172;-2763157186913 -50 1174;2049545095025 -49 1173;4469992857 -43 1175\
    \x3b-8404987845377 -51 1176;8492543214155 -51 1177;8484768095403 -51 1178;-121570703223 -4\
    9 1180;-1078757637749 -49 1179;10540081183473 -51 1181;-6403797855185 -51 1183;38176373809\
    5 -48 1182;-5470037721381 -51 1184;8309821388935 -51 1185;8075498920347 -51 1186;366698504\
    289 -51 1187"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (9 : Fin 376) 73 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (9 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (9 : Fin 376)) 4503599627370496 true 73 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "954955028753 -51 1188;26004767911\
    01 -50 1190;215415734261 -47 1189;-11830770068391 -51 1191;5221516521463 -51 1192;295757184574\
    1 -51 1194;448458469231 -48 1193;-5748477469645 -50 1195;-5052407646869 -51 1196;-925449003076\
    3 -51 1197;201222711579 -45 1198;2080852480877 -50 1199;2204746364541 -51 1200;4617244087121 -\
    50 1200;471811578895 -51 1201;-1955263876249 -49 1202;-4952604969605 -51 1202;-2055083580105 -\
    49 1203;78895460153 -46 1204;9954980651235 -51 1205;-45945559939 -47 1205;-1470068340017 -50 1\
    206;-1530498263589 -50 1207;-3332499926765 -51 1207;2311681357605 -51 1208;-565793131167 -51 1\
    209;2987984649793 -51 1210;-4589872348687 -51 1210;-1369181774221 -49 1211;257307454749 -50 12\
    12;651960884395 -51 1213;3459289281089 -51 1213;3462271780495 -51 1214;-382374002295 -48 1215;\
    417228440517 -49 1215;2585462356979 -49 1216;991542043499 -48 1217;-2848187815909 -51 1217;-15\
    049091680865 -51 1218;2351509915423 -49 1219;-1413686222823 -51 1220;-1010240632747 -48 1221;1\
    44426325123 -48 1221;279812066227 -47 1222;3660125036095 -51 1223;-1473493582797 -50 1223;2386\
    987953293 -49 1224;2332452312605 -50 1225;6681952015 -44 1226;-968623486141 -49 1226;417733168\
    3743 -51 1227;3522190537875 -51 1228;-865557448741 -49 1229;-17363830353 -44 1230;-22203683426\
    15 -49 1230;56921829361 -46 1231;-4153751700877 -51 1232;-6573228392079 -51 1233;-114369636661\
    69 -51 1234;2870346922569 -50 1233;-1869434477621 -51 1234;-8884379127 -51 1235;303689905227 -\
    46 1236;3681666473667 -50 1237"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (9 : Fin 376) 137 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (9 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (9 : Fin 376)) 4503599627370496 true 137 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-2404917814907 -51 1238;30775\
    0940979 -48 1237;4185192435237 -51 1238;1303605319417 -51 1239;537584226627 -51 1240;-8641\
    5482663 -48 1241;-8015309671 -49 1242;777560351743 -49 1243;-5058220004957 -50 1244;515719\
    7977151 -51 1245;65034817497 -51 1245;170892331901 -47 1246;-2701121929807 -51 1247;-34954\
    1651717 -51 1248;3523834952527 -51 1248;-1073418567633 -50 1249;635234116239 -48 1250;-331\
    0224960807 -50 1251;7880202309023 -51 1252;242864841795 -46 1253;3352283928273 -51 1253;-1\
    2758939700351 -51 1254;1663126586473 -48 1255;2984551598027 -50 1255;152541911391 -49 1256\
    \x3b-3989028946823 -51 1257;-2695461132625 -51 1258;919093578207 -50 1259;-1209499867163 -\
    50 1260;5189854231697 -51 1261;-3949463372369 -50 1261;-647232690917 -49 1262;-10951038294\
    51 -51 1263;-1991659925985 -50 1264;112863163161 -46 1264;4430903835607 -50 1265;-10091344\
    79013 -48 1266;-3671009931457 -50 1267;-3513764125779 -51 1268;1985603580587 -49 1269;-544\
    6134912537 -51 1270;-3021863438055 -50 1271;-8551330219885 -51 1272;3276435098979 -51 1273\
    \x3b3526906824977 -51 1274;-6049290784645 -51 1275;-579552736009 -49 1276;2463841135973 -5\
    1 1277;-3000814596151 -51 1278;-1410082878035 -51 1279;631878672035 -51 1280;182494292619 \
    -50 1281;-5801498498303 -51 1282;-1343907555019 -51 1283;3241238889095 -51 1284;-674883021\
    555 -50 1285;-1414259183009 -50 1286;-842036451165 -47 1287;-2003634239173 -51 1288;201692\
    6546451 -51 1289;-64629213343 -48 1290;3367605854109 -51 1291;1086420426713 -50 1292;13451\
    38706969 -49 1293"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (9 : Fin 376) 201 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (9 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (9 : Fin 376)) 4503599627370496 true 201 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "4894328903871 -51 1294;377807\
    3932557 -51 1295;-391825801407 -50 1296;5569880504139 -51 1297;-1784920797233 -50 1298;-67\
    68156451769 -51 1299;8105947499939 -51 1300;12570569773149 -51 1301;323090981069 -47 1302;\
    -3046203220985 -51 1303;-2281097952089 -51 1304;2673244004031 -50 1305;7254433631739 -51 1\
    306;355883940635 -48 1307;-2316955643817 -50 1308;3393272930955 -50 1309;2027585599205 -5\
    0 1310;3049666555651 -51 1311;-7390919779387 -51 1312;-6736351147227 -51 1269;79942132215\
    1 -49 1271;-6120699915769 -51 1270;4308781692049 -51 1272;3911971886211 -51 1274;-10734022\
    13191 -51 1273;1551653331375 -50 1275;2203474171335 -51 1276;7828875441073 -51 1277;-14122\
    5426813 -51 1278;74703283211 -49 1279;-4187756498043 -51 1281;-4019714921137 -51 1280;-296\
    238931917 -51 1282;68941041745 -48 1283;744118506117 -47 1285;-469276653731 -48 1284;-4474\
    67059115 -51 1286;-4596964420689 -51 1287;7741732009293 -50 1288;-7967562260449 -51 1289;-\
    1832184743135 -51 1290;-267231277391 -47 1292;2735047112255 -51 1291;-1387190493979 -51 12\
    93;2227628222167 -51 1295;115812354801 -47 1294;-4761182365641 -50 1296;-2614751415383 -5\
    0 1297;2452019384397 -51 1298;-28345061841 -51 1299;-2465105345869 -51 1300;678799664075 -\
    49 1301;5474196405721 -51 1303;-1490844784301 -50 1302;5770469649453 -50 1304;66303464177\
    7 -50 1305;-2090183159563 -50 1307;-6381432601955 -51 1306;-4773007229571 -51 1308;1023941\
    237407 -50 1309;-1134902468681 -50 1310;9039126301781 -51 1311;139412411037 -48 1312;-1436\
    82196505 -45 1313"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (9 : Fin 376) 265 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (9 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (9 : Fin 376)) 4503599627370496 true 265 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "-655804145081 -51 1314;232354\
    0230781 -50 1314;-7079714124107 -51 1315;-12025173528729 -51 1316;2129092214841 -49 1316;-\
    32221800275 -44 1317;-685613082055 -49 1318;-3899213871013 -51 1319;1127322667501 -51 1319\
    \x3b485270704607 -50 1320;-3156715988451 -51 1321;4423350284445 -51 1322;-3403819343027 -5\
    1 1322;223585670129 -51 1323;3009279860413 -51 1324;1105442033473 -51 1325;-2558376037529 \
    -51 1325;523687405965 -49 1326;3973533386303 -50 1327;1344154617311 -51 1328;-644572674876\
    7 -51 1328;-2360124914737 -51 1329;1601910792147 -50 1330;9136352305897 -51 1331;453398510\
    785 -49 1331;591961815207 -50 1332;1807650680277 -50 1333;3961951233 -44 1333;-81289418660\
    65 -51 1334;-480586865755 -48 1335;459244329487 -51 1336;1141129373753 -51 1337;5832475547\
    23 -48 1337;1310071893787 -49 1338;-526882414089 -51 1339;1009872038997 -51 1340;-48778988\
    61319 -50 1340;56980079519 -46 1341;-6205601097589 -50 1342;-2822564904019 -50 1343;-66690\
    47700305 -51 1343;-1789347936103 -48 1344;2351842580765 -50 1345;-158194842575 -47 1346;-1\
    348988522443 -50 1347;-396907474213 -50 1347;-700387123261 -49 1348"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (9 : Fin 376) 329 47 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (9 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (9 : Fin 376)) 4503599627370496 true 329 47 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-700387123261 -49 1348;-1\
    09118499791 -46 1347;-158194842575 -47 1346;2351842580765 -50 1345;-1789347936103 -48 1344\
    \x3b-12314177508343 -51 1343;-6205601097589 -50 1342;56980079519 -46 1341;-8745925683641 -\
    51 1340;-526882414089 -51 1339;1310071893787 -49 1338;5807109811537 -51 1337;459244329487 \
    -51 1336;-480586865755 -48 1335;-8128941866065 -51 1334;2061215559189 -50 1333;59196181520\
    7 -50 1332;10949946349037 -51 1331;1601910792147 -50 1330;-2360124914737 -51 1329;-3985603\
    2277 -44 1328;3973533386303 -50 1327;523687405965 -49 1326;-181616750507 -48 1325;30092798\
    60413 -51 1324;223585670129 -51 1323;509765470709 -50 1322;-3156715988451 -51 1321;4852707\
    04607 -50 1320;-346486400439 -48 1319;-685613082055 -49 1318;-32221800275 -44 1317;-350880\
    4669365 -51 1316;-7079714124107 -51 1315;3991276316481 -51 1314;-143682196505 -45 1313;-62\
    75620491091 -51 1312;1511099107179 -48 1311;223170782631 -48 1310;2208607084181 -49 1309;-\
    9406918517205 -51 1308;-666647397023 -50 1307;109125128723 -48 1306;208517415363 -46 1305;\
    9259841346817 -51 1304;75874787023 -46 1303;1093883064251 -50 1302;15285768429449 -51 1301\
    \x3b2820421077035 -50 1300;-3398250756805 -50 1299;-1117822210069 -51 1298;340377673373 -5\
    1 1297;-644126020881 -47 1296;1501425538681 -49 1295;6747326580687 -51 1294;3993364333897 \
    -51 1293;-1051429792415 -50 1292;1525663241591 -49 1291;-2349218449879 -51 1290;-297531785\
    6999 -50 1289;13479829779413 -51 1288;-18069547639329 -51 1287;-3275985425133 -51 1286;527\
    8065027381 -50 1285;-512974340753 -51 1284;-792379221059 -51 1283;-1524434357555 -49 1282;\
    -3822767912805 -51 1281;-1693918124551 -50 1280;-1111269745191 -51 1279;-785510005741 -49 \
    1278;5146358288523 -50 1277;-114736772701 -51 1276;-2945984121895 -51 1275;1859719677797 -\
    49 1274;550758221447 -49 1273;-1060637131959 -49 1272;-1423020793753 -50 1271;-57834174141\
    53 -50 1270;1206063175121 -51 1269;-3513764125779 -51 1268;-3671009931457 -50 1267;-100913\
    4479013 -48 1266;4430903835607 -50 1265;-185849315409 -50 1264;-1095103829451 -51 1263;-64\
    7232690917 -49 1262;-2709072513041 -51 1261;-1209499867163 -50 1260;919093578207 -50 1259;\
    -2695461132625 -51 1258;-3989028946823 -51 1257;152541911391 -49 1256;9637057943919 -50 12\
    55;-12758939700351 -51 1254;11123958865713 -51 1253;7880202309023 -51 1252;-3310224960807 \
    -50 1251;635234116239 -48 1250;-1073418567633 -50 1249;1587146650405 -50 1248;-27011219298\
    07 -51 1247;170892331901 -47 1246;652779099331 -48 1245;-5058220004957 -50 1244;7775603517\
    43 -49 1243;-8015309671 -49 1242;-86415482663 -48 1241;537584226627 -51 1240;130360531941\
    7 -51 1239;890137310165 -50 1238;4912670237583 -50 1237;303689905227 -46 1236;-8884379127 \
    -51 1235;-6653199071895 -50 1234;-832534546941 -51 1233;-4153751700877 -51 1232;5692182936\
    1 -46 1231;-2776010913911 -49 1230;-865557448741 -49 1229;3522190537875 -51 1228;417733168\
    3743 -51 1227;-754801021661 -49 1226;2332452312605 -50 1225;2386987953293 -49 1224;7131378\
    70501 -51 1223;279812066227 -47 1222;-108226788453 -45 1221;-1413686222823 -51 1220;235150\
    9915423 -49 1219;-15049091680865 -51 1218;5084148532083 -51 1217;2585462356979 -49 1216;-3\
    47519564073 -49 1215;3462271780495 -51 1214;1027812541371 -49 1213;257307454749 -50 1212;-\
    1369181774221 -49 1211;-800943849447 -50 1210;-565793131167 -51 1209;2311681357605 -51 120\
    8;-6393496453943 -51 1207;-1470068340017 -50 1206;9219851692211 -51 1205;78895460153 -46 1\
    204;-2055083580105 -49 1203;-12773660474601 -51 1202;471811578895 -51 1201;11439234538783 \
    -51 1200;2080852480877 -50 1199;18184762957709 -51 1198;-6960692996729 -51 1197;-673805831\
    4319 -50 1196;-16544045424337 -51 1195;11159177736535 -51 1194;2949702720279 -51 1193;4505\
    84980835 -51 1192;-12237399136337 -51 1191;8478377691449 -50 1190;845572447711 -49 1189;41\
    34975047315 -51 1188;115264829877 -51 1187;8537988336865 -51 1186;9680255303781 -51 1185;-\
    955120653041 -50 1184;3168295970783 -50 1183;10821993667231 -51 1182;3317592765597 -50 118\
    1;2318606000873 -49 1180;-671765328029 -49 1179;17258013667923 -51 1178;2859166169661 -49 \
    1177;-9155416121527 -50 1176;-1158951087379 -49 1175;-5247694957191 -50 1174;377528407207\
    9 -50 1173;-1693439771735 -50 1172;14902418953167 -51 1171;991913908355 -48 1170;-13487550\
    525893 -51 1169;4292303526349 -50 1168;4848472994659 -50 1167;-10328102484207 -51 1166;-76\
    08400813039 -50 1165;-4414976143199 -51 1164;3064432298599 -49 1163;-1247146410297 -47 116\
    2;-242878138335 -49 1161;-69093269017 -45 1160;3233939192447 -50 1159;1439761183037 -49 11\
    58;4322395822779 -50 1157;2447738723321 -49 1156;-3770029736567 -51 1155;13760965835613 -5\
    1 1154;-1192445824753 -47 1153;-611738495497 -51 1152;3614726579091 -51 1151;-103989402345\
    3 -49 1150;172999394935 -48 1149;264546028299 -47 1148;1996104033921 -51 1147;-70558651652\
    43 -51 1146;-4356379969693 -51 1145;-3425448890481 -50 1144;-373307879615 -49 1143;5313502\
    21053 -49 1142;-1755689460827 -51 1141;4318286534737 -51 1140;-3946751536069 -49 1139;-821\
    444954927 -51 1138;612737264135 -50 1137;136070898281 -48 1136;-5988938250763 -51 1135;-51\
    70169831667 -51 1134;741879661861 -50 1133;-820944171495 -50 1132;1062542123281 -49 1131;-\
    693521608549 -50 1130;-4654661873781 -51 1129;3804563973279 -51 1128;1642276347415 -50 112\
    7;-874598658281 -48 1126;-199818783061 -49 1125;2678474614653 -50 1124;-1265269802531 -49 \
    1123;-1186192461455 -49 1122;-2281504544073 -49 1121;-2636172726663 -51 1120;2106513396788\
    1 -52 1119;-14538770432631 -51 901"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-158194842575 -47 50330671;-178934793\
    6103 -48 50330669;-12314177508343 -51 50330667;-700387123261 -49 50330665;-109118499791 -4\
    6 50330663;2351842580765 -50 50330662;56980079519 -46 50330660;-8745925683641 -51 50330658\
    \x3b-526882414089 -51 50330657;-6205601097589 -50 50330625;459244329487 -51 50329647;-8128\
    941866065 -51 50329645;2061215559189 -50 50329643;1310071893787 -49 50329641;580710981153\
    7 -51 50329639;-480586865755 -48 50329638;591961815207 -50 50329636;10949946349037 -51 503\
    29634;1601910792147 -50 50329633;3973533386303 -50 50265135;523687405965 -49 50265133;-181\
    616750507 -48 50265131;-2360124914737 -51 50265129;-39856032277 -44 50265127;223585670129 \
    -51 50265124;509765470709 -50 50265122;-3156715988451 -51 50265121;3009279860413 -51 50265\
    089;-685613082055 -49 50264111;-32221800275 -44 50264109;-3508804669365 -51 50264107;48527\
    0704607 -50 50264105;-346486400439 -48 50264103;-7079714124107 -51 50264100;3991276316481 \
    -51 50264098;-143682196505 -45 50264097;223170782631 -48 50068527;-9406918517205 -51 50068\
    525;-666647397023 -50 50068524;109125128723 -48 50068523;-6275620491091 -51 50068521;15110\
    99107179 -48 50068519;2208607084181 -49 50068518;9259841346817 -51 50068516;75874787023 -4\
    6 50068515;1093883064251 -50 50068514;15285768429449 -51 50068513;208517415363 -46 5006848\
    1;-1117822210069 -51 50067503;-644126020881 -47 50067501;1501425538681 -49 50067500;674732\
    6580687 -51 50067499;2820421077035 -50 50067497;-3398250756805 -50 50067495;340377673373 -\
    51 50067494;3993364333897 -51 50067492;-1051429792415 -50 50067491;1525663241591 -49 50067\
    490;-2349218449879 -51 50067489;-18069547639329 -51 50002991;-3275985425133 -51 50002989;5\
    278065027381 -50 50002988;-512974340753 -51 50002987;-2975317856999 -50 50002985;134798297\
    79413 -51 50002983;-1524434357555 -49 50002980;-3822767912805 -51 50002979;-1693918124551 \
    -50 50002978;-1111269745191 -51 50002977;-792379221059 -51 50002945;-114736772701 -51 5000\
    1967;-2945984121895 -51 50001965;1859719677797 -49 50001964;550758221447 -49 50001963;-785\
    510005741 -49 50001961;5146358288523 -50 50001959;-1060637131959 -49 50001956;-14230207937\
    53 -50 50001955;-5783417414153 -50 50001954;1206063175121 -51 50001953;-3671009931457 -50 \
    49937455;4430903835607 -50 49937453;-185849315409 -50 49937451;-3513764125779 -51 49937449\
    \x3b-1009134479013 -48 49937446;-647232690917 -49 49937444;-2709072513041 -51 49937442;-12\
    09499867163 -50 49937441;-1095103829451 -51 49937409;-2695461132625 -51 49936431;152541911\
    391 -49 49936429;9637057943919 -50 49936427;919093578207 -50 49936425;-3989028946823 -51 4\
    9936422;-12758939700351 -51 49936420;11123958865713 -51 49936418;7880202309023 -51 4993641\
    7;635234116239 -48 49871919;-1073418567633 -50 49871917;1587146650405 -50 49871915;-331022\
    4960807 -50 49871913;170892331901 -47 49871908;652779099331 -48 49871906;-5058220004957 -5\
    0 49871905;-2701121929807 -51 49871873;-8015309671 -49 49870895;537584226627 -51 49870893;\
    890137310165 -50 49870891;777560351743 -49 49870889;303689905227 -46 49870884;-66531990718\
    95 -50 49870882;-4153751700877 -51 49870881;-865557448741 -49 49806351;-2776010913911 -49 \
    49806347;4177331683743 -51 49806346;-754801021661 -49 49806343;3522190537875 -51 49806342;\
    2386987953293 -49 49806341;713137870501 -51 49806338;2332452312605 -50 49806337;2798120662\
    27 -47 49806336;-1413686222823 -51 49804303;-108226788453 -45 49804299;-15049091680865 -5\
    1 49804298;5084148532083 -51 49804295;2351509915423 -49 49804294;2585462356979 -49 4980429\
    3;-347519564073 -49 49804290;3462271780495 -51 49804288;257307454749 -50 49740815;10278125\
    41371 -49 49740811;-1369181774221 -49 49740810;-800943849447 -50 49740807;2311681357605 -5\
    1 49740805;-6393496453943 -51 49740802;-565793131167 -51 49740801;-1470068340017 -50 49740\
    800;78895460153 -46 49738767;9219851692211 -51 49738763;-2055083580105 -49 49738762;-12773\
    660474601 -51 49738759;471811578895 -51 49738757;11439234538783 -51 49738754;208085248087\
    7 -50 49738752;-158194842575 -47 49282063;-700387123261 -49 49282061;-109118499791 -46 492\
    82059;-1789347936103 -48 49282057;-12314177508343 -51 49282055;2351842580765 -50 49282054;\
    56980079519 -46 49282052;-8745925683641 -51 49282050;-6205601097589 -50 49282049;-52688241\
    4089 -51 49282048;459244329487 -51 49280015;1310071893787 -49 49280013;5807109811537 -51 4\
    9280011;-8128941866065 -51 49280009;2061215559189 -50 49280007;-480586865755 -48 49280006;\
    591961815207 -50 49280004;10949946349037 -51 49280002;1601910792147 -50 49280000;397353338\
    6303 -50 49216527;-2360124914737 -51 49216525;-39856032277 -44 49216523;523687405965 -49 4\
    9216521;-181616750507 -48 49216519;223585670129 -51 49216516;509765470709 -50 49216514;300\
    9279860413 -51 49216513;-3156715988451 -51 49216512;-685613082055 -49 49214479;48527070460\
    7 -50 49214477;-346486400439 -48 49214475;-32221800275 -44 49214473;-3508804669365 -51 492\
    14471;-7079714124107 -51 49214468;3991276316481 -51 49214466;-143682196505 -45 49214464;-6\
    960692996729 -51 45612047;18184762957709 -51 45612043;-16544045424337 -51 45612042;1115917\
    7736535 -51 45612040;2949702720279 -51 45612039;-6738058314319 -50 45612038;-1223739913633\
    7 -51 45612037;8478377691449 -50 45612035;845572447711 -49 45612034;450584980835 -51 45612\
    033;4134975047315 -51 45612032;8537988336865 -51 45609999;115264829877 -51 45609995;-95512\
    0653041 -50 45609994;3168295970783 -50 45609992;10821993667231 -51 45609991;9680255303781 \
    -51 45609990;3317592765597 -50 45609989;2318606000873 -49 45609987;-671765328029 -49 45609\
    986;17258013667923 -51 45609984;-9155416121527 -50 45546511;2859166169661 -49 45546507;-11\
    58951087379 -49 45546506;-5247694957191 -50 45546504;3775284072079 -50 45546503;1490241895\
    3167 -51 45546501;991913908355 -48 45546499;-13487550525893 -51 45546498;-1693439771735 -5\
    0 45546497;4292303526349 -50 45546496;-10328102484207 -51 45544463;4848472994659 -50 45544\
    459;-4414976143199 -51 45544458;-1247146410297 -47 45544456;-69093269017 -45 45544455;1439\
    761183037 -49 45544453;2447738723321 -49 45544451;13760965835613 -51 45544450;-61173849549\
    7 -51 45544448;-4490254230043 -51 45087757;1511099107179 -48 45087755;-10740213311251 -51 \
    45087752;2426857341627 -49 45087750;11687834531553 -51 45087747;4430161710059 -50 45087745\
    \x3b15285768429449 -51 45087744;2820421077035 -50 45083663;-1117822210069 -51 45083661;-33\
    98250756805 -50 45083659;1501425538681 -49 45083657;-644126020881 -47 45083656;34037767337\
    3 -51 45083655;6747326580687 -51 45083654;-1051429792415 -50 45083652;3993364333897 -51 45\
    083651;1525663241591 -49 45083649;-2349218449879 -51 45083648;-2975317856999 -50 44956687;\
    -18069547639329 -51 44956685;13479829779413 -51 44956683;5278065027381 -50 44956681;-32759\
    85425133 -51 44956680;-512974340753 -51 44956678;-3822767912805 -51 44956676;-152443435755\
    5 -49 44956675;-792379221059 -51 44956674;-1693918124551 -50 44956673;-1111269745191 -51 4\
    4956672;-785510005741 -49 44948527;1859719677797 -49 44948525;-2945984121895 -51 44948523;\
    -114736772701 -51 44948521;5146358288523 -50 44948520;550758221447 -49 44948518;-142302079\
    3753 -50 44948516;-1060637131959 -49 44948514;1206063175121 -51 44948513;-5783417414153 -5\
    0 44948481;-1039894023453 -49 43514895;264546028299 -47 43514890;1996104033921 -51 4351488\
    7;172999394935 -48 43514886;-4356379969693 -51 43514885;-3425448890481 -50 43514882;-70558\
    65165243 -51 43514881;-373307879615 -49 43514880;531350221053 -49 43512847;-2177594439503\
    9 -51 43512837;4318286534737 -51 43512836;338654231499 -48 43512834;1062542123281 -49 4351\
    2832;-693521608549 -50 43449359;3804563973279 -51 43449354;-874598658281 -48 43449351;-126\
    5269802531 -49 43449349;-2281504544073 -49 43449346;2678474614653 -50 43449345;21065133967\
    881 -52 43449344;-10855783988693 -51 42990605;104258302073 -49 42990598;-399569194135 -47 \
    42990593;-1209499867163 -50 42990592;-2695461132625 -51 42974223;919093578207 -50 42974221\
    \x3b-3989028946823 -51 42974217;9637057943919 -50 42974215;152541911391 -49 42974214;11123\
    958865713 -51 42974210;-12758939700351 -51 42974209;7880202309023 -51 42974208;-9103920906\
    63 -47 40893451;4177331683743 -51 40893449;502986451231 -51 40893446;2386987953293 -49 408\
    93444;5378042495711 -51 40893441;279812066227 -47 40893440;-108226788453 -45 40885260;-141\
    3686222823 -51 40885259;-15049091680865 -51 40885257;2351509915423 -49 40885256;5084148532\
    083 -51 40885254;2585462356979 -49 40885252;-347519564073 -49 40885249;3462271780495 -51 4\
    0885248;1027812541371 -49 40631308;257307454749 -50 40631307;-1369181774221 -49 40631305;-\
    800943849447 -50 40631302;2311681357605 -51 40631300;-565793131167 -51 40631299;-639349645\
    3943 -51 40631297;-1470068340017 -50 40631296;9219851692211 -51 40623116;78895460153 -46 4\
    0623115;-2055083580105 -49 40623113;-12773660474601 -51 40623110;471811578895 -51 40623108\
    \x3b11439234538783 -51 40623105;2080852480877 -50 40623104;635234116239 -48 40500271;15871\
    46650405 -50 40500267;-3310224960807 -50 40500265;-1073418567633 -50 40500262;-27011219298\
    07 -51 40500260;652779099331 -48 40500258;-5058220004957 -50 40500257;170892331901 -47 405\
    00225;-8015309671 -49 40483887;890137310165 -50 40483883;777560351743 -49 40483881;5375842\
    26627 -51 40483878;-6653199071895 -50 40483874;-4153751700877 -51 40483873;303689905227 -4\
    6 40483841;2806017490245 -49 7339019;-16544045424337 -51 7339017;-2316938892103 -51 733901\
    5;2949702720279 -51 7339014;-12237399136337 -51 7339012;17407340363733 -51 7339010;8455724\
    47711 -49 7339009;4134975047315 -51 7339008;115264829877 -51 7330828;8537988336865 -51 733\
    0827;-955120653041 -50 7330825;9680255303781 -51 7330824;3168295970783 -50 7330823;1082199\
    3667231 -51 7330822;3317592765597 -50 7330820;2318606000873 -49 7330818;-671765328029 -49 \
    7330817;17258013667923 -51 7330816;2859166169661 -49 7076876;-9155416121527 -50 7076875;-1\
    158951087379 -49 7076873;-5247694957191 -50 7076871;3775284072079 -50 7076870;149024189531\
    67 -51 7076868;-1693439771735 -50 7076867;991913908355 -48 7076866;-13487550525893 -51 707\
    6865;4292303526349 -50 7076864;-4414976143199 -51 7060524;-1247146410297 -47 7060523;48484\
    72994659 -50 7060521;-10328102484207 -51 7060519;-69093269017 -45 7060518;1439761183037 -4\
    9 7060515;2447738723321 -49 7060514;-611738495497 -51 7060513;13760965835613 -51 7060481;-\
    1039894023453 -49 3144715;702091451533 -48 3144712;1996104033921 -51 3144710;-142653064186\
    7 -48 3144707;-3425448890481 -50 3144705;-373307879615 -49 3144704;531350221053 -49 312833\
    1;4318286534737 -51 3128325;-21775944395039 -51 3128323;338654231499 -48 3128321;106254212\
    3281 -49 3128320;-693521608549 -50 2620427;3804563973279 -51 2620424;-874598658281 -48 262\
    0422;2678474614653 -50 2620420;-1265269802531 -49 2620419;-2281504544073 -49 2620417;21065\
    133967881 -52 2620416;-4654661873781 -51 27023244903088128;-1755689460827 -51 270232449030\
    59456;-7608400813039 -50 27023244903055424;-86415482663 -48 27023244903055368;164227634741\
    5 -50 27023244898893824;-821444954927 -51 27023244898865152;3064432298599 -49 270232448988\
    61120;1303605319417 -51 27023244898861064;-199818783061 -49 27023244894699520;13607089828\
    1 -48 27023244894670848;3233939192447 -50 27023244894667264;-242878138335 -49 270232448946\
    66816;4912670237583 -50 27023244894666760;-1186192461455 -49 27023244890505216;-5170169831\
    667 -51 27023244890476544;4322395822779 -50 27023244890472512;-8884379127 -51 270232448904\
    72456;-2636172726663 -51 27023244886310912;-820944171495 -50 27023244886282240;-1192445824\
    753 -47 27023244886278656;-3770029736567 -51 27023244886278208;-832534546941 -51 270232448\
    86278152;-14538770432631 -51 27023244884185088;3614726579091 -51 27023244884181056;5692182\
    9361 -46 27023244884181000"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 9 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ)
    orbit (9 : Fin 376) 9 367 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (9 : Fin 376)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (9 : Fin 376) 9 64 303 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (9 : Fin
      376) 73 64 239 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (9 : Fin
      376) 137 64 175 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (9 : Fin
      376) 201 64 111 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (9 : Fin
      376) 265 64 47 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq, part320_eq]

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 9 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 9 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows009Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows010Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 10 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "38173178285675 -52 1349;175027839\
    0827 -51 1350;1892724672541 -51 1351;1211995941725 -48 1352;2773781805807 -50 1353;89070501839\
    81 -51 1354;336115781117 -51 1355;-5042970356421 -51 1356;-54910742441 -49 1357;-802831458110\
    3 -50 1358;-189856744041 -47 1359;-7948492806663 -51 1360;1914312471813 -50 1361;1123808214346\
    9 -51 1362;165338145181 -50 1363;-1442582286851 -50 906;3194563416409 -51 1136;3064303000197 -\
    51 1364;-17501432681079 -51 1365;-8128478343753 -51 1366;-4109690181761 -50 1367;130054692448\
    9 -48 1368;4240901466931 -51 1369;8947252236417 -51 1370;-5100102168709 -50 1371;585574191458\
    9 -51 1372;1850322411489 -51 1373;16532588812685 -51 1374;6878773121027 -51 1375;700834555039 \
    -51 1376;170818317213 -51 1377;-5302740383043 -51 1378;493458940325 -50 1379;-2463874889811 -5\
    1 1380;-2919729609215 -51 1381;-6465091695321 -50 1382;439825118141 -51 1383;-7593148448845 -5\
    0 1384;7582729757255 -51 1385;-2653595061113 -50 1386;-17122750087 -49 1387;1911386987553 -51 \
    1388;-1330994929057 -51 1389;-5693565611281 -51 1390;11354917682021 -51 1391;-104402560269 -4\
    8 1392;-12810886320439 -51 1393;-3457278112809 -51 1394;4751371367889 -51 1395;4516517365581 -\
    51 1396;-10802778081 -47 1397;-6910325868825 -51 1398;-1933932839043 -51 1399;7368695781159 -5\
    1 1400;-6615987486423 -51 1401;-3767615374475 -50 1402;-4267428486211 -51 1403;-273900335713 -\
    47 1404;-928423227055 -49 1405;-2923739777437 -48 1406;3214528161459 -51 1407;8093402823825 -5\
    1 1408;-2188830164661 -50 1409;-2890865961443 -49 1410"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (10 : Fin 376) 10 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (10 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (10 : Fin 376)) 4503599627370496 true 10 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-1145049803951 -49 1411;108702260\
    9059 -49 1412;-7647438216579 -50 1413;9040621243761 -51 1414;6698482021281 -51 1415;-111662236\
    12287 -51 1416;2130072569703 -51 1417;-3545473237103 -49 1418;3058185756689 -50 1419;261592913\
    647 -46 1420;14798812917979 -51 1421;3075216190031 -50 1422;-1499193151085 -48 1423;-633242915\
    89 -50 1424;13512870439893 -51 1425;-11124087184451 -51 1426;-1464921502975 -50 1427;-18867177\
    77917 -49 1428;5861480694873 -50 1429;-3619927830417 -49 1430;-11798897300877 -51 1431;3666984\
    861481 -51 1432;-6372025919119 -51 1433;1335349413027 -50 1434;2011076717265 -51 1435;92461307\
    6247 -48 1436;-1835960326203 -50 1437;-2170291127249 -50 1438;-6533656155813 -51 1439;13982502\
    6805 -51 1440;2694851237039 -50 1441;3106696934541 -50 1442;-9575878410013 -51 1443;4845961131\
    149 -50 1444;4482518812505 -51 1445;574199200099 -48 1446;-725811162239 -48 1447;-159037448221\
    01 -51 1448;-3522254786247 -50 1449;5670408499051 -50 1450;763434810399 -50 1451;145501594022\
    5 -50 1452;861548885085 -47 1453;4198498949155 -50 1454;9471997071 -48 1455;2681965732965 -50 \
    1456;-8499083970955 -51 1457;2689504508395 -49 1458;38669262607 -49 1459;-1074285174873 -47 14\
    60;1739878337733 -49 1461;7428653304481 -51 1462;-6220429889439 -50 1463;-11697338485051 -51 1\
    464;1960771458365 -51 1465;72226990405 -45 1466;-4494758435835 -51 1467;-1619166042919 -49 146\
    8;3512582583089 -50 1469;6427443551275 -51 1470;35003017273 -51 1471;-7795363019125 -51 1472;-\
    8380804741637 -51 1473;-4579553305185 -51 1474"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (10 : Fin 376) 74 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (10 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (10 : Fin 376)) 4503599627370496 true 74 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "924219690501 -49 1475;-5257731378\
    257 -51 1476;5004649707613 -51 1477;-1714356226951 -49 1478;3667007895889 -51 1479;-1805099957\
    8311 -51 1480;1610803294827 -49 1481;-4000811654035 -50 1482;2906483205093 -50 1483;-477230695\
    117 -50 1484;81392048615 -45 1485;5303272348933 -51 1486;-3175176315737 -51 1487;375105361229\
    5 -50 1488;5108513533511 -51 1489;-3981308369279 -51 1490;1774936490933 -51 1491;-586458413535\
    1 -50 1492;2844656220971 -50 1493;-444869456857 -50 1494;-3641048435459 -51 1495;1765966916559\
    5 -51 1496;-4716511989513 -50 1497;-344730368631 -48 1498;-1444809043713 -49 1499;-40453939558\
    83 -51 1500;6628788482877 -51 1501;2488005892615 -49 1502;-2095109957013 -50 1503;411723562992\
    5 -50 1504;2302671887061 -49 1505;714186061497 -51 1506;3085428583991 -51 1507;4860269078165 -\
    51 1508;4125089111285 -50 1509;-3371815220327 -51 1510;1860282696445 -49 1511;1435040992097 -5\
    0 1512;-313716976381 -47 1513;-2242058928345 -51 1514;5596852844809 -50 1515;-1635124200525 -4\
    9 1516;2763140980697 -49 1517;577733587171 -50 1518;-3833854354315 -51 1519;4271230564385 -51 \
    1520;2583746603603 -51 1521;7584221391933 -51 1522;327183244533 -48 1523;8003254185009 -51 152\
    4;-4248061986475 -51 1525;1009874103639 -49 1526;583895368497 -50 1527;6627165051475 -51 1528;\
    2972929450837 -51 1529;-2559079910339 -49 1530;-1219101455521 -51 1531;4134490065061 -50 1532;\
    -1850119246723 -49 1533;6182331738665 -50 1534;-7881299325649 -50 1535;-196662816021 -50 1536;\
    1440849161905 -49 1537;927675400369 -51 1538"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (10 : Fin 376) 138 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (10 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (10 : Fin 376)) 4503599627370496 true 138 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "1762457135869 -50 1539;-446361695\
    5285 -51 1540;10905812806647 -51 1541;-404684462831 -51 1542;-2439635394243 -51 1543;-90924829\
    61783 -51 1544;2733889457259 -49 1545;12778772631289 -51 1546;293513068009 -50 1547;-512807310\
    6129 -51 1548;12248216224445 -51 1549;-14608419744247 -51 1550;-823207389613 -50 1551;-6692262\
    747601 -51 1552;-4738726286501 -51 1553;9057176667411 -51 1554;-15635338684285 -51 1555;-89395\
    05779785 -51 1556;-1950475580885 -49 1557;-4183614931339 -51 1558;11027445263989 -51 1559;1274\
    5825480619 -51 1560;5495903802365 -51 1561;3638476553439 -51 1562;8882949608045 -51 1563;-2157\
    582991099 -50 1564;21241010440641 -51 1565;427745087847 -48 1566;-1725926024883 -50 1567;46404\
    46167135 -51 1568;375009321245 -48 1569;629995608351 -50 1570;-7249498971207 -51 1571;44741025\
    89339 -51 1572;-10231188714959 -51 1573;-59157305461 -47 1574;2925634429125 -50 1575;-83718836\
    0879 -48 1576;278204486725 -51 1577;2457782791465 -49 1578;-5762172038593 -51 1579;32752261217\
    7 -48 1580;503383786379 -51 1581;-573964765331 -47 1582;19446861432601 -51 1583;-920882487881 \
    -51 1584;1107734186951 -51 1585;-7839662518867 -51 1586;-13587288616787 -51 1587;1221803346353\
    7 -51 1588;10670345345335 -51 1589;25205431559 -48 1590;14356479104671 -51 1591;3386350106419 \
    -51 1592;-1070539537867 -51 1593;869208599531 -47 1594;13612925680815 -51 1595;16628631619387 \
    -51 1596;-1655809920259 -50 1597;3118272512801 -48 1598;710332354025 -48 1599;-4035390564365 -\
    51 1600;-1255491547189 -50 1601;2335482774963 -51 1602"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (10 : Fin 376) 202 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (10 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (10 : Fin 376)) 4503599627370496 true 202 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-684059519581 -48 1603;5901152696\
    5 -48 1604;-1209897556029 -49 1605;-1392818981047 -51 1606;3414665113839 -51 1607;36433738137\
    7 -50 1608;-4172834539279 -49 1609;2670523725743 -51 1610;-12747764509867 -51 1611;53259666287\
    37 -51 1612;-3354325638305 -50 1613;-5251983413969 -51 1614;-323310934197 -51 1615;-1190518088\
    0171 -51 1616;-2269054349295 -50 1617;4601285264109 -50 1618;-65844082459 -44 1619;-2004302197\
    33 -47 1620;-1997653280489 -49 1621;433285965337 -49 1622;-4983351361471 -51 1623;-10448552136\
    023 -51 1624;1246037105179 -49 1625;-7311128633173 -50 1626;18881154045891 -51 1627;-112179348\
    08399 -51 1628;-8462083863831 -51 1629;884094043295 -51 1630;-13456334506349 -51 1631;44111338\
    74391 -51 1632;-86260673397 -51 1633;2186798044519 -51 1634;481429853053 -51 1635;-22243853994\
    93 -51 1636;-632912130321 -48 1637;-14236225054425 -51 1638;89115349439 -47 1639;-61329665042\
    1 -51 1640;118440772369 -44 1641;-6110932071469 -51 1642;-434427301463 -50 1643;1210720198290\
    5 -51 1644;20467881307109 -51 1645;1153013629247 -51 1646;-7128809502479 -51 1647;464278740591\
    3 -50 1648;-6605568636149 -51 1649;328325106041 -47 1650;-1718658303509 -51 1651;-107816578384\
    89 -51 1652;7239832245407 -51 1653;-2621675395821 -50 1654;903742133469 -51 1655;-17316693107\
    3 -51 1656;-1044701232347 -49 1657;9123346731925 -50 1658;3718293095097 -50 1659;277557181367 \
    -51 1660;-4081668461069 -51 1661;2851914958107 -51 1662;-9730350868275 -50 1663;-379694753221\
    1 -50 1664;528179506465 -49 1665;7000029778791 -51 1666"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (10 : Fin 376) 266 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (10 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (10 : Fin 376)) 4503599627370496 true 266 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "1539199812605 -51 1667;-175602204\
    8507 -49 1668;-10656209899051 -51 1669;-4110361855019 -50 1670;2221169439277 -50 1671;19168720\
    46377 -50 1672;-280512324151 -48 1673;8630013599991 -51 1674;-3206594067785 -51 1675;-51861280\
    46951 -50 1676;18071089298723 -51 1677;934272472121 -48 1678;2927657309131 -50 1679;2896419416\
    425 -51 1680;-3467279678575 -50 1681;-13180704147029 -51 1682;3483086763865 -51 1683;-18028592\
    61583 -51 1684;13741604069911 -51 1685;-816225981951 -51 1686;-1626781398643 -50 1687;-1006021\
    2747877 -51 1688;2341107985 -48 1689;10539682863771 -50 1690;-4076554756419 -51 1691;-14498181\
    5263 -44 1692;-318619870731 -46 1693;-1221648335313 -51 1694;-2660476567981 -51 1695;-11871769\
    572609 -51 1696;5945452868699 -51 1697;-6436723693671 -51 1698;-3094504877423 -51 1699;-210956\
    8215523 -49 1700;2207908088209 -50 1701;-3512827019801 -50 1702;-151248853121 -48 1703;-266923\
    1532787 -50 1704;90710628019 -51 1705;1217633918781 -50 1706;6331026833009 -51 1707;7708783361\
    71 -49 1708;-9088769193611 -51 1709;-3787491804359 -51 1710;-30656190123 -46 1711;231722737477\
    9 -49 1712"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (10 : Fin 376) 330 46 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (10 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (10 : Fin 376)) 4503599627370496 true 330 46 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-9088769193611 -51 27039187962200064;\
    15599936332125 -51 27039187953811456;727134876813 -50 27039187951685632;-924195294085 -49 \
    27039187949588480;-151248853121 -48 27039187945422848;-3512827019801 -50 27039187943325696\
    \x3b2207908088209 -50 27039187941228544;770878336171 -49 27039187821658624;-6888367963833 \
    -50 27039187807010816;-11871769572609 -51 27039119511130112;-3094504877423 -51 27039119509\
    032960;-6436723693671 -51 27039119506932224;5945452868699 -51 27039119504835072;-407655475\
    6419 -51 27039119502741504;10539682863771 -50 27039119500644352;2341107985 -48 27039119498\
    547200;-1221648335313 -51 27039119364329472;-1802859261583 -51 27039119242723328;229523966\
    579 -51 27039119234334720;-3499232532245 -49 27039119232237568;-318619870731 -46 270391192\
    32208896;6807044712761 -51 27039119230140416;-144981815263 -44 27039119230111744;292765730\
    9131 -50 27039119225946112;934272472121 -48 27039119223848960;18071089298723 -51 270391192\
    21751808;-2660476567981 -51 27039119102181888;-10060212747877 -51 27039119095894016;-74758\
    36677477 -51 27039119087534080;-3206594067785 -51 27039114945626176;2221169439277 -50 2703\
    9114939367424;8630013599991 -51 27039114939334720;-4110361855019 -50 27039114937237512;-17\
    56022048507 -49 27039114930978816;-280512324151 -48 27039114930946112;1539199812605 -51 27\
    039114928881664;-10656209899051 -51 27039114928848904;7000029778791 -51 27039114926751808;\
    528179506465 -49 27039114792566784;1916872046377 -50 27039114792534080;2851914958107 -51 2\
    7036989006053376;-3796947532211 -50 27036989003956224;-9730350868275 -50 27036988999761920\
    \x3b277557181367 -51 27036988997636096;9123346731925 -50 27036988995538944;-173166931073 -\
    51 27036988989276160;-2621675395821 -50 27036988987179008;-200430219733 -47 27036988871835\
    648;4601285264109 -50 27036988869738496;-65844082459 -44 27036988865544192;-323310934197 -\
    51 27036988863447040;3718293095097 -50 27036988863418368;-11905180880171 -51 2703698886134\
    9888;-4081668461069 -51 27036988861321216;-2269054349295 -50 27036988859224064;-5251983413\
    969 -51 27036988857126912;-5922011188199 -50 27036988855058432;1147161699349 -51 270369888\
    52961280;-3354325638305 -50 27036988850864128;2670523725743 -51 27036988848766976;72398322\
    45407 -51 27036988785852416;-4172834539279 -49 27036988781658112;-10781657838489 -51 27036\
    851902615552;328325106041 -47 27036851900514816;-434427301463 -50 27036851894226944;-17186\
    58303509 -51 27036851833405952;20467881307109 -51 27036851827118080;364337381377 -50 27036\
    851701285376;2017952854635 -49 27036851692900352;-1392818981047 -51 27036851692896768;-125\
    5491547189 -50 27036851690803200;3414665113839 -51 27036851690799616;710332354025 -48 2703\
    6851686605312;118440772369 -44 27036851634208768;-798539808469 -51 27036851625820160;11530\
    13629247 -51 27036851625791488;-7424760852423 -50 27036851623723008;-632912130321 -48 2703\
    6851619528704;-684059519581 -48 27036851619496448;4411133874391 -51 27036851617431552;4642\
    787405913 -50 27036851497861632;-6605568636149 -51 27036851491573760;-1209897556029 -49 27\
    036851485282304;59011526965 -48 27036851485278720;667056974393 -49 27036851483213824;-1655\
    809920259 -50 27036851365773312;-1070539537867 -51 27036851363676160;-7128809502479 -51 27\
    036851363643904;869208599531 -47 27036851359481856;13612925680815 -51 27036851357384704;-6\
    110932071469 -51 27036851357356032;16628631619387 -51 27036851355287552;3386350106419 -51 \
    27036851351093248;3118272512801 -48 27036851351064576;2335482774963 -51 27036851351060992;\
    -2872249834411 -51 27036851348996096;14356479104671 -51 27036851346898944;25205431559 -48 \
    27036851344801792;-13587288616787 -51 27036851342704640;12218033463537 -51 270368513406074\
    88;-837188360879 -48 27035889360207872;2925634429125 -50 27035889358110720;4474102589339 -\
    51 27035889351790592;-11177705602335 -51 27035889347596288;-7249498971207 -51 270358893454\
    99136;4640446167135 -51 27035889343430656;2130032893331 -50 27035889339236352;-17259260248\
    83 -50 27035889337139200;427745087847 -48 27035889270030336;6627165051475 -51 270347898485\
    80096;2603643575775 -50 27034789842288640;8003254185009 -51 27034789840191488;-16305960302\
    11 -51 27034789835968512;7584221391933 -51 27034789833871360;4271230564385 -51 27034789831\
    802880;-156263468839 -48 27034789827608576;577733587171 -50 27034789825511424;276314098069\
    7 -49 27034789758402560;-1635124200525 -49 27034515239079936;5596852844809 -50 27034515234\
    885632;-2242058928345 -51 27034515232788480;4125089111285 -50 27034515230691328;4860269078\
    165 -51 27034515226497024;3085428583991 -51 27034515224399872;1435040992097 -50 2703451515\
    7291008;-313716976381 -47 27034515090182144;2302671887061 -49 27034514970673152;4117235629\
    925 -50 27034514966478848;-2095109957013 -50 27034514964381696;2488005892615 -49 270345149\
    62284544;6628788482877 -51 27034514958090240;1860282696445 -49 27034514958061568;-40453939\
    55883 -51 27034514955993088;-3371815220327 -51 27034514955964416;-344730368631 -48 2703451\
    4953895936;-1444809043713 -49 27034514951798784;-4716511989513 -50 27034514949701632;17659\
    669165595 -51 27034514947604480;714186061497 -51 27034514888855552;-3641048435459 -51 2703\
    4514880495616;1246037105179 -49 27034513427136576;433285965337 -49 27034513422942720;-1997\
    653280489 -49 27034513355833856;884094043295 -51 27034513288724992;18881154045891 -51 2703\
    4513091592256;-10448552136023 -51 27034513087398400;-8462083863831 -51 27034513020289536;-\
    11217934808399 -51 27034512953180672;-573964765331 -47 27034512823157248;-7311128633173 -5\
    0 27034512823156800;-83949401563 -44 27034512818962944;278204486725 -51 27034512816865792;\
    -7839662518867 -51 27034512814768640;19446861432601 -51 27034512810574336;327522612177 -4\
    8 27034512808477184;1107734186951 -51 27034512806380032;-920882487881 -51 2703451280428288\
    0;503383786379 -51 27034512802185280;2457782791465 -49 27034512800088576;1774936490933 -5\
    1 27034497782415360;-444869456857 -50 27034497782383104;-3981308369279 -51 270344977781883\
    52;3751053612295 -50 27034497774026752;2844656220971 -50 27034497773994496;-3175176315737 \
    -51 27034497769832448;5108513533511 -51 27034497769799744;5303272348933 -51 27034497767703\
    040;81392048615 -45 27034497700626432;-5864584135351 -50 27034497700594176;-2157582991099 \
    -50 27034378068558336;-4183614931339 -51 27034378064364032;-1950475580885 -49 270343780622\
    66880;21241010440641 -51 27034377995158016;11027445263989 -51 27034377793831424;8882949608\
    045 -51 27034377726722560;9057176667411 -51 27034377598828544;-6692262747601 -51 270343775\
    94634240;5495903802365 -51 27034377594601984;-823207389613 -50 27034377592537088;127458254\
    80619 -51 27034377592504832;-15635338684285 -51 27034377590439936;-4738726286501 -51 27034\
    377584148480;-14608419744247 -51 27034377582051328;-5128073106129 -51 27034377579954176;29\
    3513068009 -50 27034377577857024;-8939505779785 -51 27034377525395968;12778772631289 -51 2\
    7034377510748160;3638476553439 -51 27034377458287104;12248216224445 -51 27034377443639296;\
    -9092482961783 -51 27034214658478080;-4463616955285 -51 27034214654280192;927675400369 -5\
    1 27034214652183040;6182331738665 -50 27034214647992320;4134490065061 -50 2703421464589516\
    8;-2559079910339 -49 27034214578786304;2733889457259 -49 27034214511677440;-404684462831 -\
    51 27034214249529856;-196662816021 -50 27034214243241984;-477230695117 -50 270259938184724\
    48;2906483205093 -50 27025993816375296;1610803294827 -49 27025993814278144;-4000811654035 \
    -50 27025993812152320;3667007895889 -51 27025993810055168;5004649707613 -51 27025993805889\
    536;-1714356226951 -49 27025993803792384;924219690501 -49 27025993801695232;9407981327241 \
    -51 27025993749266432;-6372025919119 -51 27025993747169280;6337683687535 -51 2702599374297\
    4976;-18050999578311 -51 27025993742946304;-11798897300877 -51 27025993740849152;586148069\
    4873 -50 27025993738780672;-27284313811593 -51 27025993734586368;-1464921502975 -50 270259\
    93732489216;-4579553305185 -51 27025993667477504;-11124087184451 -51 27025993665380352;-83\
    80804741637 -51 27025719208972288;-7795363019125 -51 27025719206871552;-4494758435835 -51 \
    27025719204777984;1960771458365 -51 27025719200583680;3058185756689 -50 27025719137669120;\
    13512870439893 -51 27025719137665536;-2389841390623 -49 27025719133474816;-63324291589 -5\
    0 27025719133471232;2130072569703 -51 27025719131374080;6427443551275 -51 2702571900554496\
    0;35003017273 -51 27025718999257088;-1499193151085 -48 27025718997159936;3075216190031 -5\
    0 27025718997156352;-2740673213973 -50 27025718936371200;7583330354909 -51 270257189321768\
    96;-1619166042919 -49 27025718932148224;-1074285174873 -47 27025718930079744;1479881291797\
    9 -51 27025718930047488;2258934062625 -51 27025718925885440;9471997071 -48 270257189237882\
    88;-7647438216579 -50 27025718806347776;1087022609059 -49 27025718804250624;3512582583089 \
    -50 27025718804218368;6698482021281 -51 27025718802153472;9040621243761 -51 27025718797959\
    168;-11697338485051 -51 27025718797930496;-1145049803951 -49 27025718795862016;-1116622361\
    2287 -51 27025718795833344;261592913647 -46 27025718795829760;-2890865961443 -49 270257187\
    93764864;-2188830164661 -50 27025718791667712;21854332188065 -51 27025718789570560;-292373\
    9777437 -48 27025718787473408;3214528161459 -51 27025718785376256;5670408499051 -50 270254\
    27151196160;574199200099 -48 27025427149095424;4845961131149 -50 27025427144904704;1398250\
    26805 -51 27025427142807552;-2170291127249 -50 27025427075698688;861548885085 -47 27025427\
    008589824;1455015940225 -50 27025426874372096;-3767615374475 -50 27025426748542976;7368695\
    781159 -51 27025426746445824;-15903744822101 -51 27025426746442240;4516517365581 -51 27025\
    426742251520;2756115756273 -51 27025426740154368;-5693565611281 -51 27025426738057216;-928\
    423227055 -49 27025426735960064;-273900335713 -47 27025426731765760;-6910325868825 -51 270\
    25426729665024;-104402560269 -48 27025426727571456;1911386987553 -51 27023794726010880;-26\
    87840561287 -50 27023794721816576;7582729757255 -51 27023794719690752;-7593148448845 -50 2\
    7023794717593600;-12490358272501 -51 27023794713427968;-2919729609215 -51 2702379471133081\
    6;-2463874889811 -51 27023794709233664;493458940325 -50 27023794642124800;-5302740383043 -\
    51 27023245238603776;4240901466931 -51 27023245234409472;-4109690181761 -50 27023245232312\
    320;-17501432681079 -51 27023245230215168;700834555039 -51 27023245163106304;687877312102\
    7 -51 27023245095997440;165338145181 -50 27023244970196992;1914312471813 -50 2702324496600\
    2688;-189856744041 -47 27023244963905536;1850322411489 -51 27023244963876864;-54910742441 \
    -49 27023244961808384;-5100102168709 -50 27023244961779712;336115781117 -51 27023244959711\
    232;8907050183981 -51 27023244957614080;1211995941725 -48 27023244955516928;1750278390827 \
    -51 27023244953419776;3194563416409 -51 27023244894670848;11238082143469 -51 2251854582697\
    9840;170818317213 -51 22518545826976256;-4267428486211 -51 22518545826975808;763434810399 \
    -50 22518545826975752;-2439635394243 -51 22518545826975745;-7948492806663 -51 225185458248\
    82688;16532588812685 -51 22518545824879104;-6615987486423 -51 22518545824878656;-352225478\
    6247 -50 22518545824878600;10905812806647 -51 22518545824878593;5855741914589 -51 22518545\
    822781952;-8028314581103 -50 22518545822778368;-725811162239 -48 22518545822777920;-193393\
    2839043 -51 22518545822777864;1762457135869 -50 22518545822777857;8947252236417 -51 225185\
    45820684800;-5042970356421 -51 22518545820681216;-10802778081 -47 22518545820680768;448251\
    8812505 -51 22518545820680712;1440849161905 -49 22518545820680705;2773781805807 -50 225185\
    45818591232;1300546924489 -48 22518545818587648;4751371367889 -51 22518545818587200;-95758\
    78410013 -51 22518545818587144;-7881299325649 -50 22518545818587137;1892724672541 -51 2251\
    8545816494080;-8128478343753 -51 22518545816490496;-7421183846361 -51 22518545816489992;-1\
    850119246723 -49 22518545816489985;38173178285675 -52 22518545814396928;3064303000197 -51 \
    22518545814393344;11354917682021 -51 22518545814392896;-6533656155813 -51 2251854581439284\
    0;-1219101455521 -51 22518545814392833;-1442582286851 -50 22518545747284480;-133099492905\
    7 -51 22518545747284032;-1835960326203 -50 22518545747283976;2972929450837 -51 22518545747\
    283969"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 10 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ)
    orbit (10 : Fin 376) 10 366 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (10 : Fin 376)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (10 : Fin 376) 10 64 302 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (10 : Fin
      376) 74 64 238 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (10 : Fin
      376) 138 64 174 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (10 : Fin
      376) 202 64 110 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (10 : Fin
      376) 266 64 46 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq, part320_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 10 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 10 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows010Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows011Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 11 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "14946526386221 -50 1713;-26121701\
    4151 -51 1352;2002743583063 -49 1714;-6267324595287 -51 1715;3705414286961 -50 1716;6821632246\
    677 -51 1717;-141411879503 -48 1718;-7945888818299 -51 1719;931414044423 -47 1720;-12582340967\
    5 -48 1721;-6074462849019 -50 1722;-5330956362303 -50 1723;246608067501 -50 1724;-686429905212\
    9 -51 1725;-9033714659731 -51 907;8341116830135 -51 1137;5522454527927 -51 1726;-894157745841\
    1 -51 1727;-3654191062349 -50 1728;15065347416163 -51 1729;1706116411257 -49 1730;308675541330\
    57 -51 1731;1277313459315 -48 1371;967457491403 -48 1732;-2581099160889 -50 1373;642987525307\
    3 -51 1733;163198404217 -47 1734;984770554245 -50 1735;-3950028859107 -49 1736;2661723177909 -\
    51 1737;883265584557 -50 1738;-4984343947699 -50 1739;212238869847 -45 1740;-387395120759 -50 \
    1741;13944899119455 -51 1742;2691558621459 -49 1743;-493305494453 -51 1744;-6399274469331 -50 \
    1745;-2581877522161 -50 1746;1701667909465 -49 1747;-13467053200635 -51 1748;-3276869548735 -5\
    1 1749;5661528310385 -50 1750;-1540690238715 -48 1751;-8657185827523 -51 1752;1952416560921 -5\
    1 1753;1373032226681 -50 1754;-10813477414453 -51 1755;-13256429577095 -51 1756;6091213385207 \
    -50 1757;-8356259225733 -51 1758;2623984263023 -51 1759;-3634308741961 -50 1760;1528350049055\
    7 -51 1761;-5491844293621 -50 1762;205369285643 -50 1763;-5684403688913 -51 1764;-412503138414\
    9 -50 1765;-7159408680847 -49 1766;12972971439507 -50 1767;-2983819850675 -51 1768;-2174682738\
    709 -49 1769;1538290645145 -50 1770;2760972174123 -51 1771"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (11 : Fin 376) 11 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (11 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (11 : Fin 376)) 4503599627370496 true 11 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-1147424171945 -51 1772;-29752916\
    79863 -51 1773;-2256121174115 -49 1774;9242857713319 -50 1775;-8514805419397 -51 1776;29861350\
    04621 -48 1777;-774584935147 -48 1778;2278730681297 -51 1779;-15336590597095 -51 1780;97430217\
    80965 -51 1781;-3560544759395 -50 1782;-923399405339 -49 1783;274482241845 -50 1784;-176172623\
    5509 -51 1785;1088669944423 -51 1786;-218651271513 -49 1787;-6081755963253 -50 1788;-251153599\
    1 -44 1789;5857720444745 -51 1790;1176893239517 -48 1791;-94584810161 -46 1792;2318794981131 -\
    49 1793;2293360040285 -50 1794;-2548579040015 -49 1795;1709506823867 -49 1796;-7077037996375 -\
    51 1797;-2831294372717 -51 1798;17478467122065 -51 1799;10819276012189 -51 1800;2654572934404\
    5 -51 1801;-1542854361545 -49 1802;1857222904105 -50 1803;8986549765689 -51 1804;-323167374594\
    3 -50 1805;4472202483973 -51 1806;-1068591665401 -49 1807;-4091619135449 -50 1808;-74998860190\
    03 -51 1809;124464433637 -47 1810;-3546510039357 -51 1811;-3165718874007 -49 1812;171712619332\
    3 -50 1813;-34258184959 -49 1814;-1590201801471 -49 1815;2901109591739 -51 1816;-412916578643\
    3 -51 1817;-3262043615727 -50 1818;203530003951 -47 1819;-3698044992787 -50 1820;-626849319330\
    9 -51 1821;-959025410949 -49 1822;-495691987741 -51 1823;6688017953353 -51 1824;9933750076759 \
    -51 1825;-3679188063719 -50 1826;-4658106497151 -51 1827;586238330329 -49 1828;19754707851861 \
    -51 1829;-15405986669759 -51 1830;-13839754280163 -51 1831;162157119635 -45 1832;579888459894\
    7 -49 1833;-12942833955497 -51 1834;12666348378179 -51 1835"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (11 : Fin 376) 75 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (11 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (11 : Fin 376)) 4503599627370496 true 75 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-1649348295237 -50 1836;695727708\
    629 -49 1837;-6855970614349 -50 1838;-2715438210051 -50 1839;11219678883465 -51 1840;956489138\
    8405 -51 1841;8166287573093 -51 1842;-5486528646269 -50 1843;-7197198376961 -50 1844;-74929945\
    5247 -48 1845;-7585993274657 -50 1846;7778389545105 -51 1847;-984118195823 -51 1848;1908924002\
    627 -51 1849;-10705553525919 -51 1850;-297347386701 -51 1851;434632720403 -49 1852;-3211437716\
    715 -49 1853;-4906896438877 -51 1854;10821279650235 -51 1855;-453572486927 -50 1856;8387755645\
    1 -47 1857;2164186535853 -50 1858;3323309860089 -51 1859;-13285939338115 -51 1860;576276068656\
    5 -51 1861;2320590172277 -50 1862;3018323148467 -49 1863;2173226391365 -49 1864;3325806982437 \
    -51 1865;824102103111 -51 1866;923544318051 -51 1867;6287655040215 -51 1868;7563894164971 -50 \
    1869;-12124959381233 -51 1870;-87014762983 -49 1871;16969468834603 -51 1872;6786587643685 -51 \
    1873;8833055712271 -50 1874;-13777931115955 -51 1875;5786602198461 -51 1876;3238147009681 -50 \
    1877;11333658391973 -51 1878;4661183384345 -51 1879;4028152667089 -50 1880;-1265394034573 -49 \
    1881;-689113877259 -49 1882;-9225603722425 -50 1883;7459404856083 -51 1884;-3237347134823 -50 \
    1885;14199740785085 -51 1886;-7250551326159 -51 1887;-787562867697 -51 1888;1532337628027 -50 \
    1889;-150914009125 -48 1890;1789082816377 -51 1891;5537949597687 -50 1892;-10123682699801 -51 \
    1893;1917952931101 -51 1894;2143384904111 -50 1895;-1193340908395 -48 1896;-7143163931917 -50 \
    1897;-17314325457805 -51 1898;-55851517041 -44 1899"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (11 : Fin 376) 139 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (11 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (11 : Fin 376)) 4503599627370496 true 139 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-2708359408455 -49 1900;-79856946\
    44951 -51 1901;-7746760980711 -51 1902;-2777192290775 -50 1903;1382904135033 -50 1904;45811624\
    31997 -49 1905;-6712171148911 -50 1906;-3769640621027 -49 1907;7933993840439 -51 1908;65116625\
    5065 -49 1909;64604444497 -49 1910;3207902298179 -51 1911;-4177226608215 -51 1912;-7694430751\
    1 -44 1913;-19588270020249 -51 1914;5895804639911 -51 1915;430911273497 -48 1916;559205399098\
    5 -50 1917;-5648965578605 -50 1918;-7403869648223 -51 1919;6918818394215 -51 1920;-46019106731\
    29 -50 1921;5442309358195 -51 1922;6862208449403 -51 1923;-448702140015 -49 1924;-152818363242\
    3 -51 1925;17463096033573 -51 1926;-11914736299323 -51 1927;2639165658277 -51 1928;-4868748115\
    151 -51 1929;-335349985121 -50 1930;-5044552826991 -49 1931;-8106846194033 -51 1932;-449272859\
    9621 -51 1933;5016732773901 -51 1934;-8367576538705 -50 1935;9069666412891 -51 1936;4570327556\
    751 -50 1937;2915008588591 -49 1938;-3602081806239 -50 1939;1562250535629 -50 1940;16121563956\
    939 -51 1941;-4338578604523 -51 1942;14182514581777 -51 1943;-396510601745 -48 1944;-365035676\
    7227 -50 1945;1877846252655 -51 1946;-544396901899 -50 1947;-8373341091421 -51 1948;1375856708\
    5177 -50 1949;22118747900591 -51 1950;4371875589013 -50 1951;-17752316854455 -51 1952;-3569977\
    474603 -51 1953;-708714165307 -51 1954;7374420066371 -50 1955;-256324776557 -47 1956;-23980849\
    334087 -51 1957;-2309510356003 -51 1958;-4853351303257 -51 1959;-1947981672261 -51 1960;-14469\
    48077271 -47 1961;-276438176795 -48 1962;7639380988459 -51 1963"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (11 : Fin 376) 203 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (11 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (11 : Fin 376)) 4503599627370496 true 203 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "13428115576963 -51 1964;255570211\
    359 -51 1965;16339189581839 -51 1966;2270609193845 -49 1967;-14500948777411 -51 1968;631354499\
    0171 -51 1969;115184653623 -48 1970;-744025142291 -48 1971;-1733640500415 -49 1972;13354933391\
    9 -50 1973;750577464035 -50 1974;2404713444225 -49 1975;21963220121 -44 1976;-9717414477141 -5\
    1 1977;-2571483958023 -50 1978;-1458527460807 -49 1979;2193504629109 -49 1980;-13025358862573 \
    -51 1981;-10837721525681 -51 1982;-5825889751969 -51 1983;-1728984619251 -51 1984;-11807091470\
    205 -51 1985;-10860972319363 -51 1986;-1431875980709 -50 1987;8877120068645 -51 1988;-93905306\
    82005 -51 1989;849036104223 -48 1990;-1039502070735 -50 1991;3516251912703 -51 1992;6104574655\
    579 -51 1993;-7378047095591 -51 1994;-2985839660039 -49 1995;-1756760067973 -51 1996;262932520\
    2293 -50 1997;-14699246480631 -51 1998;-632506302715 -49 1999;183265254537 -49 2000;1000657494\
    5447 -51 2001;-6734638375797 -51 2002;10201897204217 -51 2003;4683079277865 -51 2004;-49113923\
    23757 -50 2005;3096943287647 -50 2006;331919645635 -51 2007;1216244237403 -49 2008;-1489004447\
    185 -51 2009;5638805155989 -51 2010;101459267411 -51 2011;-7742168464313 -51 2012;40280628780\
    3 -47 2013;5423395887869 -50 2014;-6521277890443 -51 2015;1769346113459 -51 2016;-187084960208\
    1 -51 2017;7009984511621 -50 2018;18032761081021 -51 2019;-522440982607 -49 2020;103257532757\
    9 -50 2021;32165882315 -51 2022;103244436353 -51 2023;1096020910399 -50 2024;6233113542607 -5\
    0 2025;-11868074892035 -51 2026;-544704729411 -51 2027"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (11 : Fin 376) 267 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (11 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (11 : Fin 376)) 4503599627370496 true 267 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "2486319771913 -51 2028;1679397656\
    075 -50 2029;3868755562687 -51 2030;5004374231681 -51 2031;430337488357 -47 2032;-9056697203 -\
    43 2033;-6848814154631 -50 2034;-866611839907 -47 2035;-1233943929075 -49 2036;32887555427639 \
    -51 2037;-8761378523 -50 2038;9832706140955 -51 2039;8627064686459 -51 2040;-8426483548373 -5\
    1 2041;-1259324960875 -47 2042;-1014680937127 -50 2043;-3017344791559 -49 2044;-2749468928781 \
    -50 2045;-9967410675051 -51 2046;2797784121933 -51 2047;-679547560879 -51 2048;-1334732023222\
    5 -51 2049;-2753056923889 -49 2050;303400606177 -49 2051;-6570329952493 -51 2052;-954692708017\
    1 -50 2053;-8780807145045 -50 2054;-14478125643161 -51 2055;-2694321830607 -51 2056;4295405165\
    567 -50 2057;-5498719981755 -51 2058;6902128676271 -51 2059;8412813080795 -51 2060;92474770273\
    29 -51 2061;190116841663 -49 2062;-2116603575013 -50 2063;-5720259816437 -50 2064;-11259788997\
    643 -51 2065;4935295712735 -51 2066;-307061662091 -49 2067;3018642414295 -51 2068;-55167016023\
    75 -50 2069;-873333451531 -50 2070;-449542748173 -50 2071;973530392995 -51 2072"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (11 : Fin 376) 331 45 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (11 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (11 : Fin 376)) 4503599627370496 true 331 45 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-5516701602375 -50 50330703;-30706166\
    2091 -49 50330701;4935295712735 -51 50330700;-11259788997643 -51 50330699;973530392995 -5\
    1 50330697;-449542748173 -50 50330696;-873333451531 -50 50330695;-2116603575013 -50 503306\
    92;190116841663 -49 50330691;9247477027329 -51 50330690;3018642414295 -51 50330663;8412813\
    080795 -51 50330658;-5720259816437 -50 50330626;-2694321830607 -51 50329679;-878080714504\
    5 -50 50329677;-9546927080171 -50 50329676;-6570329952493 -51 50329675;6902128676271 -51 5\
    0329673;-5498719981755 -51 50329672;4295405165567 -50 50329671;303400606177 -49 50329668;-\
    2753056923889 -49 50329667;-13347320232225 -51 50329666;-14478125643161 -51 50329639;-6795\
    47560879 -51 50329634;-3017344791559 -49 50265167;-1014680937127 -50 50265165;-12593249608\
    75 -47 50265164;-8426483548373 -51 50265163;2797784121933 -51 50265161;-9967410675051 -51 \
    50265160;-2749468928781 -50 50265159;9832706140955 -51 50265156;-8761378523 -50 50265155;3\
    2887555427639 -51 50265154;-1233943929075 -49 50265122;8627064686459 -51 50265090;43033748\
    8357 -47 50264143;5004374231681 -51 50264141;3868755562687 -51 50264140;1679397656075 -50 \
    50264139;-866611839907 -47 50264137;-6848814154631 -50 50264136;-9056697203 -43 50264135;2\
    486319771913 -51 50264132;-544704729411 -51 50264131;-11868074892035 -51 50264130;62331135\
    42607 -50 50264098;32165882315 -51 50068591;-522440982607 -49 50068589;7009984511621 -50 5\
    0068588;18032761081021 -51 50068587;1096020910399 -50 50068585;103244436353 -51 50068583;1\
    032575327579 -50 50068582;1769346113459 -51 50068580;5423395887869 -50 50068579;-257148395\
    8023 -50 50068559;21963220121 -44 50068557;2404713444225 -49 50068556;750577464035 -50 500\
    68555;2193504629109 -49 50068553;-1458527460807 -49 50068551;-9717414477141 -51 50068550;-\
    1733640500415 -49 50068548;-12473479028771 -51 50068547;115184653623 -48 50068546;40280628\
    7803 -47 50068515;6313544990171 -51 50068514;-1870849602081 -51 50068483;133549333919 -50 \
    50068482;5638805155989 -51 50067567;1216244237403 -49 50067565;3096943287647 -50 50067564;\
    331919645635 -51 50067563;-7742168464313 -51 50067561;101459267411 -51 50067559;-148900444\
    7185 -51 50067558;-4911392323757 -50 50067556;10201897204217 -51 50067555;16339189581839 -\
    51 50067535;13428115576963 -51 50067533;7639380988459 -51 50067532;-276438176795 -48 50067\
    531;-14500948777411 -51 50067529;2270609193845 -49 50067527;255570211359 -51 50067526;-144\
    6948077271 -47 50067524;683774401401 -49 50067523;-4853351303257 -51 50067522;-67346383757\
    97 -51 50067491;-2309510356003 -51 50067490;-632506302715 -49 50003055;-14699246480631 -5\
    1 50003053;-1756760067973 -51 50003052;2629325202293 -50 50003051;10006574945447 -51 50003\
    049;183265254537 -49 50003047;-7378047095591 -51 50003044;3516251912703 -51 50003043;73744\
    20066371 -50 50003023;-708714165307 -51 50003021;-3569977474603 -51 50003020;-177523168544\
    55 -51 50003019;-23980849334087 -51 50003017;-256324776557 -47 50003015;22118747900591 -5\
    1 50003012;33621708825933 -51 50003011;-8373341091421 -51 50003010;-1039502070735 -50 5000\
    2979;-544396901899 -50 50002978;-2985839660039 -49 50002947;4371875589013 -50 50002946;887\
    7120068645 -51 50002031;-1431875980709 -50 50002029;-11807091470205 -51 50002028;-10860972\
    319363 -51 50002027;849036104223 -48 50002025;-9390530682005 -51 50002023;-1728984619251 -\
    51 50002020;-10837721525681 -51 50002019;-396510601745 -48 50001999;14182514581777 -51 500\
    01997;-4338578604523 -51 50001996;16121563956939 -51 50001995;1877846252655 -51 50001993;-\
    3650356767227 -50 50001991;1562250535629 -50 50001988;-13030053364447 -51 50001987;2915008\
    588591 -49 50001986;-13025358862573 -51 50001955;4570327556751 -50 50001954;-836757653870\
    5 -50 49937487;-4492728599621 -51 49937485;-8106846194033 -51 49937484;-5044552826991 -49 \
    49937483;9069666412891 -51 49937481;5016732773901 -51 49937478;-4868748115151 -51 49937476\
    \x3b2639165658277 -51 49937475;-11914736299323 -51 49937474;17463096033573 -51 49937442;-3\
    35349985121 -50 49937410;-448702140015 -49 49936463;5442309358195 -51 49936461;-4601910673\
    129 -50 49936460;6918818394215 -51 49936459;-1528183632423 -51 49936457;6862208449403 -51 \
    49936454;-7403869648223 -51 49936452;-5648965578605 -50 49936451;5592053990985 -50 4993645\
    0;430911273497 -48 49936418;-19588270020249 -51 49871951;-76944307511 -44 49871949;-417722\
    6608215 -51 49871948;3207902298179 -51 49871947;5895804639911 -51 49871945;651166255065 -4\
    9 49871940;7933993840439 -51 49871939;-3769640621027 -49 49871938;-6712171148911 -50 49871\
    906;64604444497 -49 49871874;1382904135033 -50 49870927;-7746760980711 -51 49870925;-27083\
    59408455 -49 49870924;-17314325457805 -51 49870923;4581162431997 -49 49870921;-11933409083\
    95 -48 49870916;1917952931101 -51 49870915;5537949597687 -50 49870914;-150914009125 -48 49\
    870882;14199740785085 -51 49806415;7459404856083 -51 49806410;-19238770312547 -51 49806408\
    \x3b-10007006835195 -51 49806407;-3237347134823 -50 49806406;4028152667089 -50 49806404;46\
    61183384345 -51 49806403;11333658391973 -51 49806402;707358940535 -50 49806338;88330557122\
    71 -50 49804367;5786602198461 -51 49804364;-13777931115955 -51 49804363;16969468834603 -5\
    1 49804362;-87014762983 -49 49804360;-12124959381233 -51 49804359;6786587643685 -51 498043\
    58;7563894164971 -50 49804357;6287655040215 -51 49804355;923544318051 -51 49804354;8241021\
    03111 -51 49804290;3018323148467 -49 49740879;2320590172277 -50 49740874;4544283834501 -5\
    0 49740872;-4593033772655 -51 49740871;2164186535853 -50 49740868;83877556451 -47 49740867\
    \x3b-453572486927 -50 49740866;3536147377581 -49 49740802;434632720403 -49 49738831;-49068\
    96438877 -51 49738828;-3211437716715 -49 49738827;-297347386701 -51 49738826;-107055535259\
    19 -51 49738824;1908924002627 -51 49738823;-984118195823 -51 49738821;7778389545105 -51 49\
    738819;-7585993274657 -50 49738818;-749299455247 -48 49738754;-5516701602375 -50 49282127;\
    -254716255369 -51 49282121;4036210216389 -51 49282120;-13006455900705 -51 49282119;3018642\
    414295 -51 49282118;-2116603575013 -50 49282116;190116841663 -49 49282115;9247477027329 -5\
    1 49282114;-3027706552079 -51 49282050;-2694321830607 -51 49280079;6902128676271 -51 49280\
    077;-5498719981755 -51 49280076;4295405165567 -50 49280075;-8780807145045 -50 49280073;-95\
    46927080171 -50 49280072;-6570329952493 -51 49280071;-14478125643161 -51 49280070;30340060\
    6177 -49 49280068;-2753056923889 -49 49280067;-13347320232225 -51 49280066;-679547560879 -\
    51 49280002;-3017344791559 -49 49216591;768422247679 -51 49216585;-30116610049051 -51 4921\
    6584;-13925421405935 -51 49216583;9832706140955 -51 49216580;-8761378523 -50 49216579;3288\
    7555427639 -51 49216578;3691288970159 -51 49216514;430337488357 -47 49214543;-86661183990\
    7 -47 49214541;-6848814154631 -50 49214540;-9056697203 -43 49214539;5004374231681 -51 4921\
    4537;3868755562687 -51 49214536;1679397656075 -50 49214535;2486319771913 -51 49214532;-544\
    704729411 -51 49214531;-11868074892035 -51 49214530;6233113542607 -50 49214466;-5486528646\
    269 -50 45612143;-7197198376961 -50 45612139;9564891388405 -51 45612138;-2715438210051 -5\
    0 45612136;11219678883465 -51 45612135;8166287573093 -51 45612134;695727708629 -49 4561213\
    3;12666348378179 -51 45612131;-2548579040015 -49 45612111;1709506823867 -49 45612107;23187\
    94981131 -49 45612106;-94584810161 -46 45612104;1176893239517 -48 45612103;2293360040285 -\
    50 45612102;-2511535991 -44 45612101;-3865552129245 -49 45612099;-218651271513 -49 4561209\
    8;-6855970614349 -50 45612067;5857720444745 -51 45612066;-12942833955497 -51 45612035;1088\
    669944423 -51 45612034;162157119635 -45 45610095;5798884598947 -49 45610091;-1540598666975\
    9 -51 45610090;586238330329 -49 45610088;19754707851861 -51 45610087;-13839754280163 -51 4\
    5610086;-4658106497151 -51 45610085;9933750076759 -51 45610083;274482241845 -50 45610063;-\
    1761726235509 -51 45610059;-3560544759395 -50 45610058;9743021780965 -51 45610056;-1533659\
    0597095 -51 45610055;-923399405339 -49 45610054;2278730681297 -51 45610053;-6777527804307 \
    -50 45610051;2986135004621 -48 45610050;6688017953353 -51 45609987;-8514805419397 -51 4560\
    9986;-959025410949 -49 45546607;-495691987741 -51 45546603;-6268493193309 -51 45546602;203\
    530003951 -47 45546600;-3698044992787 -50 45546599;-4129165786433 -51 45546597;-1590201801\
    471 -49 45546595;-2256121174115 -49 45546575;9242857713319 -50 45546571;-2975291679863 -5\
    1 45546570;-1147424171945 -51 45546568;2760972174123 -51 45546567;-2174682738709 -49 45546\
    565;-10338782367 -48 45546563;12972971439507 -50 45546562;-3262043615727 -50 45546531;1538\
    290645145 -50 45546530;-34258184959 -49 45546499;-7159408680847 -49 45546498;-316571887400\
    7 -49 45544559;1717126193323 -50 45544555;124464433637 -47 45544554;4472202483973 -51 4554\
    4552;-4091619135449 -50 45544551;8986549765689 -51 45544549;10819276012189 -51 45544547;-5\
    684403688913 -51 45544527;-4125031384149 -50 45544523;-5491844293621 -50 45544522;-3634308\
    741961 -50 45544520;-8356259225733 -51 45544519;-13256429577095 -51 45544517;-171267649640\
    9 -50 45544515;-8657185827523 -51 45544514;-2831294372717 -51 45544451;5661528310385 -50 4\
    5544450;32165882315 -51 45087855;1096020910399 -50 45087853;103244436353 -51 45087851;-522\
    440982607 -49 45087849;7009984511621 -50 45087848;18032761081021 -51 45087847;103257532757\
    9 -50 45087846;1769346113459 -51 45087844;5423395887869 -50 45087843;2193504629109 -49 450\
    87791;-2571483958023 -50 45087789;-1458527460807 -49 45087787;2404713444225 -49 45087785;2\
    1963220121 -44 45087784;-9717414477141 -51 45087783;750577464035 -50 45087782;-12473479028\
    771 -51 45087780;-8805411603741 -51 45087779;133549333919 -50 45087778;115184653623 -48 45\
    087777;402806287803 -47 45087747;6313544990171 -51 45087745;-7742168464313 -51 45083791;56\
    38805155989 -51 45083789;101459267411 -51 45083787;3096943287647 -50 45083785;121624423740\
    3 -49 45083784;-1489004447185 -51 45083783;331919645635 -51 45083782;10201897204217 -51 45\
    083780;-4911392323757 -50 45083748;-14500948777411 -51 45083695;16339189581839 -51 4508369\
    3;2270609193845 -49 45083691;7639380988459 -51 45083689;13428115576963 -51 45083688;255570\
    211359 -51 45083687;-276438176795 -48 45083686;683774401401 -49 45083684;-1446948077271 -4\
    7 45083683;-4853351303257 -51 45083681;-6734638375797 -51 45083652;-2309510356003 -51 4508\
    3649;10006574945447 -51 44956815;-4286785278833 -51 44956809;-13966185462483 -51 44956808;\
    2629325202293 -50 44956806;3516251912703 -51 44956804;-19321405735747 -51 44956740;-239808\
    49334087 -51 44956687;-3569977474603 -51 44956685;-708714165307 -51 44956683;737442006637\
    1 -50 44956681;-256324776557 -47 44956680;-17752316854455 -51 44956678;31542704684463 -51 \
    44956676;4371875589013 -50 44956675;22118747900591 -51 44956674;-544396901899 -50 44956673\
    \x3b-8373341091421 -51 44956672;849036104223 -48 44948623;-11807091470205 -51 44948621;-14\
    31875980709 -50 44948619;8877120068645 -51 44948617;-9390530682005 -51 44948616;-108609723\
    19363 -51 44948614;-10837721525681 -51 44948612;-1728984619251 -51 44948548;-1302535886257\
    3 -51 44948516;1877846252655 -51 44948495;-4338578604523 -51 44948493;14182514581777 -51 4\
    4948491;-396510601745 -48 44948489;-3650356767227 -50 44948488;16121563956939 -51 44948486\
    \x3b-13030053364447 -51 44948484;1562250535629 -50 44948482;4570327556751 -50 44948481;291\
    5008588591 -49 44948480;-13467053200635 -51 43514959;-2581877522161 -50 43514954;-63992744\
    69331 -50 43514952;-493305494453 -51 43514951;1701667909465 -49 43514950;13944899119455 -5\
    1 43514949;-387395120759 -50 43514947;212238869847 -45 43514946;2691558621459 -49 43514914\
    \x3b-4984343947699 -50 43514882;883265584557 -50 43512911;984770554245 -50 43512906;642987\
    5253073 -51 43512904;967457491403 -48 43512903;-3950028859107 -49 43512902;30867554133057 \
    -51 43512901;15065347416163 -51 43512899;-8941577458411 -51 43512898;8341116830135 -51 435\
    12834;-6864299052129 -51 43449423;-5330956362303 -50 43449418;-125823409675 -48 43449416;-\
    7945888818299 -51 43449415;3705414286961 -50 43449413;2002743583063 -49 43449411;149465263\
    86221 -50 43449410;6821632246677 -51 43449378;9069666412891 -51 42990639;-8367576538705 -5\
    0 42990637;-8106846194033 -51 42990633;65500521785 -48 42990631;-5044552826991 -49 4299063\
    0;2639165658277 -51 42990628;-5539448085393 -51 42990626;-11914736299323 -51 42990625;1746\
    3096033573 -51 42990593;-448702140015 -49 42974287;-1528183632423 -51 42974285;68622084494\
    03 -51 42974281;-4601910673129 -50 42974280;6918818394215 -51 42974279;5442309358195 -51 4\
    2974278;-5648965578605 -50 42974275;5592053990985 -50 42974274;-7403869648223 -51 42974242\
    \x3b430911273497 -48 42974210;-787562867697 -51 40893487;3474594729463 -50 40893483;745940\
    4856083 -51 40893481;-389467214289 -45 40893479;-689113877259 -49 40893478;4028152667089 -\
    50 40893476;-400392753947 -51 40893474;11333658391973 -51 40893473;3238147009681 -50 40893\
    441;5786602198461 -51 40885295;-13777931115955 -51 40885292;8833055712271 -50 40885291;169\
    69468834603 -51 40885289;6786587643685 -51 40885288;-87014762983 -49 40885287;-12124959381\
    233 -51 40885286;7563894164971 -50 40885284;6287655040215 -51 40885282;923544318051 -51 40\
    885281;824102103111 -51 40885249;3325806982437 -51 40631343;2173226391365 -49 40631340;301\
    8323148467 -49 40631339;2320590172277 -50 40631337;5762760686565 -51 40631335;-13285939338\
    115 -51 40631334;2164186535853 -50 40631332;3323309860089 -51 40631331;83877556451 -47 406\
    31330;-453572486927 -50 40631329;10821279650235 -51 40631297;-4906896438877 -51 40623151;-\
    3211437716715 -49 40623148;434632720403 -49 40623147;-297347386701 -51 40623145;-107055535\
    25919 -51 40623143;1908924002627 -51 40623142;-984118195823 -51 40623140;7778389545105 -5\
    1 40623138;-7585993274657 -50 40623137;-749299455247 -48 40623105;-19588270020249 -51 4050\
    0303;-4177226608215 -51 40500300;3207902298179 -51 40500299;5895804639911 -51 40500297;-76\
    944307511 -44 40500294;64604444497 -49 40500292;7933993840439 -51 40500291;-3769640621027 \
    -49 40500290;-6712171148911 -50 40500258;651166255065 -49 40500226;1382904135033 -50 40483\
    919;-2708359408455 -49 40483916;-17314325457805 -51 40483915;4581162431997 -49 40483913;-7\
    746760980711 -51 40483910;1917952931101 -51 40483907;5537949597687 -50 40483906;-150914009\
    125 -48 40483874;-1193340908395 -48 40483842;-7197198376961 -50 7339084;-5486528646269 -5\
    0 7339083;9564891388405 -51 7339081;8166287573093 -51 7339080;-2715438210051 -50 7339079;1\
    1219678883465 -51 7339078;695727708629 -49 7339076;-6855970614349 -50 7339075;126663483781\
    79 -51 7339074;-209768054037 -47 7339051;2318794981131 -49 7339049;780003077709 -50 733904\
    7;1176893239517 -48 7339046;-2511535991 -44 7339044;-9604488072235 -51 7339042;-2186512715\
    13 -49 7339041;-12942833955497 -51 7339010;1088669944423 -51 7339009;5798884598947 -49 733\
    0892;162157119635 -45 7330891;-15405986669759 -51 7330889;-13839754280163 -51 7330888;5862\
    38330329 -49 7330887;19754707851861 -51 7330886;-4658106497151 -51 7330884;9933750076759 -\
    51 7330882;-1761726235509 -51 7330860;274482241845 -50 7330859;-3560544759395 -50 7330857;\
    -923399405339 -49 7330856;9743021780965 -51 7330855;-15336590597095 -51 7330854;2278730681\
    297 -51 7330852;-6777527804307 -50 7330850;2986135004621 -48 7330849;6688017953353 -51 733\
    0818;-8514805419397 -51 7330817;-3382092590525 -50 7076937;-144905395145 -49 7076935;-3698\
    044992787 -50 7076934;-10653253017887 -51 7076931;-1590201801471 -49 7076930;-297529167986\
    3 -51 7076876;-1147424171945 -51 7076875;9242857713319 -50 7076873;-2256121174115 -49 7076\
    871;2760972174123 -51 7076870;1538290645145 -50 7076868;-2174682738709 -49 7076867;-549357\
    49693 -49 7076866;-7159408680847 -49 7076865;12972971439507 -50 7076864;124464433637 -47 7\
    060556;4472202483973 -51 7060555;1717126193323 -50 7060553;-3165718874007 -49 7060551;-409\
    1619135449 -50 7060550;8986549765689 -51 7060547;10819276012189 -51 7060546;-283129437271\
    7 -51 7060514;-5491844293621 -50 7060492;-3634308741961 -50 7060491;-4125031384149 -50 706\
    0489;-5684403688913 -51 7060487;-8356259225733 -51 7060486;-13256429577095 -51 7060483;-17\
    12676496409 -50 7060482;5661528310385 -50 7060481;-8657185827523 -51 7060480;-134670532006\
    35 -51 3144747;821458296769 -50 3144744;-6399274469331 -50 3144743;-493305494453 -51 31447\
    42;24711133605291 -51 3144739;-387395120759 -50 3144738;212238869847 -45 3144737;-49843439\
    47699 -50 3144705;883265584557 -50 3128363;-3950028859107 -49 3128361;984770554245 -50 312\
    8360;6429875253073 -51 3128359;967457491403 -48 3128358;30867554133057 -51 3128355;1506534\
    7416163 -51 3128354;-8941577458411 -51 3128353;8341116830135 -51 3128321;-6864299052129 -5\
    1 2620459;-5330956362303 -50 2620456;-125823409675 -48 2620455;-7945888818299 -51 2620454;\
    6821632246677 -51 2620452;3705414286961 -50 2620451;2002743583063 -49 2620450;149465263862\
    21 -50 2620449;246608067501 -50 27023244970196992;2661723177909 -51 27023244970168320;2053\
    69285643 -50 27023244970164736;-3546510039357 -51 27023244970164288;-2777192290775 -50 270\
    23244970164232;-6074462849019 -50 27023244966002688;163198404217 -47 27023244965974016;152\
    83500490557 -51 27023244965970432;-7499886019003 -51 27023244965969984;-7985694644951 -51 \
    27023244965969928;931414044423 -47 27023244963905536;-2581099160889 -50 27023244963876864;\
    2623984263023 -51 27023244963873280;-1068591665401 -49 27023244963872832;-55851517041 -44 \
    27023244963872776;-141411879503 -48 27023244961808384;1277313459315 -48 27023244961779712;\
    6091213385207 -50 27023244961776128;-3231673745943 -50 27023244961775680;-7143163931917 -5\
    0 27023244961775624;-6267324595287 -51 27023244957614080;1706116411257 -49 270232449575854\
    08;-10813477414453 -51 27023244957581824;1857222904105 -50 27023244957581376;214338490411\
    1 -50 27023244957581320;-261217014151 -51 27023244955516928;-3654191062349 -50 27023244955\
    488256;14249072952483 -50 27023244955484224;-10123682699801 -51 27023244955484168;55224545\
    27927 -51 27023244953391104;-1540690238715 -48 27023244953387520;17478467122065 -51 270232\
    44953387072;1789082816377 -51 27023244953387016;-9033714659731 -51 27023244886282240;-3276\
    869548735 -51 27023244886278656;-7077037996375 -51 27023244886278208;1532337628027 -50 270\
    23244886278152"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 11 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ)
    orbit (11 : Fin 376) 11 365 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (11 : Fin 376)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (11 : Fin 376) 11 64 301 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (11 : Fin
      376) 75 64 237 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (11 : Fin
      376) 139 64 173 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (11 : Fin
      376) 203 64 109 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (11 : Fin
      376) 267 64 45 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq, part320_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 11 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 11 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows011Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows012Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 12 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "17747788472325 -50 1349;-36863839\
    15387 -50 1350;-1942758346409 -51 1353;-4947181954911 -51 1354;5497247560943 -51 1355;13809006\
    538687 -51 1358;-4146427549667 -50 1359;5400042008379 -51 1356;-7331180791471 -51 1357;-157348\
    44258443 -51 1360;3170615555717 -50 1361;-1109106357223 -49 1362;-637570267385 -49 1363;-23574\
    00907453 -51 906;-2018978527623 -51 1136;415769330451 -48 1366;-3492919214557 -51 1367;-769526\
    7825081 -50 1364;-683229455 -43 1365;-11990897684737 -51 1368;597225717567 -51 1369;1987782680\
    749 -48 1372;4276115991089 -51 1373;-9997198366219 -51 1370;983462090515 -51 1371;-37135568102\
    3 -51 1374;-173549310733 -46 1375;-6051846263083 -51 1376;652756400437 -50 1377;3244026879283 \
    -51 1378;-1534511162271 -49 1379;-8931776589193 -51 1381;653817324049 -46 1380;225904921119 -5\
    0 1382;1849489466891 -48 1383;-4920981267711 -50 1385;-6441316502087 -50 1384;-9371298135825 -\
    51 1386;-111887164695 -45 1387;-931535087805 -51 1388;-3831909602229 -50 1437;5294246293385 -5\
    0 1438;-9602334051791 -51 1441;6609078657829 -50 1442;1821214688795 -48 1439;1903544883217 -5\
    0 1440;-2295201086019 -49 1443;-2719461118219 -51 1444;-1600502568695 -50 1447;5345413924629 -\
    50 1448;6047150077037 -51 1445;-12115151064781 -51 1446;2232064269795 -51 1449;3271569025543 -\
    51 1450;2514791543965 -51 1451;-4054484878005 -50 1452;16032213107739 -51 1453;-5169393870859 \
    -51 1454;11850757286235 -51 1456;10174015591691 -51 1455;-7337347119333 -51 1457;-86957973491\
    5 -48 1458;7958792575625 -51 1460;-1193891509863 -49 1459"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (12 : Fin 376) 12 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (12 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (12 : Fin 376)) 4503599627370496 true 12 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "7189253193329 -51 1461;2957584398\
    457 -51 1462;-5748405057485 -51 1463;-1733560227271 -49 1464;-7420003141237 -51 1466;-22589821\
    1137 -45 1465;-340758329563 -46 1467;-10405889375733 -51 1469;-6318265336241 -50 1468;-3373103\
    659115 -51 1470;528356146063 -51 1471;246030583463 -48 1472;16218264102411 -51 1473;8503041980\
    949 -51 1474;2975017937755 -51 1476;-585013056187 -49 1475;-5591845085801 -51 1477;-4614589008\
    229 -51 1478;-114749576385 -48 1480;-8148922377415 -51 1479;-5509339694395 -50 1481;-358121728\
    6105 -50 1482;-20579836629239 -51 1483;9852561806883 -51 1484;345682094471 -51 1389;6846524010\
    853 -51 1390;14671210850547 -51 1393;3132549239865 -50 1394;439158621531 -50 1391;-33718924917\
    77 -50 1392;76441418807 -50 1395;994763850571 -49 1396;-20858333694669 -51 1399;-370963841222\
    9 -50 1400;36200433270699 -51 1397;-30991084253077 -51 1398;-21449924957391 -51 1401;436673099\
    0535 -51 1402;2245649420301 -49 1403;-5510784681775 -50 1404;-623274163087 -48 1405;7234726592\
    55 -46 1406;6277734880401 -50 1408;-823445035615 -47 1407;-3834385234985 -50 1409;359144610157\
    1 -51 1410;11527369458163 -51 1412;15459592729963 -51 1411;5081666618561 -51 1413;449554510975\
    9 -51 1414;-3230436674857 -51 1415;-2971738470549 -51 1416;-2146130178529 -48 1418;48978547957\
    65 -50 1417;602805275561 -48 1419;-4063645569635 -49 1421;-3984979768007 -51 1420;454469394164\
    7 -51 1422;1907533592955 -51 1423;22793428566105 -51 1424;3417856770659 -51 1425;1519721779100\
    5 -51 1426;1142630111343 -49 1428;6809737284199 -50 1427"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (12 : Fin 376) 76 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (12 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (12 : Fin 376)) 4503599627370496 true 76 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-993651223639 -49 1429;9605785024\
    971 -51 1430;-6786898809783 -50 1432;8522330279813 -50 1431;1459534431921 -49 1433;-3127033038\
    863 -48 1434;-3066371337169 -51 1435;-23184656455663 -51 1436;3504031213501 -51 1485;530823932\
    4079 -50 1487;-18546469796439 -51 1486;-344912333341 -46 1488;2223462411421 -51 1490;-23404922\
    81289 -48 1489;18516118999201 -51 1491;65392710205 -49 1492;15397086855861 -51 1494;4386973254\
    843 -51 1493;9412313596701 -50 1495;-11867148741247 -51 1497;-10365306467645 -50 1496;16601858\
    8193 -51 1498;112798461723 -50 1499;5769474480439 -50 1501;2223576070811 -49 1500;187805471251\
    3 -48 1502;4422163847643 -51 1503;-4481011962721 -50 1505;-11144964905187 -51 1504;-2348405067\
    197 -51 1506;-5055703766749 -51 1508;4739484025841 -49 1507;-1085844540367 -48 1509;1703190849\
    9049 -51 1511;-4598725035823 -51 1510;4527705635 -47 1512;-3367988076371 -51 1513;98731485707\
    7 -50 1514;-5009034656509 -51 1516;8307827699183 -51 1515;9115267455255 -51 1517;-113908035158\
    75 -51 1519;-11084812485729 -51 1518;-1359474237247 -50 1520;-3527565832453 -51 1521;539094432\
    9339 -50 1523;4373599406715 -49 1522;8770008090489 -51 1524;-9159340001275 -50 1525;-389933243\
    773 -50 1526;116291589767 -50 1528;-635363569837 -48 1527;3734602727481 -51 1529;-204636431053\
    53 -51 1530;-1657340968845 -50 1533;8521946401267 -51 1534;4243950433935 -50 1531;-35338241253\
    5 -49 1532;3314394305621 -49 1535;6851880074773 -51 1536;-401414327739 -47 1539;-817098744793\
    1 -51 1540;12018601833559 -51 1537;33491778760087 -51 1538"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (12 : Fin 376) 140 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (12 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (12 : Fin 376)) 4503599627370496 true 140 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "1364242814765 -49 1541;-100904069\
    12219 -50 1542;-3001322452305 -51 1543;10731083224993 -50 1544;-4563325910605 -51 1545;8340354\
    8517 -51 1546;-4061951217173 -51 1548;-5033092644935 -51 1547;-8072839801921 -51 1549;16800686\
    007 -47 1550;2452479062815 -50 1552;139401927057 -46 1551;2202146078595 -49 1553;1314550492968\
    9 -51 1554;757951594827 -50 1555;1050358982365 -50 1556;-22629212746069 -51 1558;-93946460784\
    1 -48 1557;4060768106049 -50 1559;741819529159 -50 1561;4742559408031 -51 1560;-8736804998735 \
    -51 1562;-3642683325175 -50 1563;14504396619513 -51 1564;-235296590077 -48 1565;-1663308747385\
    3 -51 1566;13870299090367 -51 1568;1539655311339 -48 1567;-312220749147 -48 1569;-876699510123\
    1 -51 1570;-6166063779387 -49 1572;-3744744551747 -51 1571;3333067089505 -50 1573;145915682524\
    43 -51 1574;-5054963115 -43 1575;5808958717255 -50 1576;-379438267963 -47 1621;-1563848720101\
    3 -51 1623;8416442543799 -51 1622;-1621198441585 -50 1624;678706773349 -49 1626;-665081970724\
    5 -49 1625;2111239587725 -49 1627;2942255074273 -51 1628;-1271131889813 -51 1629;400133472932\
    3 -50 1630;-7092928128237 -51 1631;-8284010380189 -50 1633;232953083585 -47 1632;-677736613779\
    1 -51 1634;-13100160065117 -51 1635;5611946632269 -51 1637;6981265000995 -51 1636;-6766987872\
    1 -48 1638;575132752297 -51 1639;2724951078953 -49 1640;73699464235 -51 1641;965533062889 -49 \
    1642;9159538490257 -50 1644;1977959661561 -50 1643;4086060239281 -51 1645;7341658154579 -50 16\
    47;-4584321489701 -50 1646;-673313815915 -48 1648"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (12 : Fin 376) 204 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (12 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (12 : Fin 376)) 4503599627370496 true 204 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-6448687858183 -51 1649;250107669\
    6877 -48 1650;10576249858049 -51 1651;-8555889013015 -51 1652;-10130137835193 -51 1653;-541841\
    0252169 -50 1655;-50905911831 -45 1654;-11995110082979 -51 1656;-2111348529135 -51 1657;-24540\
    392796969 -51 1659;1650438218677 -47 1658;-72327799755 -45 1660;-704437644855 -51 1661;1605113\
    4217285 -51 1662;1031213376379 -50 1663;7504024157945 -51 1664;-5768548956251 -49 1577;-893860\
    6708433 -51 1579;4692468345267 -50 1578;-13517852772293 -51 1580;-5067457195113 -50 1582;-1004\
    219243749 -50 1581;-2134709326657 -51 1583;-5307142916705 -51 1584;-6772087332369 -51 1585;-91\
    92483948547 -51 1586;-437396040863 -47 1587;3112764667621 -49 1589;6575990568269 -51 1588;1316\
    4310467023 -51 1590;-9289438371485 -51 1591;-788440009565 -50 1593;-18474558360341 -51 1592;70\
    36527719159 -51 1594;-1810381525737 -49 1595;-10280875229795 -51 1596;1756929234649 -48 1597;-\
    1324759149635 -50 1598;2310396842373 -51 1600;-1236228189289 -49 1599;2654548453085 -49 1601;-\
    13470634199863 -51 1603;-2462736206221 -51 1602;-36736484097 -51 1604;-5376750410057 -50 1605;\
    2455357382053 -49 1606;688522675687 -47 1607;14351564116497 -51 1608;-7677843665571 -50 1609;5\
    73651264639 -48 1611;3898574613361 -49 1610;-727787560679 -48 1612;-1797122974531 -49 1613;198\
    11676630299 -51 1615;10414930556739 -51 1614;-4673737617079 -49 1616;6976065272033 -50 1617;-1\
    067597518759 -48 1618;-1563198266047 -49 1619;-301269269227 -49 1620;753755768307 -50 1665;-24\
    893586544265 -51 1667;-6501492357023 -50 1666;3498968312941 -51 1668"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (12 : Fin 376) 268 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (12 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (12 : Fin 376)) 4503599627370496 true 268 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "-2062392681207 -48 1670;750064024\
    121 -50 1669;-2396320972121 -51 1671;12846188619445 -51 1672;-10201929875601 -50 1674;11952256\
    958693 -51 1673;-28136592966031 -51 1675;13931061519351 -51 1676;2263976269471 -51 1678;147812\
    5443885 -50 1677;-3265028377421 -50 1679;1035704492101 -50 1680;657826933935 -50 1682;20795144\
    45357 -49 1681;16749776601351 -51 1683;4336542569705 -51 1684;18904042806481 -51 1686;-4254766\
    804621 -50 1685;-56202141385 -46 1687;-17475537338453 -51 1688;427542417683 -48 1690;603543531\
    349 -50 1689;-6848410895551 -51 1691;2113728564133 -51 1693;1794341632825 -50 1692;-1464641607\
    8887 -51 1694;-85288103249 -43 1695;-3236810215521 -51 1696;14316701547265 -51 1698;4737855169\
    315 -51 1697;10681801926389 -51 1699;9378977096489 -51 1700;-6761317844633 -50 1702;-111009134\
    5 -41 1701;-3335239301397 -51 1703;4605249047337 -50 1704;4985070478123 -50 1706;224460083589\
    5 -49 1705;-7360236385607 -50 1707;-2509233069577 -51 1708;1517893191625 -51 1709;43572661565\
    5 -50 1711;7787630227629 -51 1710;-3082707018711 -49 1712"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (12 : Fin 376) 332 44 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (12 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (12 : Fin 376)) 4503599627370496 true 332 44 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1517893191625 -51 27039187962200064;-\
    13525650423029 -50 27039187953811456;2710398546889 -49 27039187951685632;16766033571209 -5\
    1 27039187949588480;-3335239301397 -51 27039187945422848;-6761317844633 -50 27039187943325\
    696;-1110091345 -41 27039187941228544;-2509233069577 -51 27039187821658624;18589475191163 \
    -51 27039187807010816;-3236810215521 -51 27039119511130112;10681801926389 -51 270391195090\
    32960;14316701547265 -51 27039119506932224;4737855169315 -51 27039119504835072;-6848410895\
    551 -51 27039119502741504;427542417683 -48 27039119500644352;603543531349 -50 270391194985\
    47200;-14646416078887 -51 27039119364329472;4336542569705 -51 27039119242723328;1495130807\
    7031 -51 27039119234334720;20219696674351 -51 27039119232237568;2113728564133 -51 27039119\
    232208896;-95737913907 -50 27039119230140416;1794341632825 -50 27039119230111744;-32650283\
    77421 -50 27039119225946112;2263976269471 -51 27039119223848960;1478125443885 -50 27039119\
    221751808;-85288103249 -43 27039119102181888;-17475537338453 -51 27039119095894016;1600247\
    0503553 -51 27039119087534080;-28136592966031 -51 27039114945626176;-2396320972121 -51 270\
    39114939367424;-10201929875601 -50 27039114939334720;-2062392681207 -48 27039114937237512;\
    3498968312941 -51 27039114930978816;11952256958693 -51 27039114930946112;-24893586544265 -\
    51 27039114928881664;750064024121 -50 27039114928848904;-6501492357023 -50 270391149267518\
    08;753755768307 -50 27039114792566784;12846188619445 -51 27039114792534080;16051134217285 \
    -51 27036989006053376;7504024157945 -51 27036989003956224;1031213376379 -50 27036988999761\
    920;-72327799755 -45 27036988997636096;1650438218677 -47 27036988995538944;-1199511008297\
    9 -51 27036988989276160;-50905911831 -45 27036988987179008;-301269269227 -49 2703698887183\
    5648;-1067597518759 -48 27036988869738496;-1563198266047 -49 27036988865544192;19811676630\
    299 -51 27036988863447040;-24540392796969 -51 27036988863418368;-4673737617079 -49 2703698\
    8861349888;-704437644855 -51 27036988861321216;6976065272033 -50 27036988859224064;1041493\
    0556739 -51 27036988857126912;-3123805193613 -50 27036988855058432;-7933649014567 -51 2703\
    6988852961280;-1797122974531 -49 27036988850864128;3898574613361 -49 27036988848766976;-10\
    130137835193 -51 27036988785852416;-7677843665571 -50 27036988781658112;-8555889013015 -5\
    1 27036851902615552;2501076696877 -48 27036851900514816;1977959661561 -50 2703685189422694\
    4;10576249858049 -51 27036851833405952;4086060239281 -51 27036851827118080;14351564116497 \
    -51 27036851701285376;20629473822887 -51 27036851692900352;2455357382053 -49 2703685169289\
    6768;2654548453085 -49 27036851690803200;688522675687 -47 27036851690799616;-123622818928\
    9 -49 27036851686605312;73699464235 -51 27036851634208768;1889099438323 -49 27036851625820\
    160;-4584321489701 -50 27036851625791488;2589611321511 -49 27036851623723008;561194663226\
    9 -51 27036851619528704;-13470634199863 -51 27036851619496448;232953083585 -47 27036851617\
    431552;-673313815915 -48 27036851497861632;-6448687858183 -51 27036851491573760;-537675041\
    0057 -50 27036851485282304;-36736484097 -51 27036851485278720;-4969381550727 -49 270368514\
    83213824;1756929234649 -48 27036851365773312;-788440009565 -50 27036851363676160;734165815\
    4579 -50 27036851363643904;7036527719159 -51 27036851359481856;-1810381525737 -49 27036851\
    357384704;965533062889 -49 27036851357356032;-10280875229795 -51 27036851355287552;-184745\
    58360341 -51 27036851351093248;-1324759149635 -50 27036851351064576;-2462736206221 -51 270\
    36851351060992;-11209890218131 -51 27036851348996096;-9289438371485 -51 27036851346898944;\
    13164310467023 -51 27036851344801792;-437396040863 -47 27036851342704640;6575990568269 -5\
    1 27036851340607488;5808958717255 -50 27035889360207872;-5054963115 -43 27035889358110720;\
    -6166063779387 -49 27035889351790592;21257702431453 -51 27035889347596288;-3744744551747 -\
    51 27035889345499136;13870299090367 -51 27035889343430656;-11264761094407 -51 270358893392\
    36352;1539655311339 -48 27035889337139200;-16633087473853 -51 27035889270030336;1162915897\
    67 -50 27034789848580096;-2931387523121 -50 27034789842288640;8770008090489 -51 2703478984\
    0191488;-29440591187 -43 27034789835968512;4373599406715 -49 27034789833871360;-1359474237\
    247 -50 27034789831802880;-1864796168541 -48 27034789827608576;-11084812485729 -51 2703478\
    9825511424;9115267455255 -51 27034789758402560;-5009034656509 -51 27034515239079936;830782\
    7699183 -51 27034515234885632;987314857077 -50 27034515232788480;-1085844540367 -48 270345\
    15230691328;-5055703766749 -51 27034515226497024;4739484025841 -49 27034515224399872;45277\
    05635 -47 27034515157291008;-3367988076371 -51 27034515090182144;-4481011962721 -50 270345\
    14970673152;-11144964905187 -51 27034514966478848;4422163847643 -51 27034514964381696;1878\
    054712513 -48 27034514962284544;5769474480439 -50 27034514958090240;17031908499049 -51 270\
    34514958061568;2223576070811 -49 27034514955993088;-4598725035823 -51 27034514955964416;16\
    6018588193 -51 27034514953895936;112798461723 -50 27034514951798784;-11867148741247 -51 27\
    034514949701632;-10365306467645 -50 27034514947604480;-2348405067197 -51 27034514888855552\
    \x3b9412313596701 -50 27034514880495616;-6650819707245 -49 27034513427136576;841644254379\
    9 -51 27034513422942720;-379438267963 -47 27034513355833856;4001334729323 -50 270345132887\
    24992;2111239587725 -49 27034513091592256;-1621198441585 -50 27034513087398400;-1271131889\
    813 -51 27034513020289536;2942255074273 -51 27034512953180672;-5067457195113 -50 270345128\
    23157248;678706773349 -49 27034512823156800;-12288546954723 -50 27034512818962944;-5768548\
    956251 -49 27034512816865792;-9192483948547 -51 27034512814768640;-2134709326657 -51 27034\
    512810574336;-13517852772293 -51 27034512808477184;-6772087332369 -51 27034512806380032;-5\
    307142916705 -51 27034512804282880;-1004219243749 -50 27034512802185280;4692468345267 -50 \
    27034512800088576;18516118999201 -51 27034497782415360;15397086855861 -51 2703449778238310\
    4;2223462411421 -51 27034497778188352;-344912333341 -46 27034497774026752;4386973254843 -5\
    1 27034497773994496;5308239324079 -50 27034497769832448;-2340492281289 -48 270344977697997\
    44;-18546469796439 -51 27034497767703040;3504031213501 -51 27034497700626432;65392710205 -\
    49 27034497700594176;14504396619513 -51 27034378068558336;-22629212746069 -51 270343780643\
    64032;-939464607841 -48 27034378062266880;-235296590077 -48 27034377995158016;406076810604\
    9 -50 27034377793831424;-3642683325175 -50 27034377726722560;13145504929689 -51 2703437759\
    8828544;2452479062815 -50 27034377594634240;741819529159 -50 27034377594601984;13940192705\
    7 -46 27034377592537088;4742559408031 -51 27034377592504832;757951594827 -50 2703437759043\
    9936;2202146078595 -49 27034377584148480;16800686007 -47 27034377582051328;-4061951217173 \
    -51 27034377579954176;-5033092644935 -51 27034377577857024;1050358982365 -50 2703437752539\
    5968;83403548517 -51 27034377510748160;-8736804998735 -51 27034377458287104;-807283980192\
    1 -51 27034377443639296;10731083224993 -50 27034214658478080;-8170987447931 -51 2703421465\
    4280192;33491778760087 -51 27034214652183040;8521946401267 -51 27034214647992320;-35338241\
    2535 -49 27034214645895168;-20463643105353 -51 27034214578786304;-4563325910605 -51 270342\
    14511677440;-10090406912219 -50 27034214249529856;6851880074773 -51 27034214243241984;9852\
    561806883 -51 27025993818472448;-20579836629239 -51 27025993816375296;-5509339694395 -50 2\
    7025993814278144;-3581217286105 -50 27025993812152320;-8148922377415 -51 27025993810055168\
    \x3b-5591845085801 -51 27025993805889536;-4614589008229 -51 27025993803792384;-58501305618\
    7 -49 27025993801695232;-410172309263 -45 27025993749266432;1459534431921 -49 270259937471\
    69280;-19295030965235 -50 27025993742974976;-114749576385 -48 27025993742946304;8522330279\
    813 -50 27025993740849152;-993651223639 -49 27025993738780672;8575661704049 -50 2702599373\
    4586368;6809737284199 -50 27025993732489216;8503041980949 -51 27025993667477504;1519721779\
    1005 -51 27025993665380352;16218264102411 -51 27025719208972288;246030583463 -48 270257192\
    06871552;-340758329563 -46 27025719204777984;-225898211137 -45 27025719200583680;602805275\
    561 -48 27025719137669120;3417856770659 -51 27025719137665536;-24589044569469 -51 27025719\
    133474816;22793428566105 -51 27025719133471232;4897854795765 -50 27025719131374080;-337310\
    3659115 -51 27025719005544960;528356146063 -51 27025718999257088;1907533592955 -51 2702571\
    8997159936;4544693941647 -51 27025718997156352;360212033961 -49 27025718936371200;-1817981\
    640995 -51 27025718932176896;-6318265336241 -50 27025718932148224;7958792575625 -51 270257\
    18930079744;-4063645569635 -49 27025718930047488;-14293984998653 -51 27025718925885440;101\
    74015591691 -51 27025718923788288;5081666618561 -51 27025718806347776;11527369458163 -51 2\
    7025718804250624;-10405889375733 -51 27025718804218368;-3230436674857 -51 2702571880215347\
    2;4495545109759 -51 27025718797959168;-1733560227271 -49 27025718797930496;15459592729963 \
    -51 27025718795862016;-2971738470549 -51 27025718795833344;-3984979768007 -51 270257187958\
    29760;3591446101571 -51 27025718793764864;-3834385234985 -50 27025718791667712;96184165880\
    89 -50 27025718789570560;723472659255 -46 27025718787473408;-823445035615 -47 270257187853\
    76256;3271569025543 -51 27025427151196160;-12115151064781 -51 27025427149095424;-271946111\
    8219 -51 27025427144904704;1903544883217 -50 27025427142807552;5294246293385 -50 270254270\
    75698688;16032213107739 -51 27025427008589824;-4054484878005 -50 27025426874372096;4366730\
    990535 -51 27025426748542976;-3709638412229 -50 27025426746445824;5345413924629 -50 270254\
    26746442240;994763850571 -49 27025426742251520;4870813948847 -49 27025426740154368;6846524\
    010853 -51 27025426738057216;-623274163087 -48 27025426735960064;-5510784681775 -50 270254\
    26731765760;-30991084253077 -51 27025426729665024;-3371892491777 -50 27025426727571456;-93\
    1535087805 -51 27023794726010880;-16532076676305 -51 27023794721816576;-4920981267711 -50 \
    27023794719690752;-6441316502087 -50 27023794717593600;7623862788683 -50 27023794713427968\
    \x3b-8931776589193 -51 27023794711330816;653817324049 -46 27023794709233664;-153451116227\
    1 -49 27023794642124800;3244026879283 -51 27023245238603776;597225717567 -51 2702324523440\
    9472;-3492919214557 -51 27023245232312320;-683229455 -43 27023245230215168;-6051846263083 \
    -51 27023245163106304;-173549310733 -46 27023245095997440;-637570267385 -49 27023244970196\
    992;3170615555717 -50 27023244966002688;-4146427549667 -50 27023244963905536;427611599108\
    9 -51 27023244963876864;-7331180791471 -51 27023244961808384;983462090515 -51 270232449617\
    79712;5497247560943 -51 27023244959711232;-4947181954911 -51 27023244957614080;-3686383915\
    387 -50 27023244953419776;-2018978527623 -51 27023244894670848;-1109106357223 -49 22518545\
    826979840;652756400437 -50 22518545826976256;2245649420301 -49 22518545826975808;251479154\
    3965 -51 22518545826975752;-3001322452305 -51 22518545826975745;-15734844258443 -51 225185\
    45824882688;-371355681023 -51 22518545824879104;-21449924957391 -51 22518545824878656;2232\
    064269795 -51 22518545824878600;1364242814765 -49 22518545824878593;1987782680749 -48 2251\
    8545822781952;13809006538687 -51 22518545822778368;-1600502568695 -50 22518545822777920;-2\
    0858333694669 -51 22518545822777864;-401414327739 -47 22518545822777857;-9997198366219 -5\
    1 22518545820684800;5400042008379 -51 22518545820681216;36200433270699 -51 225185458206807\
    68;6047150077037 -51 22518545820680712;12018601833559 -51 22518545820680705;-194275834640\
    9 -51 22518545818591232;-11990897684737 -51 22518545818587648;76441418807 -50 225185458185\
    87200;-2295201086019 -49 22518545818587144;3314394305621 -49 22518545818587137;41576933045\
    1 -48 22518545816490496;1267219199689 -49 22518545816489992;-1657340968845 -50 22518545816\
    489985;17747788472325 -50 22518545814396928;-7695267825081 -50 22518545814393344;439158621\
    531 -50 22518545814392896;1821214688795 -48 22518545814392840;4243950433935 -50 2251854581\
    4392833;-2357400907453 -51 22518545747284480;345682094471 -51 22518545747284032;-383190960\
    2229 -50 22518545747283976;3734602727481 -51 22518545747283969"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 12 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ)
    orbit (12 : Fin 376) 12 364 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (12 : Fin 376)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (12 : Fin 376) 12 64 300 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (12 : Fin
      376) 76 64 236 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (12 : Fin
      376) 140 64 172 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (12 : Fin
      376) 204 64 108 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (12 : Fin
      376) 268 64 44 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq, part320_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 12 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 12 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows012Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows013Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 13 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "12994492775665 -51 1713;17384\
    55991047 -50 1715;2756198669625 -50 1716;-7391570561965 -51 1717;-7381381831721 -51 1720;3\
    712091441561 -51 1721;-10329324793385 -51 1718;1195797143063 -50 1719;-2048624491965 -50 1\
    722;-9527253717541 -51 1723;878535990765 -51 1724;-2710506389283 -50 1725;-4835623073983 -\
    50 907;-738714699939 -51 1137;-7118186583521 -51 1728;-13634184331579 -51 1729;37403838425\
    89 -50 1726;3393559960227 -51 1727;522189105617 -49 1730;7931482215259 -50 1731;-249951681\
    47 -50 1373;-2019783638535 -49 1733;4673198143009 -51 1371;2920545323591 -50 1732;15267681\
    71347 -50 1734;8470410669985 -51 1735;-406945134681 -49 1736;-2161581180853 -50 1737;-1273\
    176101765 -49 1738;-2184357066397 -51 1739;-5050260109555 -51 1741;-2283193297487 -50 1740\
    \x3b3753648431397 -51 1742;164180434461 -49 1743;-1203586716333 -49 1745;1772132532693 -5\
    0 1744;412076216991 -47 1746;17842511949 -43 1747;8248328409939 -51 1748;-8045588362439 -5\
    1 1797;-172483273599 -48 1798;3236735749699 -50 1801;-7610593593087 -51 1802;-947508310377\
    7 -51 1799;-6366968756365 -51 1800;-249249979801 -48 1803;-12204865551 -48 1804;-666148286\
    99 -51 1807;-426804605359 -48 1808;-6757911005147 -51 1805;8718679253 -51 1806;99674576175\
    71 -51 1809;-2200179512459 -51 1810;-755172867435 -51 1811;800755612521 -48 1812;-10474073\
    418029 -51 1813;-8401548934097 -50 1814;618644190997 -48 1816;-616378837927 -48 1815;-5814\
    63457039 -48 1817;-303828367935 -49 1818;-2208550355889 -51 1820;3479387809545 -51 1819;-8\
    525771612353 -51 1821"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (13 : Fin 376) 13 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (13 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (13 : Fin 376)) 4503599627370496 true 13 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "5858032584399 -51 1822;5096074398\
    633 -51 1823;-8343430890217 -51 1824;1364932421863 -50 1826;-650007414439 -47 1825;23281025376\
    3 -46 1827;1896165319 -42 1829;3228507888693 -50 1828;-1395013531399 -49 1830;1465390087437 -5\
    1 1831;281678646239 -49 1832;276042227165 -51 1833;-7244524214935 -51 1834;-251041566475 -49 1\
    836;-8172458250805 -51 1835;-2401636013537 -49 1837;5292909886161 -50 1838;1953607890757 -51 1\
    840;-2296044076441 -49 1839;84245960547 -48 1841;-980198632449 -50 1842;-5126587912787 -50 184\
    3;-10818887098109 -51 1844;-4075690016113 -49 1749;-2468373025631 -51 1750;-1304039120641 -51 \
    1753;-1745101256635 -51 1754;5124756249865 -50 1751;542933383777 -51 1752;1463065363973 -50 17\
    55;-2653373496505 -51 1756;6383693914391 -51 1759;80120595593 -48 1760;-353807592035 -46 1757;\
    12524913093435 -51 1758;2696162868571 -50 1761;927334358413 -51 1762;7495601671091 -51 1763;54\
    09182386111 -51 1764;649674063055 -48 1765;4372120523785 -51 1766;-5588975003281 -50 1768;3764\
    545935569 -51 1767;-2886863650895 -50 1769;-856822270077 -51 1770;-7434240329029 -51 1772;-472\
    9288338443 -50 1771;-1789270887665 -51 1773;3287496239821 -51 1774;-1944142434861 -51 1775;-10\
    255478100177 -50 1776;29505101909 -49 1778;1626537402837 -50 1777;-1612109335567 -48 1779;-520\
    8567815015 -51 1781;8430639885027 -51 1780;4037968240063 -50 1782;-2553723772509 -51 1783;-988\
    1351790515 -51 1784;8652642871797 -51 1785;-8253787692269 -50 1786;3150337775253 -51 1788;1805\
    533944623 -50 1787;-492890435753 -51 1789"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (13 : Fin 376) 77 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (13 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (13 : Fin 376)) 4503599627370496 true 77 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "2571844412801 -51 1790;-875986150\
    2491 -51 1792;-1138057606943 -49 1791;3053782826147 -50 1793;14775171328799 -51 1794;518238855\
    803 -47 1795;-418693592719 -49 1796;-10511943556433 -51 1845;-3517716728293 -51 1847;-28714563\
    3727 -49 1846;1198219691455 -50 1848;3561338756065 -51 1850;-1050652086419 -51 1849;1760788124\
    623 -51 1851;2656065375825 -51 1852;-4113118128669 -51 1854;8582798459405 -51 1853;-5933568472\
    67 -51 1855;1746189325235 -50 1857;-950116753823 -50 1856;-792931976637 -51 1858;98297128377 -\
    49 1859;-1011478606965 -49 1861;4434823589041 -51 1860;10998584629727 -51 1862;1755418191937 -\
    50 1863;-392996042803 -48 1865;646845089183 -49 1864;4643053836621 -51 1866;2905991511835 -51 \
    1868;5499504754543 -51 1867;398517422695 -51 1869;-8828088852583 -51 1871;-685495340217 -50 18\
    70;2285317139135 -51 1872;1916109170719 -50 1873;2563542448795 -48 1874;-3640902430851 -51 187\
    6;-2055630506683 -50 1875;-84013909281 -49 1877;5610207638503 -51 1879;3817139731193 -50 1878;\
    -327944321249 -50 1880;8258300526355 -51 1881;1917564573945 -49 1883;3958042782157 -51 1882;-2\
    199905929627 -51 1884;-2910209247515 -51 1885;-870050268015 -49 1886;3580264078215 -50 1888;70\
    33555176829 -51 1887;-1205738652949 -50 1889;106252866801 -50 1890;2352974963595 -49 1893;4719\
    131516663 -51 1894;-8099455620201 -51 1891;787358169333 -50 1892;3227082334991 -51 1895;-13058\
    597133251 -51 1896;-7188014408507 -51 1899;2043446752365 -49 1900;1241982195269 -49 1897;-2667\
    399677001 -51 1898;-8519301740621 -51 1901"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (13 : Fin 376) 141 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (13 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (13 : Fin 376)) 4503599627370496 true 141 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "10719265915833 -51 1902;-33638525\
    92379 -51 1903;-9716677190471 -51 1904;9904914104435 -51 1905;2309492313315 -51 1906;-31235350\
    4523 -48 1908;-4484238779725 -51 1907;-2606534092079 -51 1909;-4436886441 -48 1910;44885846470\
    5 -48 1912;173048364971 -51 1911;3668018352765 -49 1913;-1234328018333 -48 1914;-128592643916\
    9 -49 1915;851638431081 -51 1916;4572441315815 -51 1918;-147887103657 -48 1917;5222320078343 -\
    50 1919;-5320900927491 -51 1921;617634218195 -49 1920;65421569791 -48 1922;5789352468543 -50 1\
    923;3593440019025 -51 1924;-299705205701 -48 1925;6593754023923 -51 1926;-1744387927557 -48 19\
    28;211215069819 -50 1927;-5037892083615 -50 1929;1005865991897 -49 1930;-4130966143387 -51 193\
    2;-3418021301311 -51 1931;-2978573055731 -49 1933;-1719114816775 -50 1934;-4243533360791 -51 1\
    935;-303949248357 -51 1936;-1275434770079 -48 1981;6777028981153 -50 1983;-3953357000529 -50 1\
    982;10919215161687 -50 1984;-4310302626481 -51 1986;-1398073880439 -48 1985;1350967426083 -49 \
    1987;877030365813 -50 1988;-4997001517453 -51 1989;5983405206371 -51 1990;784131761655 -49 199\
    1;343835629199 -50 1993;7092265898701 -51 1992;3376719983651 -50 1994;3906139362567 -50 1995;1\
    459108199111 -50 1997;-23143893843 -45 1996;2377818887751 -51 1998;1851298397475 -50 1999;2118\
    164163003 -51 2000;5557489894599 -51 2001;7291814022571 -50 2002;-8416936512705 -51 2004;-1654\
    085075977 -49 2003;-85468733859 -47 2005;-5512446006729 -51 2007;19701008005 -49 2006;95390518\
    77795 -51 2008;-3736273543151 -50 2009"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (13 : Fin 376) 205 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (13 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (13 : Fin 376)) 4503599627370496 true 205 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-3196410342655 -51 2010;284680589\
    5175 -49 2011;-2694575212107 -51 2012;-4364936743665 -51 2013;2135320380019 -51 2015;-90045947\
    93681 -51 2014;-6303186779777 -51 2016;504974927645 -48 2017;-7213740398521 -51 2019;108112095\
    3853 -49 2018;5934099671925 -50 2020;-7525686222911 -51 2021;2634419520785 -50 2022;6619146837\
    1 -47 2023;1587161356581 -50 2024;-472233190751 -49 1937;5131652692463 -51 1939;978244036491 -\
    50 1938;-3162307381235 -50 1940;-738741933041 -51 1942;-1718260108251 -49 1941;2974773254251 -\
    49 1943;6504509405747 -51 1944;-208914567347 -46 1945;320161644385 -51 1946;-2723594340353 -5\
    1 1947;-5504743480149 -51 1949;103418371347 -51 1948;14223126603843 -51 1950;-5167252667767 -5\
    0 1951;-8285536345667 -51 1953;5182041971947 -51 1952;-16789215323381 -51 1954;883517995721 -4\
    9 1955;1466048752893 -50 1956;6790045685361 -51 1957;-2279786892903 -50 1958;-2405106042713 -5\
    1 1960;2651017585631 -51 1959;2724211444635 -49 1961;1229213113683 -51 1963;-1333216995783 -5\
    1 1962;2404104387145 -49 1964;1904261951387 -50 1965;2209372726753 -50 1966;-3620880145991 -5\
    0 1967;-28545542483 -49 1968;1205089007655 -51 1969;-1517146039657 -50 1971;-1128776675367 -4\
    9 1970;-9513992691673 -51 1972;-2013054375809 -49 1973;294359944877 -47 1975;11751208596809 -5\
    1 1974;-643371055895 -49 1976;-1764511775867 -51 1977;-1594983813511 -50 1978;447221262049 -5\
    0 1979;-1273020381295 -50 1980;2538148720585 -51 2025;-260604739299 -48 2027;-2214959998235 -4\
    8 2026;-538571495333 -50 2028;-2628228675109 -51 2030"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (13 : Fin 376) 269 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (13 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (13 : Fin 376)) 4503599627370496 true 269 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "-1431461223849 -49 2029;163345520\
    28827 -51 2031;1325780004731 -50 2032;478157952521 -50 2034;2945058860153 -50 2033;10522285201\
    95 -48 2035;2694492002297 -51 2036;8655686162775 -51 2038;3208905298391 -51 2037;421556305512\
    7 -50 2039;-10440178062267 -51 2040;3655607698383 -50 2042;-14857219646041 -51 2041;-149645264\
    3201 -49 2043;-2175476902965 -50 2044;-391688983209 -48 2046;5612534362055 -51 2045;2957788182\
    333 -50 2047;-1117160332505 -50 2048;-13678131443303 -51 2050;1834154254151 -49 2049;-28436643\
    35871 -50 2051;-2970405191345 -51 2053;-1944959655369 -50 2052;-658449594985 -51 2054;33345092\
    529 -49 2055;1171153720347 -51 2056;-1808984994277 -49 2058;-160920653821 -51 2057;-3297831096\
    55 -51 2059;-1233993237751 -50 2060;9604503452595 -51 2062;1943953140271 -51 2061;245240745363\
    5 -50 2063;5012449353169 -51 2064;1782335221849 -50 2066;-16448409677 -43 2065;541877471893 -4\
    8 2067;291430338777 -48 2068;-421792446619 -48 2069;7450609637533 -51 2071;-2610080560303 -51 \
    2070;610798203593 -48 2072"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (13 : Fin 376) 333 43 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (13 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (13 : Fin 376)) 4503599627370496 true 333 43 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-421792446619 -48 50330703;5418774718\
    93 -48 50330701;1782335221849 -50 50330700;-16448409677 -43 50330699;610798203593 -48 5033\
    0697;7450609637533 -51 50330696;-2610080560303 -51 50330695;2452407453635 -50 50330692;960\
    4503452595 -51 50330691;1943953140271 -51 50330690;291430338777 -48 50330663;-123399323775\
    1 -50 50330658;5012449353169 -51 50330626;1171153720347 -51 50329679;-658449594985 -51 503\
    29677;-2970405191345 -51 50329676;-1944959655369 -50 50329675;-329783109655 -51 50329673;-\
    1808984994277 -49 50329672;-160920653821 -51 50329671;-2843664335871 -50 50329668;-1367813\
    1443303 -51 50329667;1834154254151 -49 50329666;33345092529 -49 50329639;-1117160332505 -5\
    0 50329634;-2175476902965 -50 50265167;-1496452643201 -49 50265165;3655607698383 -50 50265\
    164;-14857219646041 -51 50265163;2957788182333 -50 50265161;-391688983209 -48 50265160;561\
    2534362055 -51 50265159;4215563055127 -50 50265156;8655686162775 -51 50265155;320890529839\
    1 -51 50265154;2694492002297 -51 50265122;-10440178062267 -51 50265090;1325780004731 -50 5\
    0264143;16334552028827 -51 50264141;-2628228675109 -51 50264140;-1431461223849 -49 5026413\
    9;1052228520195 -48 50264137;478157952521 -50 50264136;2945058860153 -50 50264135;-5385714\
    95333 -50 50264132;-260604739299 -48 50264131;-2214959998235 -48 50264130;2538148720585 -5\
    1 50264098;2634419520785 -50 50068591;5934099671925 -50 50068589;1081120953853 -49 5006858\
    8;-7213740398521 -51 50068587;1587161356581 -50 50068585;66191468371 -47 50068583;-7525686\
    222911 -51 50068582;-6303186779777 -51 50068580;-9004594793681 -51 50068579;-159498381351\
    1 -50 50068559;-643371055895 -49 50068557;294359944877 -47 50068556;11751208596809 -51 500\
    68555;-1273020381295 -50 50068553;447221262049 -50 50068551;-1764511775867 -51 50068550;-9\
    513992691673 -51 50068548;-898971699295 -51 50068547;-1128776675367 -49 50068546;-43649367\
    43665 -51 50068515;1205089007655 -51 50068514;504974927645 -48 50068483;-2013054375809 -4\
    9 50068482;-3196410342655 -51 50067567;9539051877795 -51 50067565;19701008005 -49 50067564\
    \x3b-5512446006729 -51 50067563;-2694575212107 -51 50067561;2846805895175 -49 50067559;-37\
    36273543151 -50 50067558;-85468733859 -47 50067556;-1654085075977 -49 50067555;22093727267\
    53 -50 50067535;2404104387145 -49 50067533;1229213113683 -51 50067532;-1333216995783 -51 5\
    0067531;-28545542483 -49 50067529;-3620880145991 -50 50067527;1904261951387 -50 50067526;2\
    724211444635 -49 50067524;-5411021277709 -50 50067523;2651017585631 -51 50067522;729181402\
    2571 -50 50067491;-2279786892903 -50 50067490;1851298397475 -50 50003055;2377818887751 -5\
    1 50003053;-23143893843 -45 50003052;1459108199111 -50 50003051;5557489894599 -51 50003049\
    \x3b2118164163003 -51 50003047;3376719983651 -50 50003044;7092265898701 -51 50003043;88351\
    7995721 -49 50003023;-16789215323381 -51 50003021;-8285536345667 -51 50003020;518204197194\
    7 -51 50003019;6790045685361 -51 50003017;1466048752893 -50 50003015;14223126603843 -51 50\
    003012;-4817072221751 -51 50003011;103418371347 -51 50003010;784131761655 -49 50002979;-27\
    23594340353 -51 50002978;3906139362567 -50 50002947;-5167252667767 -50 50002946;8770303658\
    13 -50 50002031;1350967426083 -49 50002029;-1398073880439 -48 50002028;-4310302626481 -51 \
    50002027;5983405206371 -51 50002025;-4997001517453 -51 50002023;10919215161687 -50 5000202\
    0;-3953357000529 -50 50002019;6504509405747 -51 50001999;2974773254251 -49 50001997;-73874\
    1933041 -51 50001996;-1718260108251 -49 50001995;320161644385 -51 50001993;-208914567347 -\
    46 50001991;-3162307381235 -50 50001988;18685710654769 -51 50001987;978244036491 -50 50001\
    986;-1275434770079 -48 50001955;-472233190751 -49 50001954;-4243533360791 -51 49937487;-29\
    78573055731 -49 49937485;-4130966143387 -51 49937484;-3418021301311 -51 49937483;-30394924\
    8357 -51 49937481;-1719114816775 -50 49937478;-5037892083615 -50 49937476;-1744387927557 -\
    48 49937475;211215069819 -50 49937474;6593754023923 -51 49937442;1005865991897 -49 4993741\
    0;3593440019025 -51 49936463;65421569791 -48 49936461;-5320900927491 -51 49936460;61763421\
    8195 -49 49936459;-299705205701 -48 49936457;5789352468543 -50 49936454;5222320078343 -50 \
    49936452;4572441315815 -51 49936451;-147887103657 -48 49936450;851638431081 -51 49936418;-\
    1234328018333 -48 49871951;3668018352765 -49 49871949;448858464705 -48 49871948;1730483649\
    71 -51 49871947;-1285926439169 -49 49871945;-2606534092079 -51 49871940;-312353504523 -48 \
    49871939;-4484238779725 -51 49871938;2309492313315 -51 49871906;-4436886441 -48 49871874;-\
    9716677190471 -51 49870927;10719265915833 -51 49870925;2043446752365 -49 49870924;-2667399\
    677001 -51 49870923;9904914104435 -51 49870921;-13058597133251 -51 49870916;4719131516663 \
    -51 49870915;787358169333 -50 49870914;106252866801 -50 49870882;-870050268015 -49 4980641\
    5;-2199905929627 -51 49806410;7415393226105 -50 49806408;5495798979493 -50 49806407;-29102\
    09247515 -51 49806406;-327944321249 -50 49806404;5610207638503 -51 49806403;3817139731193 \
    -50 49806402;7922244889231 -51 49806338;2563542448795 -48 49804367;-3640902430851 -51 4980\
    4364;-2055630506683 -50 49804363;2285317139135 -51 49804362;-8828088852583 -51 49804360;-6\
    85495340217 -50 49804359;1916109170719 -50 49804358;398517422695 -51 49804357;290599151183\
    5 -51 49804355;5499504754543 -51 49804354;4643053836621 -51 49804290;1755418191937 -50 497\
    40879;10998584629727 -51 49740874;-1797470692571 -49 49740872;7022203945773 -51 49740871;-\
    792931976637 -51 49740868;1746189325235 -50 49740867;-950116753823 -50 49740866;-200168333\
    759 -51 49740802;2656065375825 -51 49738831;-4113118128669 -51 49738828;8582798459405 -51 \
    49738827;1760788124623 -51 49738826;3561338756065 -51 49738824;-1050652086419 -51 49738823\
    \x3b1198219691455 -50 49738821;-3517716728293 -51 49738819;-287145633727 -49 49738818;-105\
    11943556433 -51 49738754;-421792446619 -48 49282127;576337837743 -47 49282121;110152800812\
    31 -51 49282120;-6820873437615 -51 49282119;291430338777 -48 49282118;2452407453635 -50 49\
    282116;9604503452595 -51 49282115;1943953140271 -51 49282114;2544462877667 -51 49282050;11\
    71153720347 -51 49280079;-329783109655 -51 49280077;-1808984994277 -49 49280076;-160920653\
    821 -51 49280075;-658449594985 -51 49280073;-2970405191345 -51 49280072;-1944959655369 -5\
    0 49280071;33345092529 -49 49280070;-2843664335871 -50 49280068;-13678131443303 -51 492800\
    67;1834154254151 -49 49280066;-1117160332505 -50 49280002;-2175476902965 -50 49216591;-351\
    17104069 -50 49216585;2088851765547 -50 49216584;-4622342641993 -50 49216583;421556305512\
    7 -50 49216580;8655686162775 -51 49216579;3208905298391 -51 49216578;-3872843029985 -50 49\
    216514;1325780004731 -50 49214543;1052228520195 -48 49214541;478157952521 -50 49214540;294\
    5058860153 -50 49214539;16334552028827 -51 49214537;-2628228675109 -51 49214536;-143146122\
    3849 -49 49214535;-538571495333 -50 49214532;-260604739299 -48 49214531;-2214959998235 -4\
    8 49214530;2538148720585 -51 49214466;-5126587912787 -50 45612143;-10818887098109 -51 4561\
    2139;84245960547 -48 45612138;-2296044076441 -49 45612136;1953607890757 -51 45612135;-9801\
    98632449 -50 45612134;-2401636013537 -49 45612133;-8172458250805 -51 45612131;51823885580\
    3 -47 45612111;-418693592719 -49 45612107;3053782826147 -50 45612106;-8759861502491 -51 45\
    612104;-1138057606943 -49 45612103;14775171328799 -51 45612102;-492890435753 -51 45612101;\
    2146171509353 -51 45612099;1805533944623 -50 45612098;5292909886161 -50 45612067;257184441\
    2801 -51 45612066;-7244524214935 -51 45612035;-8253787692269 -50 45612034;281678646239 -4\
    9 45610095;276042227165 -51 45610091;-1395013531399 -49 45610090;3228507888693 -50 4561008\
    8;1896165319 -42 45610087;1465390087437 -51 45610086;232810253763 -46 45610085;-6500074144\
    39 -47 45610083;-9881351790515 -51 45610063;8652642871797 -51 45610059;4037968240063 -50 4\
    5610058;-5208567815015 -51 45610056;8430639885027 -51 45610055;-2553723772509 -51 45610054\
    \x3b-1612109335567 -48 45610053;1423942625681 -50 45610051;1626537402837 -50 45610050;-834\
    3430890217 -51 45609987;-10255478100177 -50 45609986;5858032584399 -51 45546607;5096074398\
    633 -51 45546603;-8525771612353 -51 45546602;3479387809545 -51 45546600;-2208550355889 -5\
    1 45546599;-581463457039 -48 45546597;-616378837927 -48 45546595;3287496239821 -51 4554657\
    5;-1944142434861 -51 45546571;-1789270887665 -51 45546570;-7434240329029 -51 45546568;-472\
    9288338443 -50 45546567;-2886863650895 -50 45546565;-3114398239293 -50 45546563;3764545935\
    569 -51 45546562;-303828367935 -49 45546531;-856822270077 -51 45546530;-8401548934097 -50 \
    45546499;4372120523785 -51 45546498;800755612521 -48 45544559;-10474073418029 -51 45544555\
    \x3b-2200179512459 -51 45544554;8718679253 -51 45544552;-426804605359 -48 45544551;-122048\
    65551 -48 45544549;-6366968756365 -51 45544547;5409182386111 -51 45544527;649674063055 -4\
    8 45544523;927334358413 -51 45544522;80120595593 -48 45544520;12524913093435 -51 45544519;\
    -2653373496505 -51 45544517;-4677847424861 -50 45544515;542933383777 -51 45544514;-1724832\
    73599 -48 45544451;-2468373025631 -51 45544450;2634419520785 -50 45087855;1587161356581 -5\
    0 45087853;66191468371 -47 45087851;5934099671925 -50 45087849;1081120953853 -49 45087848;\
    -7213740398521 -51 45087847;-7525686222911 -51 45087846;-6303186779777 -51 45087844;-90045\
    94793681 -51 45087843;-1273020381295 -50 45087791;-1594983813511 -50 45087789;44722126204\
    9 -50 45087787;294359944877 -47 45087785;-643371055895 -49 45087784;-1764511775867 -51 450\
    87783;11751208596809 -51 45087782;-898971699295 -51 45087780;-5474193270513 -51 45087779;-\
    2013054375809 -49 45087778;-1128776675367 -49 45087777;-4364936743665 -51 45087747;1205089\
    007655 -51 45087745;-2694575212107 -51 45083791;-3196410342655 -51 45083789;2846805895175 \
    -49 45083787;19701008005 -49 45083785;9539051877795 -51 45083784;-3736273543151 -50 450837\
    83;-5512446006729 -51 45083782;-1654085075977 -49 45083780;-85468733859 -47 45083748;-2854\
    5542483 -49 45083695;2209372726753 -50 45083693;-3620880145991 -50 45083691;1229213113683 \
    -51 45083689;2404104387145 -49 45083688;1904261951387 -50 45083687;-1333216995783 -51 4508\
    3686;-5411021277709 -50 45083684;2724211444635 -49 45083683;2651017585631 -51 45083681;729\
    1814022571 -50 45083652;-2279786892903 -50 45083649;5557489894599 -51 44956815;11106937944\
    99 -50 44956809;2247991525377 -50 44956808;1459108199111 -50 44956806;7092265898701 -51 44\
    956804;3641429673109 -49 44956740;6790045685361 -51 44956687;-8285536345667 -51 44956685;-\
    16789215323381 -51 44956683;883517995721 -49 44956681;1466048752893 -50 44956680;518204197\
    1947 -51 44956678;-1680545175131 -51 44956676;-5167252667767 -50 44956675;14223126603843 -\
    51 44956674;-2723594340353 -51 44956673;103418371347 -51 44956672;5983405206371 -51 449486\
    23;-1398073880439 -48 44948621;1350967426083 -49 44948619;877030365813 -50 44948617;-49970\
    01517453 -51 44948616;-4310302626481 -51 44948614;-3953357000529 -50 44948612;109192151616\
    87 -50 44948548;-1275434770079 -48 44948516;320161644385 -51 44948495;-738741933041 -51 44\
    948493;2974773254251 -49 44948491;6504509405747 -51 44948489;-208914567347 -46 44948488;-1\
    718260108251 -49 44948486;18685710654769 -51 44948484;-3162307381235 -50 44948482;-4722331\
    90751 -49 44948481;978244036491 -50 44948480;8248328409939 -51 43514959;412076216991 -47 4\
    3514954;-1203586716333 -49 43514952;1772132532693 -50 43514951;17842511949 -43 43514950;37\
    53648431397 -51 43514949;-5050260109555 -51 43514947;-2283193297487 -50 43514946;164180434\
    461 -49 43514914;-2184357066397 -51 43514882;-1273176101765 -49 43512911;8470410669985 -5\
    1 43512906;-2019783638535 -49 43512904;2920545323591 -50 43512903;-406945134681 -49 435129\
    02;7931482215259 -50 43512901;-13634184331579 -51 43512899;3393559960227 -51 43512898;-738\
    714699939 -51 43512834;-2710506389283 -50 43449423;-9527253717541 -51 43449418;37120914415\
    61 -51 43449416;1195797143063 -50 43449415;2756198669625 -50 43449413;12994492775665 -51 4\
    3449410;-7391570561965 -51 43449378;-303949248357 -51 42990639;-4243533360791 -51 42990637\
    \x3b-4130966143387 -51 42990633;-7676260928237 -50 42990631;-3418021301311 -51 42990630;-1\
    744387927557 -48 42990628;-3026160099821 -50 42990626;211215069819 -50 42990625;6593754023\
    923 -51 42990593;3593440019025 -51 42974287;-299705205701 -48 42974285;5789352468543 -50 4\
    2974281;-5320900927491 -51 42974280;617634218195 -49 42974279;65421569791 -48 42974278;457\
    2441315815 -51 42974275;-147887103657 -48 42974274;5222320078343 -50 42974242;85163843108\
    1 -51 42974210;3580264078215 -50 40893487;3553354104769 -51 40893483;-2199905929627 -51 40\
    893481;4760049048265 -51 40893479;3958042782157 -51 40893478;-327944321249 -50 40893476;69\
    34254082429 -50 40893474;3817139731193 -50 40893473;-84013909281 -49 40893441;-36409024308\
    51 -51 40885295;-2055630506683 -50 40885292;2563542448795 -48 40885291;2285317139135 -51 4\
    0885289;1916109170719 -50 40885288;-8828088852583 -51 40885287;-685495340217 -50 40885286;\
    398517422695 -51 40885284;2905991511835 -51 40885282;5499504754543 -51 40885281;4643053836\
    621 -51 40885249;-392996042803 -48 40631343;646845089183 -49 40631340;1755418191937 -50 40\
    631339;10998584629727 -51 40631337;-1011478606965 -49 40631335;4434823589041 -51 40631334;\
    -792931976637 -51 40631332;98297128377 -49 40631331;1746189325235 -50 40631330;-9501167538\
    23 -50 40631329;-593356847267 -51 40631297;-4113118128669 -51 40623151;8582798459405 -51 4\
    0623148;2656065375825 -51 40623147;1760788124623 -51 40623145;3561338756065 -51 40623143;-\
    1050652086419 -51 40623142;1198219691455 -50 40623140;-3517716728293 -51 40623138;-2871456\
    33727 -49 40623137;-10511943556433 -51 40623105;-1234328018333 -48 40500303;448858464705 -\
    48 40500300;173048364971 -51 40500299;-1285926439169 -49 40500297;3668018352765 -49 405002\
    94;-4436886441 -48 40500292;-312353504523 -48 40500291;-4484238779725 -51 40500290;2309492\
    313315 -51 40500258;-2606534092079 -51 40500226;-9716677190471 -51 40483919;2043446752365 \
    -49 40483916;-2667399677001 -51 40483915;9904914104435 -51 40483913;10719265915833 -51 404\
    83910;4719131516663 -51 40483907;787358169333 -50 40483906;106252866801 -50 40483874;-1305\
    8597133251 -51 40483842;-10818887098109 -51 7339084;-5126587912787 -50 7339083;8424596054\
    7 -48 7339081;-980198632449 -50 7339080;-2296044076441 -49 7339079;1953607890757 -51 73390\
    78;-2401636013537 -49 7339076;5292909886161 -50 7339075;-8172458250805 -51 7339074;1654261\
    830493 -49 7339051;3053782826147 -50 7339049;1503827456577 -49 7339047;-1138057606943 -49 \
    7339046;-492890435753 -51 7339044;2359007961077 -50 7339042;1805533944623 -50 7339041;-724\
    4524214935 -51 7339010;-8253787692269 -50 7339009;276042227165 -51 7330892;281678646239 -4\
    9 7330891;-1395013531399 -49 7330889;1465390087437 -51 7330888;3228507888693 -50 7330887;1\
    896165319 -42 7330886;232810253763 -46 7330884;-650007414439 -47 7330882;8652642871797 -5\
    1 7330860;-9881351790515 -51 7330859;4037968240063 -50 7330857;-2553723772509 -51 7330856;\
    -5208567815015 -51 7330855;8430639885027 -51 7330854;-1612109335567 -48 7330852;1423942625\
    681 -50 7330850;1626537402837 -50 7330849;-8343430890217 -51 7330818;-10255478100177 -50 7\
    330817;-428712151715 -48 7076937;1167177549243 -48 7076935;-2208550355889 -51 7076934;-146\
    6755282013 -49 7076931;-616378837927 -48 7076930;-1789270887665 -51 7076876;-743424032902\
    9 -51 7076875;-1944142434861 -51 7076873;3287496239821 -51 7076871;-4729288338443 -50 7076\
    870;-856822270077 -51 7076868;-2886863650895 -50 7076867;-5757973586695 -49 7076866;437212\
    0523785 -51 7076865;3764545935569 -51 7076864;-2200179512459 -51 7060556;8718679253 -51 70\
    60555;-10474073418029 -51 7060553;800755612521 -48 7060551;-426804605359 -48 7060550;-1220\
    4865551 -48 7060547;-6366968756365 -51 7060546;-172483273599 -48 7060514;927334358413 -51 \
    7060492;80120595593 -48 7060491;649674063055 -48 7060489;5409182386111 -51 7060487;1252491\
    3093435 -51 7060486;-2653373496505 -51 7060483;-4677847424861 -50 7060482;-2468373025631 -\
    51 7060481;542933383777 -51 7060480;8248328409939 -51 3144747;697556408175 -47 3144744;-12\
    03586716333 -49 3144743;1772132532693 -50 3144742;4410370169241 -51 3144739;-505026010955\
    5 -51 3144738;-2283193297487 -50 3144737;-2184357066397 -51 3144705;-1273176101765 -49 312\
    8363;-406945134681 -49 3128361;8470410669985 -51 3128360;-2019783638535 -49 3128359;292054\
    5323591 -50 3128358;7931482215259 -50 3128355;-13634184331579 -51 3128354;3393559960227 -5\
    1 3128353;-738714699939 -51 3128321;-2710506389283 -50 2620459;-9527253717541 -51 2620456;\
    3712091441561 -51 2620455;1195797143063 -50 2620454;-7391570561965 -51 2620452;27561986696\
    25 -50 2620451;12994492775665 -51 2620449;878535990765 -51 27023244970196992;-216158118085\
    3 -50 27023244970168320;7495601671091 -51 27023244970164736;-755172867435 -51 270232449701\
    64288;-3363852592379 -51 27023244970164232;-2048624491965 -50 27023244966002688;1526768171\
    347 -50 27023244965974016;2696162868571 -50 27023244965970432;9967457617571 -51 2702324496\
    5969984;-8519301740621 -51 27023244965969928;-7381381831721 -51 27023244963905536;-2499516\
    8147 -50 27023244963876864;6383693914391 -51 27023244963873280;-66614828699 -51 2702324496\
    3872832;-7188014408507 -51 27023244963872776;-10329324793385 -51 27023244961808384;4673198\
    143009 -51 27023244961779712;-353807592035 -46 27023244961776128;-6757911005147 -51 270232\
    44961775680;1241982195269 -49 27023244961775624;1738455991047 -50 27023244957614080;522189\
    105617 -49 27023244957585408;1463065363973 -50 27023244957581824;-249249979801 -48 2702324\
    4957581376;3227082334991 -51 27023244957581320;-7118186583521 -51 27023244955488256;516943\
    2378757 -51 27023244955484224;2352974963595 -49 27023244955484168;3740383842589 -50 270232\
    44953391104;5124756249865 -50 27023244953387520;-9475083103777 -51 27023244953387072;-8099\
    455620201 -51 27023244953387016;-4835623073983 -50 27023244886282240;-4075690016113 -49 27\
    023244886278656;-8045588362439 -51 27023244886278208;-1205738652949 -50 27023244886278152"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 13 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ)
    orbit (13 : Fin 376) 13 363 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (13 : Fin 376)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (13 : Fin 376) 13 64 299 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (13 : Fin
      376) 77 64 235 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (13 : Fin
      376) 141 64 171 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (13 : Fin
      376) 205 64 107 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (13 : Fin
      376) 269 64 43 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq, part320_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 13 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 13 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows013Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows014Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 14 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "6723099860829 -50 2073;442855\
    14405 -45 2074;-3704628875451 -50 2075;570227443895 -47 2076;2613881745297 -50 2077;-14708\
    546133871 -51 2076;5332849555929 -51 2077;5659234143197 -51 2078;1806290588965 -50 2079;39\
    56673578875 -50 2080;-2816219675133 -49 2081;2433456910107 -50 908;-1380862434991 -48 1138\
    \x3b7684584501537 -50 2082;-6200026184165 -50 2083;9830707175489 -51 2082;-14365155689 -4\
    9 2083;44003480069 -51 2084;-1314573276309 -51 2085;218201292227 -49 1374;9352071691813 -5\
    1 1734;1816251689337 -51 1374;-7586974575713 -51 1734;74623691813 -48 2086;1077162331753 -\
    48 2087;3388461752021 -51 2088;-1713325657229 -49 2089;-9572711403137 -51 2090;-1202623843\
    699 -51 2091;-1372205779521 -49 2092;-184140122961 -47 2092;-14436621262275 -51 2093;36100\
    82392097 -51 2094;-698506558953 -49 2095;-1411346237157 -51 2095;8168274310203 -51 2096;-6\
    011458942195 -51 2097;3322567659653 -50 2098;-447596178041 -47 2099;3138366018507 -50 2100\
    \x3b3863592289559 -50 2101;-341213574401 -51 2102;891050275323 -49 2103;4696475515775 -51 \
    2104;5194828799059 -50 2105;6154328035113 -50 2106;1834387541357 -51 2107;10354900176539 -\
    51 2108;845791721477 -49 2109;4896600305061 -51 2110;-5172231537049 -50 2111;-138289771345\
    5 -51 2112;-1251848208945 -51 2113;-1904104028301 -50 2114;-1154974341321 -48 2115;-639918\
    6964723 -51 2116;-7436969746307 -51 2117;4736383923313 -51 2118;-3564981757939 -51 2119;-6\
    939623072181 -50 2120;3674079385783 -51 2121;2970687573177 -49 2122;166485336835 -45 2123;\
    1474229429571 -51 2124"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (14 : Fin 376) 14 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (14 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (14 : Fin 376)) 4503599627370496 true 14 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-3883772922301 -50 2125;21483\
    4876801 -46 2126;-2284215706535 -51 2127;-1344111152149 -51 2128;1015670781623 -51 2129;20\
    009434101 -42 2130;-9284785401613 -51 2131;-483115838153 -48 2132;-3338766479449 -50 2133;\
    -1089734565315 -50 2134;-1356865650987 -50 2135;4274380063533 -50 2136;1819728245919 -49 2\
    137;262853020695 -49 2138;-2556239043603 -50 2139;-5386681583973 -51 2140;-4129904292097 -\
    50 2141;1800324114571 -50 2142;6309689494897 -51 2143;1147173738965 -49 2144;873104442183\
    1 -51 2145;-5916969085101 -51 2146;-8825522377463 -51 2099;-1179081634635 -51 2100;3646202\
    588173 -51 2103;-12741975497257 -51 2104;-4784769048283 -51 2101;-5153110158751 -51 2102;7\
    05654399773 -50 2105;1480617654353 -51 2106;-3843443659995 -51 2109;406286863471 -50 2110;\
    -16475795392297 -51 2107;-2156644843 -48 2108;4592135649813 -51 2111;154386311053 -49 2112\
    \x3b-2011793241597 -51 2113;6747012565779 -51 2114;-486369337247 -50 2115;-1434600273563 -\
    51 2116;1749762677335 -49 2118;2025566000477 -50 2117;276781565109 -47 2119;1082071471098\
    7 -51 2120;-16448862705 -48 2122;-724919306003 -48 2121;9191830454407 -51 2123;36708893958\
    67 -51 2124;371439996213 -51 2125;-3138099435091 -51 2126;-5022195370723 -51 2128;29470790\
    21415 -50 2127;-2048443781557 -51 2129;5635294907613 -51 2131;610460862961 -51 2130;756026\
    6691969 -50 2132;1161510070637 -51 2133;-3483484837243 -51 2134;-473372763633 -50 2135;-19\
    26278880597 -50 2136;-6770029403567 -51 2138;9434681960279 -51 2137;-1723416507691 -49 213\
    9;-39340608287 -49 2140"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (14 : Fin 376) 78 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (14 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (14 : Fin 376)) 4503599627370496 true 78 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "2627817593201 -50 2142;1268035231\
    49 -46 2141;-2519437739055 -51 2143;306360444231 -46 2144;12355950492801 -51 2145;-47334273363\
    93 -51 2146;-2523645213959 -49 2147;366838693329 -48 2148;-11809616941123 -51 2148;-1318499025\
    327 -51 2149;19832187533627 -51 2150;62153452951 -48 2150;3163701132743 -49 2151;-107511485290\
    91 -51 2152;5692789840677 -51 2153;3308987318027 -50 2153;6460815304149 -51 2154;143936856089\
    3 -50 2155;1517537826019 -49 2155;1766181108813 -49 2156;55033724797 -46 2157;-14167451023203 \
    -51 2158;9906885116519 -51 2158;-6097849403193 -50 2159;-1410136041441 -49 2160;-557534875746\
    5 -51 2161;9884672791961 -51 2161;6550456991525 -51 2162;-502495275837 -50 2163;-24899522909 -\
    51 2163;147958224935 -48 2164;-4914505128185 -51 2165;14289345480359 -51 2165;1371595978475 -5\
    0 2166;-8681623427669 -51 2167;68743541383 -46 2168;5403921821871 -50 2169;-4249446848979 -51 \
    2169;-4118653305249 -50 2170;-1807628869265 -50 2171;-982238761409 -51 2171;-716532828999 -48 \
    2172;-3818056320211 -50 2173;-7282365014275 -51 2174;187108937811 -46 2174;-589056630397 -48 2\
    175;1961716257097 -51 2176;1501715786617 -49 2177;-87471633757 -50 2178;388636167883 -47 2178;\
    124127617369 -48 2179;-4912382255705 -51 2180;916307014143 -48 2181;6383733382515 -50 2182;301\
    7448276785 -50 2181;833624173779 -50 2182;-156816409339 -50 2183;3033076383135 -50 2184;-27033\
    5032303 -50 2185;-4668573420325 -51 2186;-6441202702913 -51 2185;-3450802475401 -50 2186;-2221\
    753699739 -49 2187;-2733688639321 -51 2188"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (14 : Fin 376) 142 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (14 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (14 : Fin 376)) 4503599627370496 true 142 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-9979949933629 -51 2189;61750\
    4621987 -50 2190;1886838950911 -50 2191;1374154552123 -49 2192;1105224581273 -50 2193;-225\
    7417141555 -51 2193;-3372061086585 -51 2194;-741758664203 -47 2195;-11772439975169 -51 219\
    6;12413890079 -49 2196;-1434945203261 -50 2197;-1704835681801 -51 2198;2524920324759 -50 2\
    199;-11711411952875 -51 2200;1291548975067 -51 2201;3689624387477 -50 2201;1486298470065 -\
    48 2202;-528228454041 -49 2203;2380984224037 -49 2203;628213305551 -49 2204;-493799251521 \
    -47 2205;-3015408835839 -50 2206;493925930097 -49 2207;-6029750690227 -51 2208;2034506504\
    7 -44 2209;-9885205116489 -51 2209;-1027030591911 -49 2210;3088034216661 -49 2211;12737100\
    49935 -50 2212;1749287541825 -50 2212;-2392326240715 -50 2213;-3447443583435 -50 2214;6599\
    54122335 -50 2215;-1055558394101 -51 2216;-4817236360373 -51 2217;-3773016931385 -51 2218;\
    671888924535 -49 2219;15239694747 -45 2220;-845953332581 -50 2221;347377823769 -48 2222;43\
    78878572851 -51 2223;-303911037979 -49 2224;-4530657994221 -51 2225;-9759317873941 -51 222\
    6;129736879499 -46 2227;7708599482835 -51 2228;-806337210151 -49 2229;3180679285243 -51 22\
    30;-1497676859505 -51 2231;909109127225 -49 2232;7822820587125 -50 2233;-691545920637 -50 \
    2234;-2646232679813 -50 2235;3919347288019 -51 2236;4472504569987 -51 2237;-2693007381071 \
    -51 2238;-881853562327 -49 2239;-1357025060323 -49 2240;351874977149 -48 2241;54127852731 \
    -46 2242;-5439696183805 -51 2243;-363315127397 -50 2244;1679679297471 -51 2245;-5964350102\
    95 -49 2246"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (14 : Fin 376) 206 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (14 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (14 : Fin 376)) 4503599627370496 true 206 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "4611667738211 -51 2247;4898444573\
    601 -51 2248;4920303481177 -51 2249;-2080434738609 -49 2250;7894301933181 -51 2251;-1377832228\
    311 -50 2252;-9069249786315 -51 2253;-3272524882491 -50 2254;-2763328990299 -50 2255;377395123\
    3305 -51 2256;275400204439 -48 2257;10755467561209 -51 2258;-47926958611 -47 2259;-36824628592\
    9 -48 2260;-1875997111913 -50 2217;-3870791187047 -50 2219;3733732502633 -51 2218;-1741259745\
    3 -48 2220;1775338576111 -50 2222;-251230192329 -51 2221;1420478787479 -51 2223;250937811457 -\
    50 2224;13537097313 -46 2225;1718063681395 -51 2226;-6510824143607 -51 2227;6617534172749 -51 \
    2229;987539905731 -49 2228;12141081385449 -51 2230;-221821918485 -48 2231;-4140552356679 -50 2\
    233;-260776099663 -48 2232;-1497691135193 -50 2234;8200959494245 -51 2235;556766340755 -50 223\
    6;9563461838767 -51 2237;-7960959592587 -51 2238;-11772458480249 -51 2240;4127836634265 -51 22\
    39;6044225143539 -51 2241;-1187567544139 -50 2243;-691038899457 -48 2242;-2121238919839 -50 22\
    44;3433930220661 -51 2245;3477233928881 -51 2246;-13739338764601 -51 2247;2328621510627 -50 22\
    48;1385397730695 -51 2249;-4254636320771 -49 2251;5005154267403 -51 2250;-9014858967727 -51 22\
    52;-8812423118641 -51 2253;15966759294883 -51 2255;961293452293 -51 2254;-2049925812729 -49 22\
    56;-8744566043695 -51 2257;-9408719998917 -51 2258;-4007362342363 -51 2259;-13424364027093 -5\
    1 2260;333104094067 -50 2261;-1752096651823 -50 2262;-2171917410001 -50 2262;469563158011 -48 \
    2263;1809156474429 -49 2264;-86029158423 -48 2264"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (14 : Fin 376) 270 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (14 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (14 : Fin 376)) 4503599627370496 true 270 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "-1874084347627 -49 2265;-11021442\
    70891 -49 2266;-4346594911361 -51 2267;159217873793 -47 2267;5522676681757 -51 2268;3296586218\
    85 -51 2269;5332713543 -43 2270;-238010202851 -46 2270;-1296544488799 -51 2271;-287680283571 -\
    47 2272;-2395854558063 -50 2273;1071673388013 -51 2273;-2755605232661 -51 2274;5267176512037 -\
    50 2275;-9769167336471 -51 2276;7696981735439 -51 2276;-18001444279 -49 2277;-2060900838781 -5\
    1 2278;4333367445575 -51 2279;3206459939311 -51 2279;-1618750212763 -50 2280;-639157233979 -5\
    0 2281;1889732448845 -51 2281;1112977613195 -50 2282;13839942120837 -51 2283;-102171927335 -4\
    6 2284;7174396137831 -51 2285;3950707742437 -50 2285;-8354521309725 -51 2286;-330304536277 -4\
    8 2287;8601508203793 -51 2288;658276621431 -51 2288;66417530019 -50 2289;6228138388303 -51 229\
    0;15733948131751 -51 2291;432233337115 -49 2291;7485055518241 -50 2292;1089728225075 -49 2293;\
    4048652367859 -50 2294;17678827954143 -51 2295;769107596161 -49 2295;3339296411635 -49 2296"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (14 : Fin 376) 334 42 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (14 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (14 : Fin 376)) 4503599627370496 true 334 42 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "3339296411635 -49 2296;207552\
    58338787 -51 2295;4048652367859 -50 2294;1089728225075 -49 2293;7485055518241 -50 2292;1746288\
    1480211 -51 2291;6228138388303 -51 2290;66417530019 -50 2289;1157473103153 -48 2288;-330304536\
    277 -48 2287;-8354521309725 -51 2286;15075811622705 -51 2285;-102171927335 -46 2284;1383994212\
    0837 -51 2283;1112977613195 -50 2282;611417980887 -51 2281;-1618750212763 -50 2280;37699136924\
    43 -50 2279;-2060900838781 -51 2278;-18001444279 -49 2277;-259023200129 -48 2276;526717651203\
    7 -50 2275;-2755605232661 -51 2274;-3720035728113 -51 2273;-287680283571 -47 2272;-12965444887\
    99 -51 2271;-195348494507 -46 2270;329658621885 -51 2269;5522676681757 -51 2268;-179910893067\
    3 -51 2267;-1102144270891 -49 2266;-1874084347627 -49 2265;1637098157583 -49 2264;46956315801\
    1 -48 2263;-15328179929 -42 2262;333104094067 -50 2261;-16370334314525 -51 2260;-477419368013\
    9 -51 2259;336686890573 -49 2258;-6541364408183 -51 2257;-4425752017611 -51 2256;1044010131428\
    5 -51 2255;-5583756312689 -51 2254;-4470418226239 -49 2253;-11770523424349 -51 2252;-912424334\
    9903 -51 2251;-3316584687033 -51 2250;197053162871 -46 2249;9555687594855 -51 2248;-4563835513\
    195 -50 2247;1091493887701 -51 2246;1278402379533 -49 2245;-621138511809 -48 2244;-78148312720\
    83 -51 2243;-474527488533 -48 2242;8859224960731 -51 2241;-17200558721541 -51 2240;60042238495\
    7 -51 2239;-5326983486829 -50 2238;7017983204377 -50 2237;5032879969529 -51 2236;290849413461\
    9 -51 2235;-1094618527915 -49 2234;1841134115223 -49 2233;387556927899 -49 2232;-327225220738\
    5 -51 2231;3830440167673 -49 2230;3392185332145 -51 2229;11658759105759 -51 2228;-235924399963\
    9 -51 2227;-4020627096273 -50 2226;-4097470880205 -51 2225;-356884264501 -50 2224;289967868016\
    5 -50 2223;3164849871187 -50 2222;-1943136857491 -51 2221;104504960523 -48 2220;-252701333797\
    7 -50 2219;-2455276797 -47 2218;-8569230584199 -51 2217;-1055558394101 -51 2216;659954122335 -\
    50 2215;-3447443583435 -50 2214;-2392326240715 -50 2213;188937349485 -46 2212;3088034216661 -4\
    9 2211;-1027030591911 -49 2210;-7281036790473 -51 2209;-6029750690227 -51 2208;493925930097 -4\
    9 2207;-3015408835839 -50 2206;-493799251521 -47 2205;628213305551 -49 2204;463188942499 -47 2\
    203;1486298470065 -48 2202;8670797750021 -51 2201;-11711411952875 -51 2200;2524920324759 -50 2\
    199;-1704835681801 -51 2198;-1434945203261 -50 2197;-11722784414853 -51 2196;-741758664203 -4\
    7 2195;-3372061086585 -51 2194;-46967979009 -51 2193;1374154552123 -49 2192;1886838950911 -50 \
    2191;617504621987 -50 2190;-9979949933629 -51 2189;-2733688639321 -51 2188;-2221753699739 -49 \
    2187;-11570178371127 -51 2186;-6981872767519 -51 2185;3033076383135 -50 2184;-156816409339 -5\
    0 2183;3608678778147 -49 2182;6682676333357 -50 2181;-4912382255705 -51 2180;124127617369 -48 \
    2179;3021617709307 -50 2178;1501715786617 -49 2177;1961716257097 -51 2176;-589056630397 -48 21\
    75;-1294879004323 -51 2174;-3818056320211 -50 2173;-716532828999 -48 2172;-4597496499939 -51 2\
    171;-4118653305249 -50 2170;6558396794763 -51 2169;68743541383 -46 2168;-8681623427669 -51 216\
    7;1371595978475 -50 2166;4687420176087 -50 2165;147958224935 -48 2164;-1029890074583 -51 2163;\
    6550456991525 -51 2162;67333188039 -45 2161;-1410136041441 -49 2160;-6097849403193 -50 2159;-1\
    065141476671 -49 2158;55033724797 -46 2157;1766181108813 -49 2156;4474444212931 -50 2155;64608\
    15304149 -51 2154;12310764476731 -51 2153;-10751148529091 -51 2152;3163701132743 -49 2151;2032\
    9415157235 -51 2150;-1318499025327 -51 2149;-8874907394491 -51 2148;-2523645213959 -49 2147;-5\
    325198210747 -50 2146;2635874364329 -48 2145;3598057292813 -49 2144;1895125877921 -50 2143;110\
    7035426943 -48 2142;-2101047921713 -50 2141;-5544044017121 -51 2140;-6003072058985 -50 2139;-5\
    718617320787 -51 2138;16713594943955 -51 2137;293512647867 -47 2136;-457559603655 -48 2135;-56\
    62953967873 -51 2134;-5516022888261 -51 2133;5627803339357 -50 2132;-228093155875 -47 2131;108\
    55291122673 -51 2130;-516386499967 -50 2129;-795788315359 -48 2128;3609942336295 -51 2127;3736\
    616622541 -51 2126;-7396105848389 -51 2125;2572559412719 -50 2124;19846892011847 -51 2123;2937\
    789847767 -49 2122;-2125275062241 -51 2121;-3058531433375 -51 2120;863523283805 -51 2119;11735\
    434632653 -51 2118;-3385837745353 -51 2117;-3916893619143 -50 2116;-5106266702531 -50 2115;293\
    8804509177 -51 2114;-1631820725271 -50 2113;-765352469243 -51 2112;-5752327424285 -51 2111;570\
    9174032003 -51 2110;-460276774087 -51 2109;10337647017795 -51 2108;-3660351962735 -49 2107;137\
    89273724579 -51 2106;368780199927 -46 2105;-4022749990741 -50 2104;7210403689465 -51 2103;-171\
    697616661 -46 2102;2942415530835 -51 2101;5097650402379 -51 2100;-15987061226119 -51 2099;3322\
    567659653 -50 2098;-6011458942195 -51 2097;8168274310203 -51 2096;-4205372472969 -51 2095;3610\
    082392097 -51 2094;-14436621262275 -51 2093;-2108766271365 -49 2092;-1202623843699 -51 2091;-9\
    572711403137 -51 2090;-1713325657229 -49 2089;3388461752021 -51 2088;1077162331753 -48 2087;74\
    623691813 -48 2086;-1314573276309 -51 2085;44003480069 -51 2084;-6228756495543 -50 2083;251998\
    76178563 -51 2082;-2816219675133 -49 2081;3956673578875 -50 2080;1806290588965 -50 2079;565923\
    4143197 -51 2078;10560613046523 -51 2077;-5584907031551 -51 2076;-3704628875451 -50 2075;44285\
    514405 -45 2074;6723099860829 -50 2073;441274279025 -49 1734;2689056858245 -51 1374;-138086243\
    4991 -48 1138;2433456910107 -50 908"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "4048652367859 -50 27039188096417792;1\
    4163648341511 -50 27039188088000512;66417530019 -50 27039188079640576;19109069909499 -50 2\
    7039187953782784;1157473103153 -48 27039187945422848;1089728225075 -49 27039187825852928;3\
    585702098087 -51 27039187811205120;-102171927335 -46 27039119645347840;-8354521309725 -51 \
    27039119643247104;-1618750212763 -50 27039119636959232;15075811622705 -51 2703911950902937\
    6;3769913692443 -50 27039119502741504;5267176512037 -50 27039119376941056;-2827611009777 -\
    51 27039119368552448;1112977613195 -50 27039119368523776;-5792221329145 -51 27039119364358\
    144;-1296544488799 -51 27039119360163840;611417980887 -51 27039119234306048;-195348494507 \
    -46 27039119225946112;13839942120837 -51 27039119106376192;-2060900838781 -51 270391191000\
    88320;-4273225915251 -51 27039119091728384;5522676681757 -51 27039115079876608;-1799108930\
    673 -51 27039115075649600;-1874084347627 -49 27039115073556480;469563158011 -48 2703911506\
    5196544;1637098157583 -49 27039114939338752;-15328179929 -42 27039114930978816;-1102144270\
    891 -49 27039114807214144;333104094067 -50 27039114796761088;-16370334314525 -51 270369890\
    06053376;336686890573 -49 27036989003956224;-4774193680139 -51 27036988999761920;104401013\
    14285 -51 27036988997636096;-4425752017611 -51 27036988995538944;-9124243349903 -51 270369\
    88989276160;-11770523424349 -51 27036988987179008;-6541364408183 -51 27036988863418368;-55\
    83756312689 -51 27036988861321216;-4470418226239 -49 27036988855058432;-3316584687033 -51 \
    27036988852961280;197053162871 -46 27036988785852416;9555687594855 -51 27036851835506688;1\
    091493887701 -51 27036851833409536;-4563835513195 -50 27036851829211648;-17200558721541 -5\
    1 27036851827118080;8859224960731 -51 27036851825020928;600422384957 -51 27036851690803200\
    \x3b-7814831272083 -51 27036851623694336;7017983204377 -50 27036851499991040;184113411522\
    3 -49 27036851497893888;-1094618527915 -49 27036851493699584;-621138511809 -48 27036851493\
    667328;2908494134619 -51 27036851491602432;5032879969529 -51 27036851489505280;12784023795\
    33 -49 27036851489476608;387556927899 -49 27036851485310976;3392185332145 -51 270368514832\
    13824;-3272252207385 -51 27036851481116672;3830440167673 -49 27036851479019520;-4745274885\
    33 -48 27036851359449600;-5326983486829 -50 27036851355258880;-2359243999639 -51 270368513\
    46898944;11658759105759 -51 27036851344801792;659954122335 -50 27035889360207872;-10555583\
    94101 -51 27035889358110720;-3447443583435 -50 27035889351790592;188937349485 -46 27035889\
    347596288;-2392326240715 -50 27035889345499136;3088034216661 -49 27035889343430656;-728103\
    6790473 -51 27035889339236352;-1027030591911 -49 27035889337139200;-6029750690227 -51 2703\
    5889270030336;6025049282541 -50 27034790043615232;-589056630397 -48 27034790041489408;-716\
    532828999 -48 27034790033129472;333418626387 -50 27034789840162816;-12233609140361 -51 270\
    34789831802880;-4118653305249 -50 27034789764694016;6558396794763 -51 27034515436212224;68\
    743541383 -46 27034515434115072;147958224935 -48 27034515432017920;-1029890074583 -51 2703\
    4515230691328;67333188039 -45 27034515167805440;-1410136041441 -49 27034515165708288;-6097\
    849403193 -50 27034515163611136;1371595978475 -50 27034515163582464;-1065141476671 -49 270\
    34515157319680;1766181108813 -49 27034515155222528;-8681623427669 -51 27034515096473600;55\
    033724797 -46 27034515088113664;4687420176087 -50 27034514962255872;4474444212931 -50 2703\
    4514953895936;6550456991525 -51 27034514895147008;6460815304149 -51 27034514886787072;3164\
    849871187 -50 27034513091592704;-2527013337977 -50 27034513087398400;-8569230584199 -51 27\
    034513085301248;-4020627096273 -50 27034513083204096;2899678680165 -50 27034513079009344;1\
    04504960523 -48 27034513076912640;-4097470880205 -51 27034513009803776;-356884264501 -50 2\
    7034512942694912;-1943136857491 -51 27034512810573888;-2455276797 -47 27034512808477184;12\
    310764476731 -51 27034497987904000;3163701132743 -49 27034497983713280;-1318499025327 -51 \
    27034497975353344;20329415157235 -51 27034497782386688;-8874907394491 -51 2703449777402675\
    2;-10751148529091 -51 27034497719468544;-2523645213959 -49 27034497706917888;-301540883583\
    9 -50 27034377800122880;8670797750021 -51 27034377793831424;493925930097 -49 2703437779173\
    4272;1486298470065 -48 27034377785442816;-493799251521 -47 27034377718333952;463188942499 \
    -47 27034377584116224;-11711411952875 -51 27034377517007360;-1704835681801 -51 27034377464\
    610816;-11722784414853 -51 27034377458319360;2524920324759 -50 27034377456222208;-14349452\
    03261 -50 27034377449930752;628213305551 -49 27034377449898496;-741758664203 -47 270343774\
    47833600;-46967979009 -51 27034377443639296;1374154552123 -49 27034377441542144;-337206108\
    6585 -51 27034377439444992;617504621987 -50 27034214255824896;-11570178371127 -51 27034214\
    249533440;3608678778147 -49 27034214243241984;-4912382255705 -51 27034214241144832;1886838\
    950911 -50 27034214239047680;-2733688639321 -51 27034214232752640;3033076383135 -50 270342\
    14230659072;5218299246569 -50 27025993950593024;1895125877921 -50 27025993948467200;-60030\
    72058985 -50 27025993940107264;5812128146699 -49 27025993814249472;-2815665334477 -49 2702\
    5993805889536;-2101047921713 -50 27025993747140608;16713594943955 -51 27025993738780672;29\
    3512647867 -47 27025993671671808;-457559603655 -48 27025719343186432;-516386499967 -50 270\
    25719338995712;-5662953967873 -51 27025719208968704;-795788315359 -48 27025719204777984;36\
    09942336295 -51 27025719137669120;19846892011847 -51 27025719007674368;5627803339357 -50 2\
    7025719007642112;2937789847767 -49 27025719005577216;-7396105848389 -51 27025719003480064;\
    -5516022888261 -51 27025719003451392;2572559412719 -50 27025718999285760;-2125275062241 -5\
    1 27025718997188608;-3058531433375 -51 27025718995091456;863523283805 -51 2702571899299430\
    4;-228093155875 -47 27025718936342528;11735434632653 -51 27025718925885440;10855291122673 \
    -51 27025718806315520;3736616622541 -51 27025718802124800;-3916893619143 -50 2702571879376\
    4864;-3385837745353 -51 27025718791667712;-765352469243 -51 27025427218301440;137892737245\
    79 -51 27025427212013568;5709174032003 -51 27025427151192576;-4022749990741 -50 2702542714\
    4904704;5097650402379 -51 27025427077795840;-5106266702531 -50 27025427010686976;293880450\
    9177 -51 27025426876469248;10337647017795 -51 27025426748539392;-171697616661 -46 27025426\
    742251520;3322567659653 -50 27023794860228608;-6011458942195 -51 27023794858102784;8168274\
    310203 -51 27023794856005632;3610082392097 -51 27023794849742848;-14436621262275 -51 27023\
    794847645696;-4205372472969 -51 27023794721787904;-2108766271365 -49 27023794713427968;-12\
    02623843699 -51 27023794646319104;-9572711403137 -51 27023245372821504;-1314573276309 -51 \
    27023245368627200;-6228756495543 -50 27023245234409472;3388461752021 -51 27023245167300608\
    \x3b-2816219675133 -49 27023245104414720;1806290588965 -50 27023245100220416;107716233175\
    3 -48 27023245100191744;10560613046523 -51 27023245096026112;-3704628875451 -50 2702324509\
    3928960;44285514405 -45 27023245091831808;441274279025 -49 27023244965974016;-138086243499\
    1 -48 27023244898865152;3956673578875 -50 22518545961197568;-1713325657229 -49 22518545961\
    193984;-1631820725271 -50 22518545961193480;-9979949933629 -51 22518545961193473;746236918\
    13 -48 22518545959096832;5659234143197 -51 22518545959093248;-5752327424285 -51 2251854595\
    9092744;-2221753699739 -49 22518545959092737;6723099860829 -50 22518545952808960;440034800\
    69 -51 22518545952805376;368780199927 -46 22518545952804872;-156816409339 -50 225185459528\
    04865;2689056858245 -51 22518545824879104;-5584907031551 -51 22518545824875520;-3660351962\
    735 -49 22518545824875072;-460276774087 -51 22518545824875016;-6981872767519 -51 225185458\
    24875009;25199876178563 -51 22518545818587648;2942415530835 -51 22518545818587200;72104036\
    89465 -51 22518545818587144;6682676333357 -50 22518545818587137;2433456910107 -50 22518545\
    751478784;-15987061226119 -51 22518545751478280;124127617369 -48 22518545751478273"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 14 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ)
    orbit (14 : Fin 376) 14 362 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (14 : Fin 376)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (14 : Fin 376) 14 64 298 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (14 : Fin
      376) 78 64 234 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (14 : Fin
      376) 142 64 170 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (14 : Fin
      376) 206 64 106 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (14 : Fin
      376) 270 64 42 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq, part320_eq]

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 14 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 14 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows014Count001
end
end

/- ENReplay.Coefficients.BlockSource347UpperRows015Count001 -/
section
section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows015Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 15 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "28380429544715 -52 2297;197802615\
    2931 -51 2298;-1397616949671 -49 2299;15785531296279 -51 2300;-12246206223735 -51 2299;-142140\
    7969333 -49 2300;15326137183491 -51 2301;588219455737 -47 2302;155075161661 -51 2303;138825302\
    7769 -51 2304;431931320035 -49 909;-2754520542803 -51 1139;-1434637810389 -50 2305;-1817292555\
    33 -45 2306;1782777817837 -51 2305;2765025581743 -51 2306;1328526417193 -50 2307;1139264195992\
    1 -51 2308;5293265273177 -51 1375;-4513512482567 -51 1735;2607540512241 -51 1375;-463692809294\
    1 -51 1735;13345190860865 -51 2087;-2335675405031 -50 2309;-6917431735517 -50 2310;13921098389\
    61 -51 2311;903268492375 -50 2312;1255791990771 -50 2313;5244758390389 -51 2314;2562293103721 \
    -51 2314;-433424936891 -49 2315;5392249450379 -51 2316;-1461142740503 -48 2317;4911694343689 -\
    51 2317;-4090435049191 -51 2318;740346046313 -50 2319;4998352657973 -51 2320;11457709792071 -5\
    1 2321;-2376016638939 -51 2322;769414642565 -49 2323;-13412379622773 -51 2324;5906934078789 -5\
    1 2325;70307455905 -50 2326;923615503307 -51 2327;1896291221091 -49 2328;-2107678608057 -51 23\
    29;270737601993 -48 2330;-2698532436623 -51 2331;-1352223469153 -50 2332;-2535932335539 -49 23\
    33;245531492399 -46 2334;-628528985769 -49 2335;-209393034191 -49 2336;-11953604889925 -51 233\
    7;-20563276402379 -51 2338;-1791878747429 -49 2339;6061136657925 -51 2340;-2319037496117 -50 2\
    341;-1438080947817 -51 2342;-776250928915 -49 2343;-2511273292523 -51 2344;-5271115290821 -50 \
    2345;-676066647355 -49 2346;7433438607935 -51 2347"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (15 : Fin 376) 15 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (15 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (15 : Fin 376)) 4503599627370496 true 15 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-13888415641821 -51 2348;3859\
    155719737 -50 2349;-8586742874369 -51 2350;3777382570943 -50 2351;-1759997039087 -51 2352;\
    -2909029717043 -51 2353;1438748094425 -51 2354;-2590623485455 -49 2355;15400564533533 -51 \
    2356;-1311190722833 -51 2357;442274765939 -49 2358;2999145753249 -51 2359;149813818129 -5\
    1 2360;-1729464837627 -51 2361;1421353305151 -49 2362;3189406497827 -51 2363;-22707243619 \
    -46 2364;-527915740683 -47 2365;4314207138569 -51 2366;-693311157985 -49 2367;-31580124882\
    71 -50 2368;-807029673009 -50 2321;-3352282771305 -51 2322;1651874349733 -49 2325;60603050\
    993 -49 2326;376456053651 -49 2323;-6620948481657 -51 2324;-3959101839501 -51 2327;2132499\
    138641 -50 2328;8684718059387 -51 2331;-730870427805 -50 2332;-11037725554337 -50 2329;-46\
    10222432397 -51 2330;-521929944407 -49 2333;9382929743131 -51 2334;4151999035211 -51 2335;\
    369717031139 -50 2336;7341613304123 -51 2337;619689693737 -50 2338;-544880071047 -48 2340;\
    4084285304551 -50 2339;320754721779 -48 2341;1149097622261 -51 2342;-7763474930323 -51 234\
    4;-4053128349391 -51 2343;9534358593469 -51 2345;-1955934021827 -51 2346;-86757835479 -48 \
    2347;204394181625 -50 2348;4370507702633 -50 2350;4595540232631 -49 2349;115078504109 -50 \
    2351;-2340738285945 -51 2353;44144241767 -47 2352;737579779587 -48 2354;-3217005888585 -5\
    0 2355;-6499195631 -43 2356;493815272983 -48 2357;-3073033417905 -51 2358;1213920823067 -5\
    0 2360;-1118025807035 -50 2359;-4020198345011 -51 2361;3025370635975 -51 2362;38084856510\
    9 -49 2364"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (15 : Fin 376) 79 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (15 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (15 : Fin 376)) 4503599627370496 true 79 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-5846521620745 -50 2363;-30719270\
    57051 -51 2365;9544769786893 -51 2366;2106699592439 -49 2367;3158214434325 -50 2368;-151369473\
    6345 -50 2369;-1536503288113 -50 2370;-11585836018193 -51 2370;6950631859577 -51 2371;64672258\
    98505 -51 2372;1661626547383 -50 2372;2541152544367 -50 2373;-5420493349263 -51 2374;-11630764\
    171653 -51 2375;1473829744427 -51 2375;-1918834460309 -49 2376;5069768334305 -50 2377;11029656\
    30129 -51 2377;4640064295441 -51 2378;347604849187 -49 2379;44467784349 -45 2380;-267076295467\
    3 -49 2380;15431856405091 -51 2381;-3074915600119 -51 2382;6375006991139 -51 2383;641933096456\
    9 -51 2383;4531028818659 -50 2384;-3978345962295 -50 2385;3588680522563 -50 2385;-366396429983\
    3 -51 2386;-1674751296947 -50 2387;-688730920843 -49 2387;14249278263949 -51 2388;-32197063702\
    95 -50 2389;-4557480962003 -51 2390;2871361186929 -50 2391;-1923586731133 -51 2391;-2490164157\
    107 -50 2392;6189388707833 -51 2393;-513284915575 -51 2393;2127346938117 -50 2394;-13328867400\
    87 -51 2395;6310576710119 -50 2396;-937804597689 -48 2396;3345636627491 -49 2397;-477665582977\
    5 -50 2398;-1023356494127 -50 2399;-5986896617421 -51 2400;-10184323226805 -51 2400;-472659273\
    4101 -51 2401;-8499355470667 -51 2402;359399701817 -51 2403;16143437708513 -51 2404;-227783022\
    2541 -50 2403;8751244289297 -51 2404;2390276486025 -50 2405;-4046827743515 -50 2406;1475048701\
    077 -50 2407;-857524071559 -47 2408;6351351878859 -50 2407;-7141800259399 -51 2408;5276319264\
    3 -50 2409;-4778509645849 -51 2410;-14920846155955 -51 2411"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (15 : Fin 376) 143 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (15 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (15 : Fin 376)) 4503599627370496 true 143 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "7611792398893 -51 2412;3163449427\
    989 -50 2413;3193317386333 -51 2414;-9633654785061 -51 2415;-4392808703525 -51 2415;8038907199\
    181 -51 2416;-1769431553133 -48 2417;-1768713007515 -51 2418;-917773472929 -50 2418;-388112592\
    213 -49 2419;-1248583368561 -48 2420;-119922474565 -49 2421;-3445162892759 -50 2422;3882513828\
    65 -48 2423;52713683349 -48 2423;-1396977472543 -50 2424;2102054376757 -49 2425;-790029183616\
    5 -50 2425;4621808741821 -49 2426;2005239953219 -49 2427;940202527499 -50 2428;6478778255529 -\
    50 2429;3550663172467 -50 2430;-5780107438863 -50 2431;-6294149196171 -50 2431;-1041411935743 \
    -51 2432;-229301753315 -50 2433;-12523539646601 -51 2434;3236387789903 -51 2434;-874033401461\
    1 -51 2435;-6527318394871 -51 2436;-15723540227583 -51 2437;1020462154583 -48 2438;-2251190660\
    909 -50 2439;6854811746773 -51 2440;-3027655489941 -50 2441;-6747991940377 -51 2442;5020685081\
    055 -51 2443;-1428402606063 -51 2444;-876675269357 -51 2445;-4706111367895 -50 2446;6877238407\
    423 -50 2447;-30652835733 -47 2448;11208666693837 -51 2449;-2092077382349 -50 2450;-2974215247\
    091 -51 2451;1385549123957 -50 2452;1593405860121 -49 2453;4567228246919 -50 2454;-8830253935 \
    -43 2455;12303269545119 -51 2456;1299760192435 -48 2457;-2254861909085 -50 2458;2534662194547 \
    -51 2459;-777705031765 -51 2460;-1029830413363 -50 2461;6278857708285 -51 2462;1887899796221 -\
    51 2463;-8109352387359 -51 2464;-3470818662169 -50 2465;3077203352367 -50 2466;4362300511859 -\
    51 2467;3486333207011 -49 2468;16857247111629 -51 2469"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (15 : Fin 376) 207 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (15 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (15 : Fin 376)) 4503599627370496 true 207 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-2619124566435 -50 2470;-15741233\
    32179 -50 2471;-679281348691 -50 2472;-2080464260803 -49 2473;2825119320341 -50 2474;523703019\
    599 -48 2475;3740794784187 -51 2476;188237768337 -49 2477;-817854652645 -49 2478;-158365594758\
    5 -50 2479;22864508715 -49 2480;6710714815215 -50 2481;698163596427 -48 2482;-1192227147625 -5\
    0 2439;-2216606556227 -50 2441;1997027408677 -48 2440;-1304412276833 -51 2442;-1463229115249 -\
    50 2444;1741948860499 -51 2443;7426004757493 -51 2445;1244593095831 -50 2446;-8443051478613 -5\
    1 2447;4730984292945 -51 2448;984444585173 -50 2449;-9074139208831 -51 2451;289261042915 -51 2\
    450;2578300993075 -51 2452;1596284018957 -51 2453;-5632115069887 -51 2455;-1900746530433 -50 2\
    454;-3668893949381 -50 2456;631565132715 -49 2457;4712554689287 -50 2458;9350177053215 -51 245\
    9;-6245963760433 -51 2460;-9322285380599 -51 2462;4985513621899 -50 2461;2337568523247 -51 246\
    3;7740183139487 -51 2465;-3246755315825 -50 2464;-1696403247023 -50 2466;3239760834911 -50 246\
    7;-1749302722465 -50 2468;1299998470857 -49 2469;-2298717534051 -50 2470;-4832419380531 -51 24\
    71;-3057656897069 -51 2473;-2428893907619 -50 2472;766550556037 -48 2474;-4624650340223 -51 24\
    75;9071318793343 -51 2477;-347240663781 -48 2476;-852782401647 -50 2478;-11947146414199 -51 24\
    79;-3570833284311 -51 2480;-1727641944945 -50 2481;2419689839265 -50 2482;2671533091357 -51 24\
    83;2852930764107 -50 2484;-916122590685 -50 2484;-5731949703883 -51 2485;-5398815652707 -51 24\
    86;-6678348578023 -50 2486;-10661757344541 -51 2487"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (15 : Fin 376) 271 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (15 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (15 : Fin 376)) 4503599627370496 true 271 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "645518076677 -50 2488;-1745613078\
    407 -51 2489;2996700076231 -51 2489;3720698078685 -50 2490;579284641199 -50 2491;328983137962\
    1 -50 2492;1255559019867 -49 2492;-2220015042947 -50 2493;-6528509495567 -51 2494;-97624867846\
    7 -51 2495;-3352036434147 -51 2495;-6975127566905 -51 2496;-7070281903361 -51 2497;26621386272\
    41 -51 2498;-3454083375333 -51 2498;-14825954715 -48 2499;-10935196559265 -51 2500;-1266950506\
    6333 -51 2501;-241960218825 -47 2501;2591956745919 -51 2502;18126432053 -51 2503;-238233191817\
    5 -49 2503;-263758381607 -50 2504;47313974855 -45 2505;-6968762824721 -51 2506;6102596466875 -\
    50 2507;-4202245134429 -50 2507;2292477128973 -49 2508;-1567472058329 -51 2509;4497586332383 -\
    51 2510;5235290400267 -50 2510;5853668924775 -51 2511;-2523531034673 -51 2512;-3737253078071 -\
    50 2513;7664946959923 -51 2513;5242005404985 -51 2514;-511081881315 -49 2515;2589722018161 -5\
    0 2516;3160952529811 -50 2517;305443251497 -50 2517;2548846391477 -49 2518"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (15 : Fin 376) 335 41 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (15 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (15 : Fin 376)) 4503599627370496 true 335 41 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "2548846391477 -49 2518;866598\
    945327 -48 2517;2589722018161 -50 2516;-511081881315 -49 2515;5242005404985 -51 2514;190440803\
    781 -51 2513;-2523531034673 -51 2512;5853668924775 -51 2511;14968167132917 -51 2510;-156747205\
    8329 -51 2509;2292477128973 -49 2508;950175666223 -49 2507;-6968762824721 -51 2506;4731397485\
    5 -45 2505;-263758381607 -50 2504;-9511201240647 -51 2503;2591956745919 -51 2502;-165408685675\
    33 -51 2501;-10935196559265 -51 2500;-14825954715 -48 2499;-197986187023 -49 2498;-70702819033\
    61 -51 2497;-6975127566905 -51 2496;-2164142556307 -50 2495;-6528509495567 -51 2494;-222001504\
    2947 -50 2493;5800949419355 -50 2492;579284641199 -50 2491;3720698078685 -50 2490;19548234341 \
    -45 2489;645518076677 -50 2488;-10661757344541 -51 2487;-18755512808753 -51 2486;-573194970388\
    3 -51 2485;968404086711 -49 2484;2671533091357 -51 2483;5212344224973 -50 2482;2491536435135 -\
    49 2481;-3479375249451 -51 2480;-15114458309369 -51 2479;-2488491706937 -50 2478;982426986669\
    1 -51 2477;962869473939 -51 2476;-435026183431 -51 2475;5891321544489 -50 2474;-1137951394028\
    1 -51 2473;-1554087628155 -49 2472;-7980666044889 -51 2471;-2458921050243 -49 2470;22057240995\
    057 -51 2469;5223363691557 -50 2468;10841822181681 -51 2467;10787500823 -43 2466;798545815149 \
    -51 2465;-14602863019009 -51 2464;1056367079867 -49 2463;-1521713836157 -50 2462;494460401067 \
    -47 2461;-3511834396099 -50 2460;5942419623881 -50 2459;1228846390101 -49 2458;3231085517585 -\
    49 2457;4965481646357 -51 2456;-7892660077247 -51 2455;1333240858243 -49 2454;7969907459441 -5\
    1 2453;5349399240989 -51 2452;-6024177227961 -50 2451;-3894893721783 -51 2450;13177555864183 -\
    51 2449;4240538921217 -51 2448;5311425336233 -51 2447;-54086223001 -44 2446;818666186017 -48 2\
    445;-4354860836561 -51 2444;3381316970777 -50 2443;-4026202108605 -50 2442;-655532755771 -47 2\
    441;22831031016189 -51 2440;-1721708904267 -49 2439;1020462154583 -48 2438;-15723540227583 -5\
    1 2437;-6527318394871 -51 2436;-8740334014611 -51 2435;-4643575928349 -50 2434;-229301753315 -\
    50 2433;-1041411935743 -51 2432;-6037128317517 -49 2431;3550663172467 -50 2430;6478778255529 -\
    50 2429;940202527499 -50 2428;2005239953219 -49 2427;4621808741821 -49 2426;-3696183082651 -5\
    0 2425;-1396977472543 -50 2424;220482533107 -47 2423;-3445162892759 -50 2422;-119922474565 -4\
    9 2421;-1248583368561 -48 2420;-388112592213 -49 2419;-3604259953373 -51 2418;-1769431553133 -\
    48 2417;8038907199181 -51 2416;-7013231744293 -50 2415;3193317386333 -51 2414;3163449427989 -5\
    0 2413;7611792398893 -51 2412;-14920846155955 -51 2411;-4778509645849 -51 2410;52763192643 -5\
    0 2409;-20862185404343 -51 2408;244575018123 -45 2407;-4046827743515 -50 2406;2390276486025 -5\
    0 2405;12447340998905 -50 2404;-4196260743265 -51 2403;-8499355470667 -51 2402;-4726592734101 \
    -51 2401;-8085609922113 -50 2400;-1023356494127 -50 2399;-4776655829775 -50 2398;334563662749\
    1 -49 2397;2559358319363 -50 2396;-1332886740087 -51 2395;2127346938117 -50 2394;283805189612\
    9 -50 2393;-2490164157107 -50 2392;3819135642725 -51 2391;-4557480962003 -51 2390;-32197063702\
    95 -50 2389;14249278263949 -51 2388;-3052213138633 -50 2387;-3663964299833 -51 2386;-974163599\
    33 -48 2385;4531028818659 -50 2384;3198584488927 -49 2383;-3074915600119 -51 2382;154318564050\
    91 -51 2381;-1959278405089 -49 2380;347604849187 -49 2379;4640064295441 -51 2378;1124250229873\
    9 -51 2377;-1918834460309 -49 2376;-5078467213613 -50 2375;-5420493349263 -51 2374;25411525443\
    67 -50 2373;9790478993271 -51 2372;6950631859577 -51 2371;-14658842594419 -51 2370;-1513694736\
    345 -50 2369;100973027 -49 2368;706694217227 -48 2367;6929488462731 -50 2366;-11518578907979 -\
    51 2365;199190616157 -49 2364;-8503636743663 -51 2363;8710783856579 -51 2362;-2874831591319 -5\
    0 2361;2577655464263 -51 2360;763094139179 -51 2359;-1303934354149 -51 2358;2639331461031 -51 \
    2357;13736770451997 -51 2356;-8398252859495 -50 2355;7339386331121 -51 2354;-1312442000747 -4\
    9 2353;-1053689170815 -51 2352;973115268763 -48 2351;154272530897 -51 2350;13050236184999 -50 \
    2349;-13479627278571 -51 2348;6739375924103 -51 2347;-4660200611247 -51 2346;-1007871988173 -5\
    1 2345;-5137374111423 -50 2344;-7158132065051 -51 2343;-72245831389 -49 2342;-1036018609001 -5\
    0 2341;1702096089549 -51 2340;500527809693 -50 2339;-19323897014905 -51 2338;-2305995792901 -5\
    0 2337;-49069037243 -50 2336;1637883092135 -51 2335;17239937499899 -51 2334;-1528931139973 -4\
    8 2333;-1041546948479 -49 2332;1496546405691 -49 2331;-2444321616453 -51 2330;-24183129716731 \
    -51 2329;5925081580823 -50 2328;-1517743168097 -50 2327;191513557891 -50 2326;12514431477721 -\
    51 2325;-10016664052215 -50 2324;143233837027 -46 2323;-1432074852561 -49 2322;9843650446053 -\
    51 2321;4998352657973 -51 2320;740346046313 -50 2319;-4090435049191 -51 2318;-6777447580335 -5\
    1 2317;5392249450379 -51 2316;-433424936891 -49 2315;3903525747055 -50 2314;1255791990771 -50 \
    2313;903268492375 -50 2312;1392109838961 -51 2311;-6917431735517 -50 2310;-2335675405031 -50 2\
    309;11392641959921 -51 2308;1328526417193 -50 2307;-8865646772369 -51 2306;-1086497802941 -51 \
    2305;1388253027769 -51 2304;155075161661 -51 2303;588219455737 -47 2302;15326137183491 -51 230\
    1;10099899418947 -51 2300;-17836674022419 -51 2299;1978026152931 -51 2298;28380429544715 -52 2\
    297;13345190860865 -51 2087;-2287610143877 -49 1735;3950402892709 -50 1375;-2754520542803 -51 \
    1139;431931320035 -49 909"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2589722018161 -50 50330767;5242005404\
    985 -51 50330765;190440803781 -51 50330763;2548846391477 -49 50330761;5853668924775 -51 50\
    330756;866598945327 -48 50330697;14968167132917 -51 50330692;-511081881315 -49 50330665;-1\
    567472058329 -51 50330660;-2523531034673 -51 50330628;-6968762824721 -51 50329743;-2637583\
    81607 -50 50329741;-9511201240647 -51 50329739;2292477128973 -49 50329737;2591956745919 -5\
    1 50329732;950175666223 -49 50329673;-16540868567533 -51 50329668;47313974855 -45 50329641\
    \x3b-10935196559265 -51 50329636;-7070281903361 -51 50265231;-6975127566905 -51 50265229;-\
    2164142556307 -50 50265227;-14825954715 -48 50265225;-197986187023 -49 50265223;-222001504\
    2947 -50 50265220;5800949419355 -50 50265156;579284641199 -50 50265124;-6528509495567 -51 \
    50265092;645518076677 -50 50264207;-10661757344541 -51 50264205;-18755512808753 -51 502642\
    03;3720698078685 -50 50264201;19548234341 -45 50264199;-5731949703883 -51 50264196;9684040\
    86711 -49 50264132;2671533091357 -51 50264100;-3479375249451 -51 50068623;-2488491706937 -\
    50 50068621;9824269866691 -51 50068620;962869473939 -51 50068619;5212344224973 -50 5006861\
    7;2491536435135 -49 50068615;-15114458309369 -51 50068614;5891321544489 -50 50068612;-1137\
    9513940281 -51 50068580;-1554087628155 -49 50068548;-7980666044889 -51 50068516;-435026183\
    431 -51 50068484;5223363691557 -50 50067599;10787500823 -43 50067597;798545815149 -51 5006\
    7596;-14602863019009 -51 50067595;-2458921050243 -49 50067593;22057240995057 -51 50067591;\
    10841822181681 -51 50067590;1056367079867 -49 50067588;-1521713836157 -50 50067556;4944604\
    01067 -47 50067524;-3511834396099 -50 50067492;3231085517585 -49 50003087;4965481646357 -5\
    1 50003085;-7892660077247 -51 50003084;1333240858243 -49 50003083;5942419623881 -50 500030\
    81;1228846390101 -49 50003079;5349399240989 -51 50003076;-6024177227961 -50 50003044;-3894\
    893721783 -51 50003012;13177555864183 -51 50002980;7969907459441 -51 50002948;-5408622300\
    1 -44 50002063;818666186017 -48 50002061;-4354860836561 -51 50002060;3381316970777 -50 500\
    02059;4240538921217 -51 50002057;5311425336233 -51 50002055;-4026202108605 -50 50002052;-6\
    55532755771 -47 50002020;22831031016189 -51 50001988;-1721708904267 -49 50001956;-15723540\
    227583 -51 49937551;-8740334014611 -51 49937549;-4643575928349 -50 49937547;1020462154583 \
    -48 49937545;-6527318394871 -51 49937542;-1041411935743 -51 49937540;-6037128317517 -49 49\
    937476;3550663172467 -50 49937444;-229301753315 -50 49937412;940202527499 -50 49936527;462\
    1808741821 -49 49936525;-3696183082651 -50 49936523;6478778255529 -50 49936521;20052399532\
    19 -49 49936518;-1396977472543 -50 49936516;220482533107 -47 49936452;-3445162892759 -50 4\
    9936420;-1248583368561 -48 49872015;-388112592213 -49 49872013;-3604259953373 -51 49872011\
    \x3b-119922474565 -49 49872009;8038907199181 -51 49872004;-7013231744293 -50 49871940;3193\
    317386333 -51 49871908;-1769431553133 -48 49871876;7611792398893 -51 49870991;-47785096458\
    49 -51 49870989;-20862185404343 -51 49870987;3163449427989 -50 49870985;-4046827743515 -5\
    0 49870980;12447340998905 -50 49870916;-8499355470667 -51 49870884;-1023356494127 -50 4980\
    6479;3345636627491 -49 49806477;2559358319363 -50 49806475;-8085609922113 -50 49806471;-47\
    76655829775 -50 49806470;2127346938117 -50 49806468;2838051896129 -50 49806404;-2490164157\
    107 -50 49806341;-1332886740087 -51 49806340;-4557480962003 -51 49804463;3819135642725 -5\
    1 49804459;14249278263949 -51 49804458;-3052213138633 -50 49804455;-3219706370295 -50 4980\
    4454;-3663964299833 -51 49804453;-97416359933 -48 49804357;4531028818659 -50 49804293;-307\
    4915600119 -51 49740943;15431856405091 -51 49740941;-1959278405089 -49 49740939;3198584488\
    927 -49 49740935;4640064295441 -51 49740932;11242502298739 -51 49740868;-1918834460309 -4\
    9 49740805;347604849187 -49 49740804;-5420493349263 -51 49738927;-5078467213613 -50 497389\
    23;2541152544367 -50 49738922;9790478993271 -51 49738919;6950631859577 -51 49738917;-14658\
    842594419 -51 49738821;-1513694736345 -50 49738757;2589722018161 -50 49282191;154373909708\
    93 -51 49282185;7123232366397 -51 49282183;-511081881315 -49 49282182;5853668924775 -51 49\
    282180;14968167132917 -51 49282116;-2045501546501 -50 49282052;-6968762824721 -51 49280143\
    \x3b2292477128973 -49 49280141;950175666223 -49 49280139;-263758381607 -50 49280137;-95112\
    01240647 -51 49280135;47313974855 -45 49280134;2591956745919 -51 49280132;-16540868567533 \
    -51 49280068;-10935196559265 -51 49280004;-7070281903361 -51 49216655;-7093735204625 -51 4\
    9216649;-2560114930353 -50 49216647;-2220015042947 -50 49216644;5800949419355 -50 49216580\
    \x3b-5369940213169 -51 49216516;645518076677 -50 49214607;3720698078685 -50 49214605;19548\
    234341 -45 49214603;-10661757344541 -51 49214601;-18755512808753 -51 49214599;-57319497038\
    83 -51 49214596;968404086711 -49 49214532;2671533091357 -51 49214468;706694217227 -48 4561\
    2207;100973027 -49 45612203;-11518578907979 -51 45612202;199190616157 -49 45612200;-850363\
    6743663 -51 45612199;6929488462731 -50 45612198;-2874831591319 -50 45612197;2577655464263 \
    -51 45612133;763094139179 -51 45612101;8710783856579 -51 45612069;-1303934354149 -51 45612\
    037;13736770451997 -51 45610159;2639331461031 -51 45610155;7339386331121 -51 45610154;-131\
    2442000747 -49 45610152;-1053689170815 -51 45610151;-8398252859495 -50 45610150;9731152687\
    63 -48 45610149;154272530897 -51 45610085;13050236184999 -50 45610053;-13479627278571 -51 \
    45609989;-4660200611247 -51 45546671;6739375924103 -51 45546667;-1007871988173 -51 4554666\
    6;-5137374111423 -50 45546664;-7158132065051 -51 45546663;-1036018609001 -50 45546661;1702\
    096089549 -51 45546597;500527809693 -50 45546565;-72245831389 -49 45546533;-1932389701490\
    5 -51 45546501;-49069037243 -50 45544623;-2305995792901 -50 45544619;17239937499899 -51 45\
    544618;-1041546948479 -49 45544616;-2444321616453 -51 45544615;5925081580823 -50 45544613;\
    191513557891 -50 45544549;-10016664052215 -50 45544517;-1432074852561 -49 45544453;5212344\
    224973 -50 45087855;-3479375249451 -51 45087853;2491536435135 -49 45087851;9824269866691 -\
    51 45087849;-2488491706937 -50 45087848;-15114458309369 -51 45087847;962869473939 -51 4508\
    7846;-11379513940281 -51 45087844;5891321544489 -50 45087843;-435026183431 -51 45087780;-1\
    554087628155 -49 45087779;-7980666044889 -51 45087747;-2458921050243 -49 45083759;52233636\
    91557 -50 45083757;22057240995057 -51 45083755;798545815149 -51 45083753;10787500823 -43 4\
    5083752;10841822181681 -51 45083751;-14602863019009 -51 45083750;-1521713836157 -50 450837\
    48;1056367079867 -49 45083747;494460401067 -47 45083683;-3511834396099 -50 45083651;594241\
    9623881 -50 44956751;-7892660077247 -51 44956749;4965481646357 -51 44956747;3231085517585 \
    -49 44956745;1228846390101 -49 44956744;1333240858243 -49 44956742;-6024177227961 -50 4495\
    6740;7969907459441 -51 44956739;5349399240989 -51 44956738;13177555864183 -51 44956675;-38\
    94893721783 -51 44956674;4240538921217 -51 44948559;-4354860836561 -51 44948557;8186661860\
    17 -48 44948555;-54086223001 -44 44948553;5311425336233 -51 44948552;3381316970777 -50 449\
    48550;-655532755771 -47 44948548;-4026202108605 -50 44948546;-1721708904267 -49 44948514;2\
    2831031016189 -51 44948482;4998352657973 -51 43515055;-4090435049191 -51 43515050;-6777447\
    580335 -51 43515047;740346046313 -50 43515046;-433424936891 -49 43515045;3903525747055 -5\
    0 43514949;5392249450379 -51 43514917;1255791990771 -50 43514885;903268492375 -50 43513007\
    \x3b-2335675405031 -50 43513002;11392641959921 -51 43512997;-6917431735517 -50 43512970;-2\
    287610143877 -49 43512906;-8865646772369 -51 43512901;-2754520542803 -51 43512837;13882530\
    27769 -51 43449519;588219455737 -47 43449514;10099899418947 -51 43449511;28380429544715 -5\
    2 43449509;1978026152931 -51 43449381;-15723540227583 -51 42990639;1020462154583 -48 42990\
    637;-6527318394871 -51 42990633;-4643575928349 -50 42990631;-8740334014611 -51 42990630;-2\
    29301753315 -50 42990628;-6037128317517 -49 42990626;-1041411935743 -51 42990625;355066317\
    2467 -50 42990593;940202527499 -50 42974255;6478778255529 -50 42974253;2005239953219 -49 4\
    2974249;-3696183082651 -50 42974247;4621808741821 -49 42974246;220482533107 -47 42974242;-\
    1396977472543 -50 42974241;-3445162892759 -50 42974209;-569310401015 -46 40893579;33456366\
    27491 -49 40893577;-554324377603 -48 40893574;2127346938117 -50 40893572;4343217052171 -5\
    1 40893476;-2490164157107 -50 40893444;3819135642725 -51 40885388;-4557480962003 -51 40885\
    387;14249278263949 -51 40885385;-3219706370295 -50 40885384;-3052213138633 -50 40885382;-3\
    663964299833 -51 40885380;-97416359933 -48 40885284;4531028818659 -50 40885252;31985844889\
    27 -49 40631436;-3074915600119 -51 40631435;15431856405091 -51 40631433;-1959278405089 -4\
    9 40631430;4640064295441 -51 40631428;347604849187 -49 40631396;11242502298739 -51 4063133\
    2;-1918834460309 -49 40631300;-5078467213613 -50 40623244;-5420493349263 -51 40623243;2541\
    152544367 -50 40623241;9790478993271 -51 40623238;6950631859577 -51 40623236;-146588425944\
    19 -51 40623140;-1513694736345 -50 40623108;-1248583368561 -48 40500239;-3604259953373 -5\
    1 40500235;-119922474565 -49 40500233;-388112592213 -49 40500230;-1769431553133 -48 405002\
    28;-7013231744293 -50 40500226;3193317386333 -51 40500225;8038907199181 -51 40500224;76117\
    92398893 -51 40483855;-20862185404343 -51 40483851;3163449427989 -50 40483849;-47785096458\
    49 -51 40483846;12447340998905 -50 40483842;-8499355470667 -51 40483841;-4046827743515 -5\
    0 40483840;1413489407481 -49 7339147;-11518578907979 -51 7339145;7327869695045 -50 7339143\
    \x3b-8503636743663 -51 7339142;-2874831591319 -50 7339140;5644219660421 -50 7339076;763094\
    139179 -51 7339044;-1303934354149 -51 7339012;2639331461031 -51 7330956;13736770451997 -5\
    1 7330955;7339386331121 -51 7330953;-8398252859495 -50 7330952;-1312442000747 -49 7330951;\
    -1053689170815 -51 7330950;973115268763 -48 7330948;154272530897 -51 7330884;1305023618499\
    9 -50 7330852;-13479627278571 -51 7330820;-1007871988173 -51 7076972;-5137374111423 -50 70\
    76971;6739375924103 -51 7076969;-4660200611247 -51 7076967;-7158132065051 -51 7076966;-722\
    45831389 -49 7076964;-1036018609001 -50 7076963;1702096089549 -51 7076931;-19323897014905 \
    -51 7076868;500527809693 -50 7076867;17239937499899 -51 7060588;-1041546948479 -49 7060587\
    \x3b-2305995792901 -50 7060585;-49069037243 -50 7060583;-2444321616453 -51 7060582;5925081\
    580823 -50 7060579;191513557891 -50 7060547;-1432074852561 -49 7060515;-10016664052215 -5\
    0 7060483;4998352657973 -51 3144811;740346046313 -50 3144809;-4090435049191 -51 3144808;-6\
    777447580335 -51 3144806;5392249450379 -51 3144804;-433424936891 -49 3144803;390352574705\
    5 -50 3144739;1255791990771 -50 3144707;903268492375 -50 3128427;-6917431735517 -50 312842\
    5;-2335675405031 -50 3128424;11392641959921 -51 3128419;-2287610143877 -49 3128360;-886564\
    6772369 -51 3128355;-2754520542803 -51 3128323;1388253027769 -51 2620523;588219455737 -47 \
    2620520;10099899418947 -51 2620518;1978026152931 -51 2620516;28380429544715 -52 2620515;15\
    5075161661 -51 27023245104414720;1392109838961 -51 27023245104386048;1637883092135 -51 270\
    23245104382016;-14920846155955 -51 27023245104381960;15326137183491 -51 27023245100220416;\
    13345190860865 -51 27023245100191744;-1528931139973 -48 27023245100187712;52763192643 -50 \
    27023245100187656;-17836674022419 -51 27023245096026112;3950402892709 -50 2702324509599744\
    0;-24183129716731 -51 27023245095993856;1496546405691 -49 27023245095993408;244575018123 -\
    45 27023245095993352;1328526417193 -50 27023245091803136;-1517743168097 -50 27023245091799\
    104;2390276486025 -50 27023245091799048;-1086497802941 -51 27023244957585408;143233837027 \
    -46 27023244957581824;12514431477721 -51 27023244957581376;-4196260743265 -51 270232449575\
    81320;431931320035 -49 27023244890476544;9843650446053 -51 27023244890472512;-472659273410\
    1 -51 27023244890472456"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 15 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ)
    orbit (15 : Fin 376) 15 361 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (15 : Fin 376)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (15 : Fin 376) 15 64 297 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (15 : Fin
      376) 79 64 233 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (15 : Fin
      376) 143 64 169 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (15 : Fin
      376) 207 64 105 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (15 : Fin
      376) 271 64 41 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq, part320_eq]

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 15 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 15 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows015Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows016Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 16 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "31531953183357 -52 2519;326264795\
    869 -48 2520;5579117407743 -51 2521;-152891889537 -50 2520;668308542431 -51 2521;-988705372786\
    1 -51 2522;-3404997928795 -51 2523;-363517037197 -49 2524;-153756023055 -48 2525;-82751920800\
    3 -49 910;11416109561965 -51 1140;-1681142428063 -51 2526;-572222986069 -48 2527;-111023329031\
    59 -51 2526;-9142731953 -46 2527;4732204090531 -50 2528;-833254181079 -49 2529;5831838777155 -\
    51 1376;-9223899818477 -51 1736;-8355521113915 -51 1376;-1435933474183 -48 1736;6669920383625 \
    -51 2088;-5447948137689 -51 2310;-6647639851793 -50 2530;3917623504023 -50 2531;1336228536981 \
    -50 2532;-1354802329457 -51 2533;1814490624405 -50 2534;-1696798243539 -50 2534;-181721111309 \
    -50 2535;-14275657815021 -51 2536;1265484950469 -51 2537;1103014378487 -51 2537;-444201055845\
    1 -50 2538;3726413375499 -51 2539;-1357509368515 -51 2540;-462518076615 -51 2541;871215046217\
    3 -51 2542;-628994671003 -48 2543;-2292076817829 -51 2544;340976598145 -46 2545;2055391902725 \
    -50 2546;-2817610497625 -51 2547;-2902963906643 -51 2548;-2266746511795 -49 2549;-137374584205\
    3 -48 2550;661692555059 -49 2551;-949089636029 -48 2552;-4945558200829 -51 2553;-168281508169\
    3 -49 2554;-6021973217687 -50 2555;-1027168391643 -48 2556;3187892453855 -51 2557;277142807858\
    3 -51 2558;-10241496687939 -50 2559;-7176286806377 -51 2560;111220618793 -50 2561;827965768550\
    9 -51 2562;-5125533384449 -50 2563;-6092388366953 -51 2564;483645417819 -51 2565;312930903479\
    1 -51 2566;903627587321 -48 2567;578239667151 -47 2568"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (16 : Fin 376) 16 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (16 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (16 : Fin 376)) 4503599627370496 true 16 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "3454563661389 -50 2569;1699877726\
    559 -51 2570;14098204064681 -51 2571;-2139483913023 -51 2572;3095325334419 -51 2573;5458682369\
    23 -46 2574;-4742875237931 -51 2575;-3712261880115 -51 2576;-4687878559643 -50 2577;-545479813\
    499 -49 2578;15726515109 -49 2579;2187632330933 -50 2580;-6522018367407 -50 2581;101352160682\
    3 -50 2582;5473008969973 -50 2583;-339690155703 -46 2584;-10952566136545 -51 2585;399995584470\
    7 -51 2586;-1087708665723 -51 2587;12628329346173 -51 2588;12910794653287 -51 2541;-7150904295\
    27 -49 2542;-1297611345929 -51 2545;473007673031 -47 2546;1686201110823 -51 2543;535882019362\
    5 -51 2544;2390929381035 -51 2547;668482543033 -49 2548;-280287998645 -47 2551;1058488785861 -\
    48 2552;13631825650329 -51 2549;1247301508503 -50 2550;1481247497265 -50 2553;-11517748764539 \
    -51 2554;87924425265 -48 2555;-6748055095977 -51 2556;1742711780717 -49 2557;-1260853296333 -5\
    1 2558;-6597352952981 -50 2560;1078166187659 -49 2559;1422555536331 -50 2561;-1880654775747 -4\
    9 2562;144396551289 -47 2564;508858450183 -50 2563;1561161975857 -51 2565;-11808835038739 -51 \
    2566;6224944764635 -51 2567;9492778790361 -51 2568;6978814034049 -51 2570;-6400546570295 -50 2\
    569;8321603297861 -51 2571;-4544589822003 -51 2573;2960686371215 -51 2572;-2445706855993 -50 2\
    574;4832109048183 -51 2575;3495760859029 -51 2576;-4854176555513 -51 2577;10510717509881 -51 2\
    578;6754458134543 -51 2580;-2950691366357 -49 2579;421112568523 -50 2581;3497384604499 -50 258\
    2;7391074321769 -51 2584;2473215717511 -51 2583"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (16 : Fin 376) 80 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (16 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (16 : Fin 376)) 4503599627370496 true 80 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-5452648797261 -51 2585;-75565505\
    98589 -50 2586;-3327333404457 -50 2587;7437401693739 -51 2588;6157979437843 -51 2589;-21679696\
    25167 -51 2590;157595281643 -51 2590;-7003301554271 -50 2591;1861988197261 -51 2592;-821754637\
    5203 -51 2592;609982494545 -51 2593;1190496495885 -49 2594;-4552530761683 -51 2595;-1480714390\
    753 -48 2595;1628531385931 -48 2596;1180364802703 -51 2597;-4341484766219 -50 2597;25264184628\
    47 -51 2598;118056181665 -47 2599;-6630260248605 -50 2600;-7233210106315 -51 2600;410992597531\
    7 -49 2601;1146221043715 -49 2602;630206119607 -47 2603;-3029879234847 -51 2603;-103912925021\
    3 -48 2604;302372614625 -48 2605;-3752657654721 -50 2605;-3022456950459 -50 2606;2191748435868\
    3 -51 2607;-593035287177 -50 2607;9847201519089 -51 2608;2617541909805 -51 2609;6376060445477 \
    -51 2610;-7888650890141 -51 2611;29658617787 -44 2611;2009195467383 -50 2612;1827830605183 -5\
    1 2613;-8624319549227 -51 2613;-898927214695 -48 2614;708809528783 -49 2615;17382088334501 -5\
    1 2616;-11105190614361 -51 2616;8066248729179 -51 2617;-1283734291531 -51 2618;2401833140819 -\
    51 2619;-11741149091575 -51 2620;-4678290687169 -50 2620;-2464085284737 -50 2621;-92630728999\
    3 -49 2622;-16269299408891 -51 2623;31495961089 -48 2624;-3320454970583 -51 2623;520340165542\
    5 -51 2624;-5664894163745 -50 2625;4409762051349 -51 2626;14595381555301 -51 2627;-56851681728\
    73 -51 2628;-6187039938157 -51 2627;-763937869907 -48 2628;13202866570549 -51 2629;-4722520172\
    507 -50 2630;2168141863353 -49 2631;2492693669817 -50 2632"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (16 : Fin 376) 144 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (16 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (16 : Fin 376)) 4503599627370496 true 144 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "180037331229 -46 2633;-113914\
    03951089 -51 2634;-4900191027523 -51 2635;120142279119 -51 2635;69610357607 -46 2636;-4286\
    55219415 -48 2637;-490030183337 -51 2638;-3961194714225 -51 2638;402131017443 -49 2639;242\
    1694431575 -51 2640;220100674645 -48 2641;3157667838091 -50 2642;5353706904797 -51 2643;-5\
    331725850941 -51 2643;-1747734663159 -49 2644;18047089475303 -51 2645;-3344530411805 -51 2\
    645;-225242087911 -51 2646;-1459358842909 -48 2647;4770621499475 -51 2648;1421397673473 -4\
    8 2649;166785982715 -49 2650;-1070685112321 -50 2651;5461314324825 -50 2651;-223738184792\
    7 -51 2652;1501617201759 -51 2653;-2348448683559 -49 2654;179300780037 -47 2654;6059624171\
    211 -51 2655;-297325013831 -48 2656;-983557094367 -48 2657;-186433437759 -48 2658;-1155286\
    66237 -45 2659;-539717681097 -51 2660;-767051202265 -49 2661;-5116329588949 -50 2662;30517\
    50671509 -49 2663;11785827229 -46 2664;-5145865483683 -50 2665;-2173521364405 -50 2666;866\
    0177263627 -51 2667;-8157060245873 -51 2668;-1060007418347 -49 2669;-13890833969707 -51 26\
    70;-1288298096613 -51 2671;-3405927209997 -51 2672;-1244413982127 -51 2673;-5791693958689 \
    -51 2674;-6453360692587 -51 2675;125253989199 -48 2676;2248619477605 -51 2677;-47821006528\
    63 -51 2678;-223389979825 -49 2679;3570463364249 -51 2680;1895565851617 -50 2681;-43561075\
    93833 -51 2682;42557326917 -48 2683;8964538567933 -51 2684;266558170435 -50 2685;-53898317\
    62557 -51 2686;1416772390719 -48 2687;1902076588885 -49 2688;-46937277299 -51 2689;1005283\
    005351 -50 2690"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (16 : Fin 376) 208 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (16 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (16 : Fin 376)) 4503599627370496 true 208 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "9830221620081 -51 2691;1182417616\
    4261 -51 2692;1858408935995 -51 2693;5668258651065 -50 2694;-604965128319 -50 2695;52069450655\
    03 -51 2696;36949743125 -49 2697;-475828081493 -50 2698;16962650223887 -51 2699;511157261789 -\
    50 2700;1582672082811 -49 2701;-1129226421727 -51 2702;-12028737627717 -51 2659;-446152947884\
    1 -51 2661;1625629125691 -51 2660;1730383591847 -50 2662;3684973695925 -50 2664;1245251025433 \
    -49 2663;1624981070329 -49 2665;506022444503 -48 2666;-98548495525 -47 2667;54426613777 -51 26\
    68;-1376568951199 -51 2669;-352787779329 -50 2671;2172670185665 -51 2670;-8845540891967 -50 26\
    72;534759610813 -49 2673;6339542023295 -51 2675;2492153854551 -51 2674;1934733392775 -48 2676;\
    -1548879608691 -51 2677;51318818665 -49 2678;13954264374879 -51 2679;-628546171263 -47 2680;-1\
    263277442131 -50 2682;6135514237555 -51 2681;182144792989 -50 2683;-52214428469 -49 2685;54698\
    00817679 -51 2684;-10056292167513 -51 2686;10682790483689 -51 2687;-229440465261 -50 2688;8315\
    66448539 -51 2689;985601717597 -48 2690;-2704451024763 -51 2691;5156506580625 -51 2693;8104697\
    35625 -48 2692;-4475929026105 -51 2694;-5994213670771 -50 2695;-2027976315155 -50 2697;1045151\
    068233 -48 2696;-97265030215 -46 2698;398258784833 -51 2699;-762967343987 -49 2700;15441757366\
    47 -50 2701;-2750202551279 -51 2702;3651559969313 -51 2703;1664329167975 -51 2704;85326027393\
    5 -48 2704;-8918519379483 -51 2705;-3168934768083 -50 2706;3039785740673 -51 2706;-10055418527\
    083 -51 2707;22780622717 -45 2708"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (16 : Fin 376) 272 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (16 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (16 : Fin 376)) 4503599627370496 true 272 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "-1703260176663 -51 2709;-70859745\
    1115 -48 2709;-815356697525 -50 2710;5612703901541 -51 2711;-399327334075 -51 2712;32951669566\
    97 -50 2712;-6199427715495 -50 2713;7873169585 -51 2714;1082800550931 -49 2715;-381629559943 -\
    47 2715;-1745256151069 -50 2716;-98477874823 -47 2717;1305527284863 -50 2718;-923194294815 -5\
    0 2718;5164796820637 -51 2719;-4247386233185 -50 2720;4159309809035 -51 2721;-445935137737 -5\
    1 2721;474018465953 -51 2722;4086280443151 -51 2723;-9373602291581 -51 2723;-1368033106175 -5\
    0 2724;-7243947616473 -51 2725;11436861115665 -51 2726;9426315622049 -51 2727;-7552827444137 -\
    51 2727;10794154732479 -51 2728;-5349960875999 -51 2729;808227738337 -51 2730;1095250018029 -5\
    1 2730;-184536126477 -51 2731;-2156804762551 -48 2732;-17973405902319 -51 2733;-3305182026667 \
    -51 2733;-11682977781049 -51 2734;-4259747519891 -51 2735;-9226844581585 -51 2736;-1190292814\
    5 -51 2737;-172377212387 -47 2737;-3725608047073 -50 2738"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (16 : Fin 376) 336 40 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (16 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (16 : Fin 376)) 4503599627370496 true 336 40 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-3725608047073 -50 2738;-\
    2769938326337 -51 2737;-9226844581585 -51 2736;-4259747519891 -51 2735;-11682977781049 -5\
    1 2734;-10639293964493 -50 2733;-2156804762551 -48 2732;-184536126477 -51 2731;95173887818\
    3 -50 2730;-5349960875999 -51 2729;10794154732479 -51 2728;234186022239 -48 2727;114368611\
    15665 -51 2726;-7243947616473 -51 2725;-1368033106175 -50 2724;-2643660924215 -50 2723;474\
    018465953 -51 2722;1856687335649 -50 2721;-4247386233185 -50 2720;5164796820637 -51 2719;1\
    1947905939 -45 2718;-98477874823 -47 2717;-1745256151069 -50 2716;-443717688841 -49 2715;7\
    873169585 -51 2714;-6199427715495 -50 2713;6191006579319 -51 2712;5612703901541 -51 2711;-\
    815356697525 -50 2710;-7372039785583 -51 2709;22780622717 -45 2708;-10055418527083 -51 270\
    7;-3298083795493 -51 2706;-8918519379483 -51 2705;8490411359455 -51 2704;3651559969313 -5\
    1 2703;-1939714486503 -50 2702;4709519902269 -50 2701;-1014777426185 -50 2700;108505681304\
    5 -47 2699;-2032068564933 -50 2698;-1954076828905 -50 2697;13568153611367 -51 2696;-329958\
    9399545 -49 2695;6860588276025 -51 2694;1753728879155 -49 2693;18307934049261 -51 2692;356\
    2885297659 -50 2691;4947689875739 -50 2690;98078646405 -48 2689;3574712712509 -50 2688;220\
    16969609441 -51 2687;-7723061965035 -50 2686;162129313497 -50 2685;3608584846403 -49 2684;\
    352374100657 -50 2683;-6882662478095 -51 2682;9926645940789 -51 2681;-6486275375959 -51 26\
    80;13060704455579 -51 2679;-4576825378203 -51 2678;349869934457 -50 2677;1029993690987 -4\
    7 2676;-28454667323 -49 2675;-1649770052069 -50 2674;894624461125 -51 2673;-2109700899393\
    1 -51 2672;-1993873655271 -51 2671;-5859081892021 -50 2670;-5616598624587 -51 2669;-253207\
    301003 -46 2668;7083401335227 -51 2667;-149431586393 -50 2666;-1895903343025 -50 2665;3873\
    546931589 -50 2664;2148500848471 -48 2663;-1692972998551 -49 2662;-7529734287901 -51 2661;\
    542955722297 -50 2660;-19422572266885 -51 2659;-186433437759 -48 2658;-983557094367 -48 26\
    57;-297325013831 -48 2656;6059624171211 -51 2655;-1631245563411 -49 2654;1501617201759 -5\
    1 2653;-2237381847927 -51 2652;548828651563 -47 2651;166785982715 -49 2650;1421397673473 -\
    48 2649;4770621499475 -51 2648;-1459358842909 -48 2647;-225242087911 -51 2646;735127953174\
    9 -50 2645;-1747734663159 -49 2644;686907933 -46 2643;3157667838091 -50 2642;220100674645 \
    -48 2641;2421694431575 -51 2640;402131017443 -49 2639;-2225612448781 -50 2638;-42865521941\
    5 -48 2637;69610357607 -46 2636;-1195012187101 -49 2635;-11391403951089 -51 2634;180037331\
    229 -46 2633;2492693669817 -50 2632;2168141863353 -49 2631;-4722520172507 -50 2630;1320286\
    6570549 -51 2629;-11796671132129 -51 2628;1051042702143 -48 2627;4409762051349 -51 2626;-5\
    664894163745 -50 2625;5455369344137 -51 2624;-9794877189737 -50 2623;-926307289993 -49 262\
    2;-2464085284737 -50 2621;-21097730465913 -51 2620;2401833140819 -51 2619;-1283734291531 -\
    51 2618;8066248729179 -51 2617;1569224430035 -49 2616;708809528783 -49 2615;-898927214695 \
    -48 2614;-1699122236011 -49 2613;2009195467383 -50 2612;-4092347813405 -51 2611;6376060445\
    477 -51 2610;2617541909805 -51 2609;9847201519089 -51 2608;20731413784329 -51 2607;-302245\
    6950459 -50 2606;-2543167196221 -50 2605;-1039129250213 -48 2604;7053418678865 -51 2603;11\
    46221043715 -49 2602;4109925975317 -49 2601;-20493730603525 -51 2600;118056181665 -47 2599\
    \x3b2526418462847 -51 2598;-7502604729735 -51 2597;1628531385931 -48 2596;-16398245887707 \
    -51 2595;1190496495885 -49 2594;609982494545 -51 2593;-3177779088971 -50 2592;-70033015542\
    71 -50 2591;-502593585881 -49 2590;6157979437843 -51 2589;2508216379989 -48 2588;-77423754\
    74637 -51 2587;-11113145352471 -51 2586;-8202607466903 -50 2585;-3479010660727 -51 2584;13\
    419233657457 -51 2583;2255453105661 -49 2582;-1525226449721 -48 2581;11129722796409 -51 25\
    80;-183435303203 -45 2579;8328798255885 -51 2578;-14229933674799 -51 2577;-108250510543 -5\
    0 2576;22308452563 -49 2575;6288184934775 -50 2574;-45289515237 -46 2573;51325153637 -47 2\
    572;11209903681271 -50 2571;271209117519 -46 2570;-1472991454453 -49 2569;18744613464777 -\
    51 2568;13453965463203 -51 2567;-2169881500987 -49 2566;511201848419 -49 2565;-37820435463\
    29 -51 2564;-2308337467133 -49 2563;757038582521 -51 2562;383444038781 -48 2561;-203709927\
    12339 -51 2560;-8085164312621 -50 2559;755287391125 -50 2558;10158739576723 -51 2557;-1496\
    5402229121 -51 2556;-5670275516627 -50 2555;-18249009091311 -51 2554;-1983063206299 -51 25\
    53;13674893729 -45 2552;-459459439521 -49 2551;-4247681859709 -50 2550;4564839603149 -51 2\
    549;-229033734511 -51 2548;-213340558295 -50 2547;5839453286973 -50 2546;9613639794711 -5\
    1 2545;766685843949 -49 2544;-3345756257201 -51 2543;5851788744065 -51 2542;389008643021 -\
    46 2541;-1357509368515 -51 2540;3726413375499 -51 2539;-4442010558451 -50 2538;59212483223\
    9 -49 2537;-14275657815021 -51 2536;-181721111309 -50 2535;58846190433 -49 2534;-135480232\
    9457 -51 2533;1336228536981 -50 2532;3917623504023 -50 2531;-6647639851793 -50 2530;-83325\
    4181079 -49 2529;4732204090531 -50 2528;-608793913881 -48 2527;-6391737665611 -50 2526;-15\
    3756023055 -48 2525;-363517037197 -49 2524;-3404997928795 -51 2523;-9887053727861 -51 2522\
    \x3b3123712975087 -50 2521;1152167293939 -50 2520;31531953183357 -52 2519;-5447948137689 -\
    51 2310;6669920383625 -51 2088;-20711367611941 -51 1736;-315460292095 -48 1376;11416109561\
    965 -51 1140;-827519208003 -49 910"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-9226844581585 -51 50330799;-11682977\
    781049 -51 50330797;-10639293964493 -50 50330795;-3725608047073 -50 50330762;-18453612647\
    7 -51 50330757;-2769938326337 -51 50330698;951738878183 -50 50330693;-4259747519891 -51 50\
    330666;-5349960875999 -51 50330661;-2156804762551 -48 50330629;11436861115665 -51 50329775\
    \x3b-1368033106175 -50 50329773;-2643660924215 -50 50329771;10794154732479 -51 50329738;47\
    4018465953 -51 50329733;234186022239 -48 50329674;1856687335649 -50 50329669;-724394761647\
    3 -51 50329642;-4247386233185 -50 50329637;-98477874823 -47 50265263;-1745256151069 -50 50\
    265261;-443717688841 -49 50265259;5164796820637 -51 50265257;11947905939 -45 50265255;-619\
    9427715495 -50 50265221;6191006579319 -51 50265157;5612703901541 -51 50265125;7873169585 -\
    51 50265093;22780622717 -45 50264239;-10055418527083 -51 50264237;-3298083795493 -51 50264\
    235;-815356697525 -50 50264233;-7372039785583 -51 50264231;-8918519379483 -51 50264197;849\
    0411359455 -51 50264133;3651559969313 -51 50264101;-1014777426185 -50 50068655;-2032068564\
    933 -50 50068653;-1954076828905 -50 50068652;13568153611367 -51 50068651;-1939714486503 -5\
    0 50068649;4709519902269 -50 50068647;1085056813045 -47 50068646;6860588276025 -51 5006861\
    3;1753728879155 -49 50068581;18307934049261 -51 50068549;3562885297659 -50 50068517;-32995\
    89399545 -49 50068485;3574712712509 -50 50067631;-7723061965035 -50 50067629;162129313497 \
    -50 50067628;3608584846403 -49 50067627;4947689875739 -50 50067625;98078646405 -48 5006762\
    3;22016969609441 -51 50067622;352374100657 -50 50067589;-6882662478095 -51 50067557;992664\
    5940789 -51 50067525;-6486275375959 -51 50067493;349869934457 -50 50003119;1029993690987 -\
    47 50003117;-28454667323 -49 50003116;-1649770052069 -50 50003115;13060704455579 -51 50003\
    113;-4576825378203 -51 50003111;-21097008993931 -51 50003077;-1993873655271 -51 50003045;-\
    5859081892021 -50 50003013;-5616598624587 -51 50002981;894624461125 -51 50002949;-14943158\
    6393 -50 50002095;-1895903343025 -50 50002093;3873546931589 -50 50002092;2148500848471 -4\
    8 50002091;-253207301003 -46 50002089;7083401335227 -51 50002087;-1692972998551 -49 500020\
    53;-7529734287901 -51 50002021;542955722297 -50 50001989;-19422572266885 -51 50001957;-983\
    557094367 -48 49937583;6059624171211 -51 49937581;-1631245563411 -49 49937579;-18643343775\
    9 -48 49937577;-297325013831 -48 49937574;-2237381847927 -51 49937541;548828651563 -47 499\
    37477;166785982715 -49 49937445;1501617201759 -51 49937413;4770621499475 -51 49936559;-225\
    242087911 -51 49936557;7351279531749 -50 49936555;1421397673473 -48 49936553;-145935884290\
    9 -48 49936550;-1747734663159 -49 49936517;686907933 -46 49936453;3157667838091 -50 499364\
    21;2421694431575 -51 49872047;402131017443 -49 49872045;-2225612448781 -50 49872043;220100\
    674645 -48 49872041;69610357607 -46 49872005;-1195012187101 -49 49871941;-11391403951089 -\
    51 49871909;-428655219415 -48 49871877;2492693669817 -50 49871023;-4722520172507 -50 49871\
    021;-11796671132129 -51 49871019;180037331229 -46 49871017;4409762051349 -51 49870981;5455\
    369344137 -51 49870917;-926307289993 -49 49870885;2401833140819 -51 49806479;-210977304659\
    13 -51 49806475;8066248729179 -51 49806474;1569224430035 -49 49806471;-1283734291531 -51 4\
    9806470;-898927214695 -48 49806469;-1699122236011 -49 49806404;708809528783 -49 49806341;2\
    009195467383 -50 49806340;6376060445477 -51 49804431;-4092347813405 -51 49804427;984720151\
    9089 -51 49804426;20731413784329 -51 49804423;2617541909805 -51 49804422;-3022456950459 -5\
    0 49804421;-2543167196221 -50 49804356;-1039129250213 -48 49804292;1146221043715 -49 49740\
    943;7053418678865 -51 49740939;4109925975317 -49 49740938;-20493730603525 -51 49740935;252\
    6418462847 -51 49740933;-7502604729735 -51 49740868;118056181665 -47 49740805;162853138593\
    1 -48 49740804;1190496495885 -49 49738895;-16398245887707 -51 49738891;609982494545 -51 49\
    738890;-3177779088971 -50 49738887;-7003301554271 -50 49738885;-502593585881 -49 49738820;\
    6157979437843 -51 49738756;-9226844581585 -51 49282223;-19134193875195 -51 49282217;-24048\
    526255323 -51 49282215;-4259747519891 -51 49282214;-184536126477 -51 49282181;95173887818\
    3 -50 49282117;-22604398976407 -51 49282053;11436861115665 -51 49280175;10794154732479 -5\
    1 49280173;234186022239 -48 49280171;-1368033106175 -50 49280169;-2643660924215 -50 492801\
    67;-7243947616473 -51 49280166;474018465953 -51 49280133;1856687335649 -50 49280069;-42473\
    86233185 -50 49280005;-98477874823 -47 49216687;1674284518499 -51 49216681;-252551193817 -\
    49 49216679;-6199427715495 -50 49216645;6191006579319 -51 49216581;2810288535563 -50 49216\
    517;22780622717 -45 49214639;-815356697525 -50 49214637;-7372039785583 -51 49214635;-10055\
    418527083 -51 49214633;-3298083795493 -51 49214631;-8918519379483 -51 49214597;84904113594\
    55 -51 49214533;3651559969313 -51 49214469;-7742375474637 -51 45612175;2508216379989 -48 4\
    5612171;-8202607466903 -50 45612170;-3479010660727 -51 45612168;13419233657457 -51 4561216\
    7;-11113145352471 -51 45612166;-1525226449721 -48 45612165;11129722796409 -51 45612132;-18\
    3435303203 -45 45612100;2255453105661 -49 45612068;8328798255885 -51 45612036;-10825051054\
    3 -50 45610127;-14229933674799 -51 45610123;6288184934775 -50 45610122;-45289515237 -46 45\
    610120;51325153637 -47 45610119;22308452563 -49 45610118;11209903681271 -50 45610117;27120\
    9117519 -46 45610084;-1472991454453 -49 45610052;18744613464777 -51 45609988;-216988150098\
    7 -49 45546639;13453965463203 -51 45546635;511201848419 -49 45546634;-3782043546329 -51 45\
    546632;-2308337467133 -49 45546631;383444038781 -48 45546629;-20370992712339 -51 45546596;\
    -8085164312621 -50 45546564;757038582521 -51 45546532;755287391125 -50 45546500;-149654022\
    29121 -51 45544591;10158739576723 -51 45544587;-18249009091311 -51 45544586;13674893729 -4\
    5 45544584;-4247681859709 -50 45544583;-229033734511 -51 45544581;5839453286973 -50 455445\
    48;766685843949 -49 45544516;5851788744065 -51 45544452;-184655744543 -46 45087917;4709519\
    902269 -50 45087915;-1993072696919 -49 45087912;30929062620087 -51 45087910;1387550379264\
    5 -51 45087845;5109576451081 -51 45087781;3562885297659 -50 45087749;4947689875739 -50 450\
    83823;3574712712509 -50 45083821;98078646405 -48 45083819;162129313497 -50 45083817;-77230\
    61965035 -50 45083816;22016969609441 -51 45083815;3608584846403 -49 45083814;-688266247809\
    5 -51 45083781;352374100657 -50 45083749;9926645940789 -51 45083685;-6486275375959 -51 450\
    83653;13060704455579 -51 44956847;292960599811 -50 44956841;11903073677589 -51 44956840;-1\
    649770052069 -50 44956838;-1993873655271 -51 44956805;-10101192266403 -50 44956741;-173347\
    62408629 -51 44956677;-253207301003 -46 44948655;3873546931589 -50 44948653;-189590334302\
    5 -50 44948651;-149431586393 -50 44948649;7083401335227 -51 44948648;2148500848471 -48 449\
    48646;-7529734287901 -51 44948613;-1692972998551 -49 44948549;-19422572266885 -51 44948517\
    \x3b542955722297 -50 44948485;-1357509368515 -51 43515023;-4442010558451 -50 43515018;5921\
    24832239 -49 43515015;3726413375499 -51 43515014;-181721111309 -50 43515013;58846190433 -4\
    9 43514948;-14275657815021 -51 43514916;-1354802329457 -51 43514884;1336228536981 -50 4351\
    2975;-5447948137689 -51 43512970;-6647639851793 -50 43512966;-833254181079 -49 43512965;-2\
    0711367611941 -51 43512902;-608793913881 -48 43512900;11416109561965 -51 43512836;-1537560\
    23055 -48 43449391;-3404997928795 -51 43449386;3123712975087 -50 43449383;31531953183357 -\
    52 43449380;-584995266063 -47 42990765;-2843958193081 -51 42990758;1005686722355 -48 42990\
    629;166785982715 -49 42990597;4770621499475 -51 42974383;1421397673473 -48 42974381;-14593\
    58842909 -48 42974377;7351279531749 -50 42974375;-225242087911 -51 42974374;686907933 -46 \
    42974277;-1747734663159 -49 42974245;3157667838091 -50 42974213;-9347948662547 -50 4089361\
    1;8066248729179 -51 40893609;4993163428609 -51 40893606;-898927214695 -48 40893573;-247578\
    176807 -47 40893477;2009195467383 -50 40893445;-4092347813405 -51 40885420;6376060445477 -\
    51 40885419;9847201519089 -51 40885417;2617541909805 -51 40885416;20731413784329 -51 40885\
    414;-3022456950459 -50 40885381;-2543167196221 -50 40885285;-1039129250213 -48 40885253;70\
    53418678865 -51 40631468;1146221043715 -49 40631467;4109925975317 -49 40631465;-2049373060\
    3525 -51 40631462;2526418462847 -51 40631429;118056181665 -47 40631397;-7502604729735 -51 \
    40631333;1628531385931 -48 40631301;-16398245887707 -51 40623276;1190496495885 -49 4062327\
    5;609982494545 -51 40623273;-3177779088971 -50 40623270;-7003301554271 -50 40623237;-50259\
    3585881 -49 40623141;6157979437843 -51 40623109;2421694431575 -51 40500399;-2225612448781 \
    -50 40500395;220100674645 -48 40500393;402131017443 -49 40500390;-428655219415 -48 4050035\
    7;-1195012187101 -49 40500293;-11391403951089 -51 40500261;69610357607 -46 40500229;249269\
    3669817 -50 40484015;-11796671132129 -51 40484011;180037331229 -46 40484009;-472252017250\
    7 -50 40484006;5455369344137 -51 40483909;-926307289993 -49 40483877;4409762051349 -51 404\
    83845;12323355565275 -51 7339179;-8202607466903 -50 7339177;-7296078006599 -50 7339175;134\
    19233657457 -51 7339174;-1525226449721 -48 7339141;20151535219053 -51 7339077;-18343530320\
    3 -45 7339045;8328798255885 -51 7339013;-14229933674799 -51 7330988;-108250510543 -50 7330\
    987;6288184934775 -50 7330985;22308452563 -49 7330984;-45289515237 -46 7330983;5132515363\
    7 -47 7330982;11209903681271 -50 7330949;271209117519 -46 7330885;-1472991454453 -49 73308\
    53;18744613464777 -51 7330821;15498772856879 -51 7077033;-12461569550277 -51 7077031;-2308\
    337467133 -49 7077030;3824590892769 -51 7076965;-20370992712339 -51 7076933;-916234615187 \
    -47 7076869;-18249009091311 -51 7060652;13674893729 -45 7060651;10158739576723 -51 7060649\
    \x3b-14965402229121 -51 7060647;-4247681859709 -50 7060646;-229033734511 -51 7060581;58394\
    53286973 -50 7060549;5851788744065 -51 7060517;766685843949 -49 7060485;-1357509368515 -5\
    1 3144875;-5157607741403 -51 3144872;592124832239 -49 3144870;-14639100037639 -51 3144805;\
    58846190433 -49 3144741;-1354802329457 -51 3144709;1336228536981 -50 3128491;-664763985179\
    3 -50 3128489;-5447948137689 -51 3128425;-833254181079 -49 3128421;-20711367611941 -51 312\
    8361;-608793913881 -48 3128357;11416109561965 -51 3128325;-153756023055 -48 2620555;-34049\
    97928795 -51 2620552;3123712975087 -50 2620550;31531953183357 -52 2620549;-363517037197 -4\
    9 27023245171523584;3917623504023 -50 27023245171494912;-5670275516627 -50 270232451714908\
    80;2168141863353 -49 27023245171490824;-9887053727861 -51 27023245167329280;6669920383625 \
    -51 27023245167300608;-1983063206299 -51 27023245167296576;13202866570549 -51 270232451672\
    96520;1152167293939 -50 27023245163134976;-315460292095 -48 27023245163106304;456483960314\
    9 -51 27023245163102720;-459459439521 -49 27023245163102272;1051042702143 -48 270232451631\
    02216;4732204090531 -50 27023245093900288;-213340558295 -50 27023245093896256;-56648941637\
    45 -50 27023245093896200;-6391737665611 -50 27023244959682560;-3345756257201 -51 270232449\
    59678976;9613639794711 -51 27023244959678528;-9794877189737 -50 27023244959678472;-8275192\
    08003 -49 27023244892573696;389008643021 -46 27023244892569664;-2464085284737 -50 27023244\
    892569608"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 16 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ)
    orbit (16 : Fin 376) 16 360 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (16 : Fin 376)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (16 : Fin 376) 16 64 296 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (16 : Fin
      376) 80 64 232 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (16 : Fin
      376) 144 64 168 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (16 : Fin
      376) 208 64 104 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (16 : Fin
      376) 272 64 40 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq, part320_eq]

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 16 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 16 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows016Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows017Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 17 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "5315208385143 -49 2739;-460929966\
    9937 -51 2740;11681161029837 -51 2741;1162776566071 -48 2742;-362850279587 -50 2743;9065350278\
    727 -51 2744;-26922494609 -49 2745;-6028716853701 -51 2746;605804346735 -47 902;-211116131117 \
    -51 1132;6487178418613 -51 2747;-1932137047795 -50 2748;8456425935859 -51 2749;-1015506349542\
    5 -51 2750;1561825382851 -50 2751;9078696350301 -51 2752;1875415384063 -51 1364;156837308309 -\
    46 1726;-1752450104813 -48 1366;512560751873 -51 1728;1825534991545 -50 2082;-403456774173 -5\
    0 2305;1276034060091 -48 2526;-4528058422545 -51 2753;3657707101469 -51 2754;-752798438661 -4\
    7 2755;-12615675219705 -51 2756;11201514217611 -51 2757;2147135304025 -50 2758;-677440685373 -\
    50 2759;901888004201 -50 2760;-14323666174757 -51 2761;8660089716991 -51 2762;-444956411709 -5\
    1 2763;1481809383355 -49 2764;-3377138081037 -49 2765;11107505855445 -51 2766;-9644394847683 -\
    51 2767;4315788103885 -51 2768;13138842491581 -51 2769;6863963755725 -51 2770;86266204269 -47 \
    2771;-6636032419151 -51 2772;-5974625116481 -51 2773;15543317302973 -51 2774;3310956668061 -4\
    9 2775;-382820136787 -50 2776;-16818666688223 -51 2777;2101816628963 -51 2778;6316941543649 -5\
    1 2779;-716283846697 -49 2780;3471494956983 -51 2781;3819716786059 -50 2782;1038572768167 -51 \
    2783;966662527049 -48 2784;-4486455134553 -51 2785;-5909744750109 -51 2786;2123915438693 -49 2\
    787;8389122474493 -51 2788;10149713799517 -50 2789;-2367422829511 -51 2790;-14980934312265 -5\
    1 2791;9744001249445 -51 2792;-2377562424709 -50 2793"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (17 : Fin 376) 17 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (17 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (17 : Fin 376)) 4503599627370496 true 17 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "4458065765639 -51 2794;-809209582\
    041 -49 2795;7318267034831 -51 2796;-13948169368923 -51 2797;-1496467626813 -49 2798;227750326\
    1849 -51 2799;-8400444868403 -51 2800;-8717506166037 -51 2801;1271480714387 -49 2802;-79074554\
    25453 -51 2803;3218013577019 -51 2804;-782800328121 -51 2805;-2178518242039 -49 2806;-51162587\
    00193 -50 2807;-5959403906527 -51 2808;361500410339 -50 2809;2476252667053 -49 2810;-711326793\
    4101 -51 2811;8496656877739 -51 2812;12916425452899 -51 2813;3249581660363 -51 2814;1169357068\
    0233 -51 2815;612645577079 -48 2816;-202556795727 -48 2817;-3040409869507 -50 2818;10257260035\
    69 -50 2819;7115856745181 -50 2820;-29543260151 -48 2821;835605715455 -48 2822;-915589463709 -\
    50 2823;-1330203840457 -50 2824;-200463696813 -48 2825;-11618126167085 -51 2826;9089309211811 \
    -51 2827;2114431674029 -51 2828;-1781376692191 -51 2829;4665189579707 -50 2830;5057519053041 -\
    51 2831;-320832317613 -46 2832;-1630255571003 -50 2833;-2934718925071 -50 2834;2535591168035 -\
    50 2835;-1049913511549 -48 2836;5406150100773 -51 2837;2351623574203 -49 2838;1170212788081 -5\
    0 2839;-3095664940915 -51 2840;-1409134404963 -49 2841;-6152354664287 -50 2842;-3065540809005 \
    -50 2843;-1348487292023 -51 2844;-788394468377 -48 2845;-5462319186741 -50 2846;-1120572666261\
    1 -51 2847;-517595303089 -49 2848;-7075345971985 -51 2849;-5692513382373 -51 2850;-29167889947\
    9 -49 2851;4127009327577 -51 2852;-4176158581267 -50 2853;-8647986365927 -51 2854;-59208541185\
    7 -50 2855;9086240020051 -50 2856;3602752773187 -51 2857"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (17 : Fin 376) 81 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (17 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (17 : Fin 376)) 4503599627370496 true 81 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-3314749599681 -50 2858;101877105\
    25219 -51 2859;-668117823681 -47 2860;-15161361088895 -51 2861;-8353984841777 -51 2862;-842299\
    6156513 -50 2863;-2459610145447 -51 2864;8278091367707 -50 2865;-1037775591321 -50 2866;555468\
    5261335 -50 2867;-2841456396865 -49 2868;293670514677 -49 2869;4729962062079 -51 2870;45992638\
    48051 -49 2871;5983349645503 -51 2872;5803467259177 -51 2873;3249048425717 -51 2874;2847296233\
    387 -51 2875;-4751244346635 -49 2876;18772639009 -51 2877;1430768082031 -51 2878;-295379642587\
    9 -50 2879;-19268238948797 -51 2880;2570592096555 -50 2881;-53665833297 -48 2882;-285709417224\
    1 -50 2883;-22374284406995 -51 2884;5554078019795 -50 2885;1683051808665 -48 2886;334480110683\
    9 -50 2887;-3921371022181 -51 2888;-2503345228589 -50 2889;-4340652101499 -50 2890;11270655200\
    259 -50 2891;3543550505723 -49 2892;9780823279319 -51 2893;-537900309827 -51 2894;734904409433\
    1 -51 2895;-723315718261 -48 2896;-15162740334613 -51 2897;1876299917287 -51 2898;-23391504175\
    7 -49 2899;-5252210156419 -51 2900;200576982327 -50 2901;6373894726561 -50 2902;1163074058775 \
    -51 2903;5854400995 -46 2904;12650860742877 -51 2905;-1137365700025 -48 2906;-1512770000687 -4\
    8 2907;825359403689 -49 2908;16337231512733 -51 2909;2985340445877 -49 2910;-20935471621591 -5\
    1 2911;14971585201331 -51 2912;-10637261979713 -51 2913;2926129096059 -50 2914;-21238035153 -4\
    5 2915;11885813162987 -51 2916;9352804026465 -51 2917;5381176195673 -51 2918;-8489268131995 -5\
    1 2919;5753228886387 -51 2920;-1692294401215 -49 2921"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (17 : Fin 376) 145 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (17 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (17 : Fin 376)) 4503599627370496 true 145 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-2840981799603 -50 2922;-12160009\
    94531 -51 2923;-3982123618699 -50 2924;-1441551024977 -49 2925;12823231089863 -51 2926;-303064\
    640227 -49 2927;6934150955799 -51 2928;-4317040668405 -51 2929;-9669877485 -43 2930;-663469764\
    537 -50 2931;-1401346061843 -51 2932;-211227347159 -47 2933;2902573536643 -51 2934;83049747421\
    99 -51 2935;15037903037625 -51 2936;13958933752919 -51 2937;-15479533706363 -51 2938;-29956486\
    63435 -49 2939;2032500629865 -51 2940;444521688905 -48 2941;-20538663711429 -51 2942;543098353\
    0485 -51 2943;-601439384855 -49 2944;4658777562195 -50 2945;14105022979691 -51 2946;1465210816\
    9719 -51 2947;5107110793997 -51 2948;3560036924577 -49 2949;11241854709197 -51 2950;2518837620\
    111 -49 2951;5183620843985 -50 2952;-3809739429235 -50 2953;-7536937582219 -51 2954;-212259085\
    1977 -50 2955;-2581874723891 -51 2956;5370849637553 -51 2957;5418931015009 -51 2958;-110162343\
    3913 -51 2959;496670942489 -49 2960;3594040490375 -51 2961;-969079501207 -49 2962;128598501641\
    3 -51 2963;-2661772900925 -51 2964;-5071508025881 -50 2965;554669179717 -49 2966;-197076506960\
    49 -51 2967;-4805412062159 -51 2968;6068524735003 -51 2969;-5825917527927 -51 2970;69519377663\
    1 -51 2971;309006302071 -51 2972;-5426506490159 -51 2973;-16790762303091 -51 2974;18862548641\
    3 -49 2975;-1740542382707 -49 2976;1998378755359 -51 2977;-4268429272659 -51 2978;-92798577513\
    89 -51 2979;109762764407 -45 2980;3960491186381 -51 2981;3147564395731 -51 2982;8899681593 -4\
    8 2983;3633269091565 -51 2984;1347247227043 -48 2985"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (17 : Fin 376) 209 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (17 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (17 : Fin 376)) 4503599627370496 true 209 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-3034976346369 -49 2986;261651747\
    6057 -49 2987;-14618295657847 -51 2988;-18614555762135 -51 2989;-1007470766737 -48 2990;200379\
    697141 -48 2991;-242911599679 -47 2992;40944824595 -47 2993;-1237659656017 -51 2994;1041487319\
    4643 -51 2995;1349940535241 -48 2996;-3361288945933 -50 2997;-12082388653507 -51 2998;40061317\
    02707 -50 2999;7520239776591 -51 3000;6040752802167 -51 3001;-13460945129 -47 3002;-4639145775\
    159 -50 3003;-2458911497095 -51 3004;-5673897700183 -50 3005;10044518903195 -51 3006;273301530\
    4517 -50 3007;-517929436647 -50 3008;12363108324661 -51 3009;-217726801297 -51 3010;5097215975\
    109 -50 3011;-1312914468975 -51 3012;-13123783577117 -50 3013;7933165929455 -50 3014;-22280048\
    35391 -49 3015;-12489125936783 -51 3016;389037815601 -50 3017;446510009933 -47 3018;-498038746\
    8363 -50 3019;-5783525091283 -51 3020;1733098240055 -51 3021;-1800885869247 -50 3022;-96316559\
    17863 -51 3023;-5874949822699 -51 3024;645533557741 -49 3025;558237620743 -48 3026;-2483406851\
    197 -51 3027;-502918432589 -50 3028;-3020994724833 -51 3029;-741952855633 -50 3030;-3174304997\
    7 -48 3031;-18532964575327 -51 3032;-3843717849399 -51 3033;4113620599205 -49 3034;99218404379\
    63 -51 3035;57791206335 -49 3036;179380553809 -49 3037;-9178556767263 -50 3038;-2022670225713 \
    -49 3039;-17648505082629 -51 3040;156290977001 -51 3041;351729761489 -47 3042;-341278242363 -5\
    1 3043;2996441609275 -51 3044;4303393087171 -50 3045;1724848796861 -49 3046;-11808929825 -50 3\
    047;-887188891223 -49 3048;-25664778659 -47 3049"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (17 : Fin 376) 273 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (17 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (17 : Fin 376)) 4503599627370496 true 273 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "-8720987263109 -51 3050;231438272\
    9717 -51 3051;-766518196857 -51 3052;-11523324325645 -51 3053;-7854394888377 -50 3054;-7878852\
    781367 -50 3055;-4493614339075 -50 3056;-3121613006025 -50 3057;18468663161663 -51 3058;-33229\
    24894225 -50 3059;3611885598643 -50 3060;-4070550904921 -51 3061;4592074538881 -50 3062;-75074\
    42058327 -51 3063;3413341627571 -50 3064;69178204393 -49 3065;1882322217549 -50 3066;577418012\
    8883 -51 3067;108199962713 -47 3068;6754747703405 -51 3069;6983783894361 -50 3070;173166107704\
    1 -50 3071;1508359939383 -51 3072;8010291095843 -50 3073;4983267635521 -50 3074;-247166479885 \
    -48 3075;436575171001 -48 3076;-3034792636041 -50 3077;-2146850457119 -50 3078;2173925595537 -\
    50 3079;860896850255 -49 3080;-4018539585085 -50 3081;3655714754293 -51 3082;-886736985287 -5\
    1 3083;-6203896738231 -51 3084;6008558778929 -51 3085;10242687138351 -50 3086;256114314287 -4\
    7 3087;2539449537101 -50 3088"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (17 : Fin 376) 337 39 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (17 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (17 : Fin 376)) 4503599627370496 true 337 39 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "6008558778929 -51 27039187962167808;2\
    173925595537 -50 27039187953782784;2539449537101 -50 27039187953779200;-2146850457119 -50 \
    27039187951685632;256114314287 -47 27039187951682048;-3034792636041 -50 27039187949588480;\
    10242687138351 -50 27039187949584896;-886736985287 -51 27039187945390592;3655714754293 -5\
    1 27039187943293440;-4018539585085 -50 27039187941196288;860896850255 -49 2703918782166220\
    8;436575171001 -48 27039187806982144;-6203896738231 -51 27039187806978560;3611885598643 -5\
    0 27039119511158784;-7507442058327 -51 27039119509061632;4592074538881 -50 270391195069644\
    80;-4070550904921 -51 27039119504867328;-3322924894225 -50 27039119502770176;1846866316166\
    3 -51 27039119500673024;-3121613006025 -50 27039119498575872;-7878852781367 -50 2703911936\
    4358144;1508359939383 -51 27039119242691072;5774180128883 -51 27039119234306048;-247166479\
    885 -48 27039119234302464;-7854394888377 -50 27039119232237568;1882322217549 -50 270391192\
    32208896;4983267635521 -50 27039119232205312;-11523324325645 -51 27039119230140416;6917820\
    4393 -49 27039119230111744;8010291095843 -50 27039119230108160;6983783894361 -50 270391192\
    25913856;6754747703405 -51 27039119223816704;108199962713 -47 27039119221719552;-449361433\
    9075 -50 27039119102214144;-766518196857 -51 27039119095922688;3413341627571 -50 270391190\
    87505408;1731661077041 -50 27039119087501824;2314382729717 -51 27039114945626120;299644160\
    9275 -51 27039114939338752;-8720987263109 -51 27039114939334664;-341278242363 -51 27039114\
    937237512;-11808929825 -50 27039114930950144;-25664778659 -47 27039114930946056;1724848796\
    861 -49 27039114928852992;351729761489 -47 27039114928848904;4303393087171 -50 27039114926\
    751752;156290977001 -51 27039114792538112;-887188891223 -49 27039114792534024;-91785567672\
    63 -50 27036989006024704;-17648505082629 -51 27036989003927552;-2022670225713 -49 27036988\
    999733248;-18532964575327 -51 27036988997636096;-741952855633 -50 27036988995538944;577912\
    06335 -49 27036988989247488;4113620599205 -49 27036988987150336;1349940535241 -48 27036988\
    871806976;-1237659656017 -51 27036988869709824;10414873194643 -51 27036988865515520;-31743\
    049977 -48 27036988863447040;2616517476057 -49 27036988863418368;-3843717849399 -51 270369\
    88861349888;-14618295657847 -51 27036988861321216;-18614555762135 -51 27036988859224064;-3\
    034976346369 -49 27036988857126912;11524878015091 -51 27036988855029760;-792265844907 -49 \
    27036988852932608;40944824595 -47 27036988850835456;-1007470766737 -48 27036988848738304;-\
    3020994724833 -51 27036988785823744;1347247227043 -48 27036988781629440;389037815601 -50 2\
    7036851902644224;-2228004835391 -49 27036851900547072;-1312914468975 -51 27036851894255616\
    \x3b-12489125936783 -51 27036851833438208;7933165929455 -50 27036851827146752;-54265064901\
    59 -51 27036851701317632;-2435481080325 -48 27036851692929024;-5387608619 -41 270368516908\
    31872;-4805412062159 -51 27036851686637568;-502918432589 -50 27036851634176512;-5179294366\
    47 -50 27036851625820160;-4980387468363 -50 27036851625791488;558237620743 -48 27036851625\
    787904;1733098240055 -51 27036851623694336;-2483406851197 -51 27036851623690752;-507150802\
    5881 -50 27036851619528704;-5783525091283 -51 27036851619496448;-1800885869247 -50 2703685\
    1617399296;-217726801297 -51 27036851497893888;5097215975109 -50 27036851491602432;-174889\
    73977181 -51 27036851485310976;645533557741 -49 27036851483185152;-5874949822699 -51 27036\
    851483181568;3633269091565 -51 27036851365741056;12363108324661 -51 27036851363676160;-174\
    0542382707 -49 27036851363643904;1998378755359 -51 27036851359449600;2733015304517 -50 270\
    36851357384704;3147564395731 -51 27036851357352448;8899681593 -48 27036851355255296;-42993\
    371391 -46 27036851351093248;188625486413 -49 27036851351060992;446510009933 -47 270368513\
    48967424;-4727878417313 -49 27036851348963840;3960491186381 -51 27036851346866688;10976276\
    4407 -45 27036851344769536;-16790762303091 -51 27036851342672384;-4268429272659 -51 270368\
    51340575232;5183620843985 -50 27035889360179200;2518837620111 -49 27035889358082048;-60143\
    9384855 -49 27035889351790592;23422578104081 -51 27035889347596288;5430983530485 -51 27035\
    889345499136;5107110793997 -51 27035889343401984;25482002407505 -51 27035889339207680;1465\
    2108169719 -51 27035889337110528;-20538663711429 -51 27035889270001664;5854400995 -46 2703\
    4789848551424;13910863511897 -51 27034789842259968;-723315718261 -48 27034789840162816;-39\
    06848120141 -50 27034789835968512;-537900309827 -51 27034789833871360;-5252210156419 -51 2\
    7034789831774208;-267253101187 -50 27034789827579904;1876299917287 -51 27034789825482752;9\
    780823279319 -51 27034789758373888;2570592096555 -50 27034515239108608;-19268238948797 -5\
    1 27034515234914304;-2953796425879 -50 27034515232817152;1430768082031 -51 270345152307200\
    00;18772639009 -51 27034515226525696;-4751244346635 -49 27034515224428544;3249048425717 -5\
    1 27034515157319680;2847296233387 -51 27034515090210816;3543550505723 -49 2703451497064448\
    0;11270655200259 -50 27034514966450176;-4340652101499 -50 27034514964353024;5554078019795 \
    -50 27034514962255872;5803467259177 -51 27034514958090240;-22374284406995 -51 270345149580\
    61568;5983349645503 -51 27034514955993088;-2857094172241 -50 27034514955964416;-3921371022\
    181 -51 27034514953867264;-2503345228589 -50 27034514951770112;3344801106839 -50 270345149\
    49672960;1683051808665 -48 27034514947575808;4599263848051 -49 27034514888884224;-53665833\
    297 -48 27034514880466944;-12082388653507 -51 27034513427136576;6040752802167 -51 27034513\
    422942272;-3361288945933 -50 27034513355833408;10044518903195 -51 27034513288724544;752023\
    9776591 -51 27034513091592704;-4639145775159 -50 27034513087397952;-5673897700183 -50 2703\
    4513020289088;-2458911497095 -51 27034512953180224;4006131702707 -50 27034512823157248;-21\
    22590851977 -50 27034512823156800;5203555892945 -51 27034512818962496;-3809739429235 -50 2\
    7034512816865344;-969079501207 -49 27034512814768192;-2581874723891 -51 27034512810573888;\
    -1101623433913 -51 27034512808476736;3594040490375 -51 27034512806379584;496670942489 -49 \
    27034512804282432;-7536937582219 -51 27034512802185280;5370849637553 -51 27034512800088128\
    \x3b-2459610145447 -51 27034497782386688;4729962062079 -51 27034497782382656;-842299615651\
    3 -50 27034497778188352;5554685261335 -50 27034497773998080;293670514677 -49 2703449777399\
    4048;-1037775591321 -50 27034497769803776;-8353984841777 -51 27034497769799744;82780913677\
    07 -50 27034497767702592;-15161361088895 -51 27034497700597760;-2841456396865 -49 27034497\
    700593728;-9669877485 -43 27034378068590592;6934150955799 -51 27034378064396288;-303064640\
    227 -49 27034378062299136;-663469764537 -50 27034377995190272;-4317040668405 -51 270343777\
    93863680;12823231089863 -51 27034377726754816;2032500629865 -51 27034377598796288;-3982123\
    618699 -50 27034377594634240;2902573536643 -51 27034377594601984;-1216000994531 -51 270343\
    77592537088;-211227347159 -47 27034377592504832;444521688905 -48 27034377590407680;8304974\
    742199 -51 27034377584116224;-2995648663435 -49 27034377582019072;13958933752919 -51 27034\
    377579921920;15037903037625 -51 27034377577824768;-2840981799603 -50 27034377525428224;-14\
    01346061843 -51 27034377510715904;-1441551024977 -49 27034377458319360;-15479533706363 -5\
    1 27034377443607040;5753228886387 -51 27034214658474496;2985340445877 -49 2703421465428019\
    2;825359403689 -49 27034214652183040;11885813162987 -51 27034214647988736;2926129096059 -5\
    0 27034214645891584;-1137365700025 -48 27034214578782720;-1692294401215 -49 27034214511673\
    856;14971585201331 -51 27034214249533440;5381176195673 -51 27034214243238400;-66811782368\
    1 -47 27025993818443776;10187710525219 -51 27025993816346624;-4176158581267 -50 2702599381\
    4249472;-8647986365927 -51 27025993812152320;-291678899479 -49 27025993810055168;360275277\
    3187 -51 27025993805860864;-3314749599681 -50 27025993803763712;-592085411857 -50 27025993\
    801666560;691694471819 -50 27025993749237760;-782800328121 -51 27025993747140608;412700932\
    7577 -51 27025993742974976;-5496059391137 -51 27025993742946304;-7907455425453 -51 2702599\
    3740849152;361500410339 -50 27025993738752000;22118086801787 -51 27025993734557696;-511625\
    8700193 -50 27025993732460544;-5692513382373 -51 27025993667448832;1271480714387 -49 27025\
    993665351680;1170212788081 -50 27025719209000960;2351623574203 -49 27025719206903808;54061\
    50100773 -51 27025719204806656;2535591168035 -50 27025719200612352;5318493286769 -51 27025\
    719137697792;-1188804223705 -50 27025719133503488;2123915438693 -49 27025719131406336;-163\
    0255571003 -50 27025719005577216;-2934718925071 -50 27025718999285760;-5198099942331 -50 2\
    7025718997188608;-3065540809005 -50 27025718936342528;-7075345971985 -51 27025718936338944\
    \x3b5057519053041 -51 27025718932176896;-1409134404963 -49 27025718932148224;-51759530308\
    9 -49 27025718932144640;966662527049 -48 27025718930079744;-6152354664287 -50 270257189300\
    47488;-11205726662611 -51 27025718925856768;-5462319186741 -50 27025718925853184;-13484872\
    92023 -51 27025718923756032;-809209582041 -49 27025718806315520;-320832317613 -46 27025718\
    804250624;4458065765639 -51 27025718804218368;-8717506166037 -51 27025718802121216;4665189\
    579707 -50 27025718797959168;-8400444868403 -51 27025718797926912;8678006340285 -51 270257\
    18795862016;-2377562424709 -50 27025718795829760;2277503261849 -51 27025718793732608;-1496\
    467626813 -49 27025718791635456;-3095664940915 -51 27025718789541888;-20255325115939 -51 2\
    7025718789538304;9744001249445 -51 27025718787441152;7318267034831 -51 27025718785344000;7\
    115856745181 -50 27025427151192576;612645577079 -48 27025427149095424;-11618126167085 -51 \
    27025427144901120;835605715455 -48 27025427142803968;3249581660363 -51 27025427075695104;-\
    1781376692191 -51 27025427008586240;2114431674029 -51 27025426874368512;-6636032419151 -5\
    1 27025426748539392;-3040409869507 -50 27025426746445824;6863963755725 -51 270254267464422\
    40;2101816628963 -51 27025426742247936;-428255994311 -48 27025426740150784;11107505855445 \
    -51 27025426738053632;3471494956983 -51 27025426735956480;-716283846697 -49 27025426731762\
    176;4315788103885 -51 27025426729665024;15543317302973 -51 27025426727567872;148180938335\
    5 -49 27023794725982208;367423654663 -48 27023794721787904;11201514217611 -51 270237947196\
    90752;-12615675219705 -51 27023794717593600;4107566652641 -50 27023794713399296;-143236661\
    74757 -51 27023794711302144;901888004201 -50 27023794709204992;-752798438661 -47 270237946\
    42096128;-6028716853701 -51 27023245238632448;9065350278727 -51 27023245234438144;11627765\
    66071 -48 27023245232340992;-4609299669937 -51 27023245230243840;3657707101469 -51 2702324\
    4970168320;9078696350301 -51 27023244965974016;-10155063495425 -51 27023244963876864;-1932\
    137047795 -50 27023244961779712;1276034060091 -48 27023244959682560;-403456774173 -50 2702\
    3244957585408;512560751873 -51 27023244955488256;156837308309 -46 27023244953391104;-21111\
    6131117 -51 27023244886282240;-4528058422545 -51 22518545826976256;-26922494609 -49 225185\
    45826972672;6316941543649 -51 22518545826972224;9089309211811 -51 22518545826972168;-84892\
    68131995 -51 22518545826972161;1561825382851 -50 22518545824879104;86266204269 -47 2251854\
    5824875072;1025726003569 -50 22518545824875016;-20935471621591 -51 22518545824875009;84564\
    25935859 -51 22518545822781952;13138842491581 -51 22518545822777920;-202556795727 -48 2251\
    8545822777864;16337231512733 -51 22518545822777857;6487178418613 -51 22518545820684800;-96\
    44394847683 -51 22518545820680768;11693570680233 -51 22518545820680712;-1512770000687 -48 \
    22518545820680705;1825534991545 -50 22518545818587648;-362850279587 -50 22518545818584064;\
    -16818666688223 -51 22518545818583616;-200463696813 -48 22518545818583560;9352804026465 -5\
    1 22518545818583553;-1752450104813 -48 22518545816490496;11681161029837 -51 22518545816486\
    912;5706323872413 -50 22518545816486408;-21238035153 -45 22518545816486401;1875415384063 -\
    51 22518545814393344;5315208385143 -49 22518545814389760;-5974625116481 -51 22518545814389\
    312;-29543260151 -48 22518545814389256;-10637261979713 -51 22518545814389249;605804346735 \
    -47 22518545747284480;-3377138081037 -49 22518545747280448;12916425452899 -51 225185457472\
    80392;12650860742877 -51 22518545747280385"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 17 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ)
    orbit (17 : Fin 376) 17 359 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (17 : Fin 376)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (17 : Fin 376) 17 64 295 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (17 : Fin
      376) 81 64 231 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (17 : Fin
      376) 145 64 167 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (17 : Fin
      376) 209 64 103 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (17 : Fin
      376) 273 64 39 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq, part320_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 17 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 17 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows017Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows018Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 18 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "33891498681927 -52 3089;-15546698\
    011073 -51 2742;-722606663809 -50 3090;2176919504731 -49 3091;6813579193285 -50 3092;169385903\
    4877 -51 3093;-301174829409 -51 3094;-2814096523017 -51 903;-5457009293189 -50 1133;-104873447\
    5159 -51 2748;-14374480566415 -51 3095;3395583286693 -50 2750;12389616815673 -51 3096;90177593\
    49261 -51 3097;8820758102015 -51 3098;-426574713767 -51 1365;-16269692658065 -51 1727;-3460352\
    260171 -51 1367;-12339431176859 -51 1729;10233885183907 -51 2083;1161843444623 -51 2306;-18789\
    55185895 -49 2527;-2192576839797 -51 3099;-5937165420975 -50 3100;5214580970251 -51 3101;58006\
    91561429 -51 3102;3911608424689 -51 3103;-12524481637493 -51 3104;505961525041 -50 3105;-27055\
    90962311 -50 3106;8026142697051 -50 3107;-2432553387235 -50 3108;10977347414277 -51 3109;38327\
    1305921 -46 3110;2596766738055 -51 3111;-5393665028043 -51 3112;5129447009119 -51 3113;-149527\
    55476403 -51 3114;14244455505109 -51 3115;3211627402063 -51 3116;77463980601 -44 3117;10180463\
    889917 -51 3118;-11600898989517 -51 3119;1460904344055 -49 3120;-5741852395387 -50 3121;312894\
    7321251 -51 3122;-6396576614995 -51 3123;-1472521022561 -50 3124;-6848415680399 -50 3125;-3508\
    469729127 -51 3126;-9263070662589 -50 3127;816839377189 -49 3128;-19808490812513 -51 3129;-235\
    5767551093 -51 3130;568022841561 -48 3131;521150665333 -48 3132;-3605900498265 -51 3133;103612\
    4086987 -49 3134;-2470357987465 -51 3135;499168730433 -50 3136;-2526459277553 -51 3137;4475714\
    136555 -51 3138;4057235447033 -51 3139;-251019533725 -51 3140"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (18 : Fin 376) 18 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (18 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (18 : Fin 376)) 4503599627370496 true 18 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "7453256488635 -51 3141;188890\
    0598821 -49 3142;1610045759443 -51 3143;-715380245303 -50 3144;-327393311095 -51 3145;7215\
    231440889 -51 3146;-5587359202529 -50 3147;542149334065 -47 3148;911214193499 -51 3149;443\
    386606643 -50 3150;-5675925154285 -51 3151;8526311651 -50 3152;6378614872815 -51 3153;1045\
    7115574829 -51 3154;-13943971274171 -51 3155;1112717605665 -49 3156;3110378605407 -51 3157\
    \x3b-6078088471583 -51 3158;-379550556319 -48 3159;2103014893285 -50 3160;-1438067515267 -\
    49 3161;-6919007210849 -51 3162;-4993355913141 -51 3163;874415424355 -50 3164;-38970785595\
    7 -51 3165;600897583953 -49 3166;8867494929559 -51 3167;31165345951 -48 3168;-149054998536\
    53 -51 3169;12379194990547 -51 3170;18568918040717 -51 3171;-1242258435461 -51 3172;-25258\
    24270739 -50 3173;9751594084537 -51 3174;1661591853575 -50 3175;-2116239609843 -51 3176;-5\
    79893102229 -50 3177;2281190822727 -49 3178;102785157949 -45 3179;-2456153074867 -51 3180;\
    99040854753 -47 3181;3593051155049 -51 3182;3141573251687 -50 3183;493929546089 -50 3184;7\
    954921160691 -51 3185;-4611813425783 -51 3186;165485979221 -49 3187;9682682817849 -51 3188\
    \x3b-483274796031 -50 3189;-7531759137745 -51 3190;-1461304878577 -51 3191;8445881792843 -\
    51 3192;5811124740971 -51 3193;-1654972881921 -51 3194;-243947546071 -50 3195;-82130926411\
    37 -51 3196;-1910989863323 -51 3197;6999532191625 -51 3198;-322726102403 -50 3199;30515285\
    57129 -50 3200;-800557449015 -51 3201;-50806123889 -46 3202;-6810777464855 -51 3203;104184\
    7643165 -49 3204"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (18 : Fin 376) 82 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (18 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (18 : Fin 376)) 4503599627370496 true 82 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "816957319945 -48 3205;72536167459\
    5 -48 3206;-7944258132205 -51 3207;6927345187447 -51 3208;-5526779387589 -51 3209;479510433552\
    3 -50 3210;12243777313391 -51 3211;-1539844018527 -49 3212;-2573149525795 -51 3213;73108943297\
    1 -48 3214;-8782145349595 -51 3215;-364053760793 -48 3216;1502014928129 -50 3217;210454729419\
    9 -50 3218;-251159177689 -49 3219;5487151607811 -50 3220;2995732018247 -50 3221;-133511180008\
    5 -50 3222;-1697310774971 -49 3223;9204610578523 -51 3224;-3792199760107 -51 3225;563426607689\
    9 -51 3226;325147748365 -51 3227;1103061737257 -51 3228;-8625393252785 -51 3229;-322554830921 \
    -51 3230;-3557816450965 -50 3231;1821237960799 -51 3232;-1593045204295 -50 3233;680987865093 -\
    49 3234;-9682466695473 -51 3235;-519320737499 -50 3236;-2915942272609 -51 3237;-5738834647773 \
    -49 3238;-12971217992097 -51 3239;10268677699323 -51 3240;-1042849142189 -49 3241;-30742696595\
    63 -50 3242;459372050431 -51 3243;16628787840421 -51 3244;401781822543 -51 3245;-324433143175 \
    -49 3246;-7402747271077 -51 3247;-15540768518783 -51 3248;-6490062643465 -51 3249;-17081865259\
    17 -51 3250;-128910198371 -44 3251;-3794881615627 -51 3252;7464296664853 -51 3253;919486137123\
    1 -51 3254;-1848258568945 -50 3255;-652452832551 -50 3256;37149282945 -50 3257;2140036884223 -\
    51 3258;11016478618283 -51 3259;2629873999101 -50 3260;7840675472735 -51 3261;-12474355552107 \
    -51 3262;-2094436868837 -51 3263;-5820111116805 -50 3264;-8756402163319 -51 3265;276217604363\
    5 -51 3266;517995353621 -50 3267;-9607174407883 -51 3268"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (18 : Fin 376) 146 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (18 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (18 : Fin 376)) 4503599627370496 true 146 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-4555018027015 -51 3269;-66573400\
    3987 -51 3270;3765026767561 -51 3271;-5274477636137 -51 3272;-1727147921895 -49 3273;-43726391\
    12075 -50 3274;16177387737577 -51 3275;-57997709169 -45 3276;1335515866229 -48 3277;9588683023\
    5 -49 3278;3589833944311 -51 3279;731584768435 -50 3280;-5035990955545 -50 3281;-131822003113 \
    -49 3282;-10792643502947 -51 3283;13976278086773 -51 3284;1686661712869 -51 3285;113550203270\
    1 -51 3286;13495308872293 -51 3287;818562907353 -49 3288;-7572294729505 -51 3289;-30734145599\
    3 -49 3290;328276754855 -50 3291;4464445633791 -51 3292;-436961114507 -49 3293;2635120674887 -\
    50 3294;-3358729477553 -50 3295;-3407998163443 -51 3296;-13874401099533 -51 3297;241820861065 \
    -47 3298;-2504834147743 -50 3299;4292770473235 -51 3300;-5284584458985 -51 3301;-1074723629738\
    1 -51 3302;-5626294484741 -51 3303;-18501368973 -45 3304;-806374404563 -47 3305;-130187045493\
    7 -48 3306;-914783237627 -50 3307;-3130812257319 -51 3308;56406014691 -43 3309;-3741067286181 \
    -51 3310;-4002796813923 -51 3311;-1027537050555 -49 3312;-4222633905115 -51 3313;343520987544\
    3 -51 3314;401220788257 -47 3315;4453683732267 -50 3316;-6173843325763 -51 3317;-389674305205\
    3 -50 3318;4562243993931 -50 3319;1042790451121 -49 3320;-3233354938791 -50 3321;-953333152800\
    7 -51 3322;6010118589713 -50 3323;-1325905319931 -48 3324;-14216293271471 -51 3325;-3069783757\
    37 -48 3326;7674117605637 -51 3327;1044303507203 -50 3328;674583992487 -47 3329;3531685452409 \
    -50 3330;411310798585 -51 3331;8236708017715 -51 3332"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (18 : Fin 376) 210 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (18 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (18 : Fin 376)) 4503599627370496 true 210 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-226297767531 -47 3333;2688574043\
    761 -49 3334;7272302035847 -51 3335;500312472627 -51 3336;-2227927598337 -51 3337;166791394669\
    7 -50 3338;8320533137719 -51 3339;21392986675 -46 3340;4770192988995 -51 3341;-3856378091625 -\
    51 3342;3266485528181 -50 3343;6305421945487 -51 3344;11115192556583 -51 3345;-1059760616707 -\
    50 3346;11977452841727 -51 3347;8174028421275 -51 3348;14977531147357 -51 3349;5019903388791 -\
    51 3350;885633877575 -47 3351;-527972025031 -49 3352;3155212124359 -50 3353;-8128005415479 -5\
    0 3354;-613727380947 -48 3355;4414776112361 -50 3356;-2120586473673 -49 3357;-130419922957 -4\
    5 3358;-2762123965971 -51 3359;-595676165793 -51 3360;1195050894467 -49 3361;16240184942641 -5\
    1 3362;17038935688949 -51 3363;-2437101447301 -50 3364;-4067846189259 -49 3365;55737654095 -4\
    7 3366;1495307308165 -50 3367;11845626265559 -51 3368;-3036963218553 -51 3369;-9747881048243 -\
    51 3370;3899613338575 -49 3371;-206248102495 -47 3372;-643048079427 -49 3373;141068506471 -46 \
    3374;-8798500141273 -51 3375;-107483587529 -45 3376;2845456640689 -50 3377;569759133887 -49 33\
    78;-3981490759423 -50 3379;-1794087242029 -50 3380;-2813091030931 -49 3381;-1266628478551 -49 \
    3382;-7847568294927 -50 3383;-9127014982345 -51 3384;4937265413985 -51 3385;-2203189261783 -5\
    1 3386;5405094688795 -51 3387;6262072099201 -51 3388;-13171789786933 -51 3389;-27184368701 -4\
    9 3390;-196608610069 -46 3391;-9311191768627 -51 3392;-321199132753 -47 3393;174221985711 -48 \
    3394;-654942588049 -50 3395;87474630935 -47 3396"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (18 : Fin 376) 274 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (18 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (18 : Fin 376)) 4503599627370496 true 274 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "7098675777871 -50 3397;1668136849\
    6345 -51 3398;-9419171446919 -51 3399;4497265643263 -51 3400;-478376578623 -46 3401;-355153962\
    6919 -51 3402;-1569845355477 -50 3403;1603140226113 -49 3404;-1930002985531 -51 3405;142471903\
    0071 -51 3406;395555221611 -50 3407;2152396925077 -51 3408;3131739392923 -50 3409;-27169936361\
    99 -51 3410;-1341370065105 -49 3411;-28939886521 -51 3412;734493398977 -48 3413;-311001336711\
    5 -51 3414;-662974558813 -50 3415;1624712683855 -50 3416;3959553549781 -49 3417;2582722369021 \
    -51 3418;2142016095367 -51 3419;-8148806982567 -51 3420;3042836372843 -50 3421;-4173235816429 \
    -51 3422;6353128690263 -51 3423;114168083447 -45 3424;313262040831 -46 3425;5456696217491 -51 \
    3426;-6307230249541 -51 3427;1829472810953 -50 3428;-599338873123 -49 3429;-1785700132547 -49 \
    3430;7041461080629 -51 3431;19343137524937 -51 3432;-2284234871807 -51 3433;7755148906737 -51 \
    3434"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (18 : Fin 376) 338 38 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (18 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (18 : Fin 376)) 4503599627370496 true 338 38 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "7041461080629 -51 50330991;-599338873\
    123 -49 50330989;1829472810953 -50 50330988;-6307230249541 -51 50330987;17779534213329 -5\
    1 50330763;5022522468801 -51 50330700;803008319225 -46 50330699;-11316036346617 -51 503306\
    67;5456696217491 -51 50330635;2582722369021 -51 50329967;1624712683855 -50 50329965;-66297\
    4558813 -50 50329964;-3110013367115 -51 50329963;5980809968751 -50 50329739;-255554589659 \
    -46 50329676;-3223464165053 -51 50329675;13121220562925 -51 50329643;1424719030071 -51 502\
    65455;-1930002985531 -51 50265453;1603140226113 -49 50265452;-1569845355477 -50 50265451;3\
    131739392923 -50 50265387;2152396925077 -51 50265324;395555221611 -50 50265323;-4783765786\
    23 -46 50265227;4497265643263 -51 50265164;-9419171446919 -51 50265163;16681368496345 -51 \
    50265131;-3551539626919 -51 50265099;174221985711 -48 50264431;-321199132753 -47 50264429;\
    -9311191768627 -51 50264428;-196608610069 -46 50264427;7098675777871 -50 50264363;87474630\
    935 -47 50264300;-654942588049 -50 50264299;-27184368701 -49 50264203;-13171789786933 -51 \
    50264140;6262072099201 -51 50264139;5405094688795 -51 50264107;-9127014982345 -51 50068879\
    \x3b-1266628478551 -49 50068877;-1794087242029 -50 50068876;21392986675 -46 50068847;16679\
    13946697 -50 50068845;-13480291722061 -51 50068844;500312472627 -51 50068843;-220318926178\
    3 -51 50068780;-3856378091625 -51 50068779;4937265413985 -51 50068716;4770192988995 -51 50\
    068715;-7847568294927 -50 50068684;8320533137719 -51 50068683;569759133887 -49 50068620;26\
    88574043761 -49 50068619;-107483587529 -45 50068588;-226297767531 -47 50068587;28454566406\
    89 -50 50068556;8236708017715 -51 50068555;-8798500141273 -51 50068524;411310798585 -51 50\
    068523;-3981490759423 -50 50068492;7272302035847 -51 50068491;-206248102495 -47 50067855;-\
    9747881048243 -51 50067853;11845626265559 -51 50067852;1044303507203 -50 50067823;-3069783\
    75737 -48 50067821;-2156657061253 -48 50067820;-1325905319931 -48 50067819;141068506471 -4\
    6 50067756;3531685452409 -50 50067755;-643048079427 -49 50067692;674583992487 -47 50067691\
    \x3b3899613338575 -49 50067660;7674117605637 -51 50067659;1495307308165 -50 50067596;60101\
    18589713 -50 50067595;-4067846189259 -49 50067564;-9533331528007 -51 50067563;55737654095 \
    -47 50067532;-3233354938791 -50 50067531;-2437101447301 -50 50067500;1042790451121 -49 500\
    67499;1195050894467 -49 50003343;-595676165793 -51 50003341;-130419922957 -45 50003340;-61\
    73843325763 -51 50003311;4453683732267 -50 50003309;3657408646141 -51 50003308;34352098754\
    43 -51 50003307;17038935688949 -51 50003244;4562243993931 -50 50003243;16240184942641 -51 \
    50003180;-3896743052053 -50 50003179;4414776112361 -50 50003084;-1027537050555 -49 5000308\
    3;-8128005415479 -50 50003052;-4002796813923 -51 50003051;-613727380947 -48 50003020;-3741\
    067286181 -51 50003019;3155212124359 -50 50002988;56406014691 -43 50002987;-2120586473673 \
    -49 50002956;-4222633905115 -51 50002955;5019903388791 -51 50002319;14977531147357 -51 500\
    02317;11977452841727 -51 50002316;-1301870454937 -48 50002287;-806374404563 -47 50002285;6\
    989940807003 -51 50002284;-5626294484741 -51 50002283;-527972025031 -49 50002220;-31308122\
    57319 -51 50002219;885633877575 -47 50002156;-914783237627 -50 50002155;-1059760616707 -5\
    0 50002060;-10747236297381 -51 50002059;6305421945487 -51 50002028;-5284584458985 -51 5000\
    2027;11115192556583 -51 50001996;4292770473235 -51 50001995;3266485528181 -50 50001964;-25\
    04834147743 -50 50001963;-13874401099533 -51 49937775;-3358729477553 -50 49937773;26351206\
    74887 -50 49937772;-436961114507 -49 49937771;241820861065 -47 49937707;-3407998163443 -5\
    1 49937611;328276754855 -50 49937547;-307341455993 -49 49937484;-7572294729505 -51 4993748\
    3;818562907353 -49 49937451;4464445633791 -51 49937419;1135502032701 -51 49936751;13976278\
    086773 -51 49936749;-10792643502947 -51 49936748;-131822003113 -49 49936747;1349530887229\
    3 -51 49936683;1686661712869 -51 49936587;-5035990955545 -50 49936523;731584768435 -50 499\
    36460;3589833944311 -51 49936459;95886830235 -49 49936427;-57997709169 -45 49872239;161773\
    87737577 -51 49872237;-4372639112075 -50 49872236;-1727147921895 -49 49872235;133551586622\
    9 -48 49872171;3765026767561 -51 49872011;-665734003987 -51 49871948;-4555018027015 -51 49\
    871947;-9607174407883 -51 49871915;-5274477636137 -51 49871883;2762176043635 -51 49871215;\
    -5820111116805 -50 49871213;-12474355552107 -51 49871212;2629873999101 -50 49871211;517995\
    353621 -50 49871147;2140036884223 -51 49870987;-652452832551 -50 49870924;9194861371231 -5\
    1 49870923;-3794881615627 -51 49870891;-15540768518783 -51 49806575;-1708186525917 -51 498\
    06572;-6490062643465 -51 49806571;-324433143175 -49 49806570;401781822543 -51 49806568;166\
    28787840421 -51 49806567;-7402747271077 -51 49806535;-3074269659563 -50 49806475;-10428491\
    42189 -49 49806408;10268677699323 -51 49806407;459372050431 -51 49806347;-12971217992097 -\
    51 49806343;-519320737499 -50 49804527;-5738834647773 -49 49804524;-2915942272609 -51 4980\
    4523;680987865093 -49 49804522;-1593045204295 -50 49804520;1821237960799 -51 49804519;-968\
    2466695473 -51 49804487;-3557816450965 -50 49804455;-322554830921 -51 49804360;-8625393252\
    785 -51 49804359;1103061737257 -51 49804295;-3792199760107 -51 49741039;325147748365 -51 4\
    9741036;5634266076899 -51 49741035;9204610578523 -51 49741034;-1697310774971 -49 49741032;\
    -1335111800085 -50 49741031;5487151607811 -50 49740939;-251159177689 -49 49740872;21045472\
    94199 -50 49740871;2995732018247 -50 49740811;1502014928129 -50 49740807;731089432971 -48 \
    49738991;-364053760793 -48 49738988;-8782145349595 -51 49738987;-2573149525795 -51 4973898\
    6;-1539844018527 -49 49738984;12243777313391 -51 49738983;4795104335523 -50 49738919;-5526\
    779387589 -51 49738824;6927345187447 -51 49738823;-7944258132205 -51 49738759;704146108062\
    9 -51 49282287;7755148906737 -51 49282285;-2284234871807 -51 49282284;19343137524937 -51 4\
    9282283;-599338873123 -49 49282281;1829472810953 -50 49282280;-6307230249541 -51 49282279;\
    -1785700132547 -49 49282247;313262040831 -46 49282183;114168083447 -45 49282120;6353128690\
    263 -51 49282119;5456696217491 -51 49282059;-4173235816429 -51 49282055;2582722369021 -51 \
    49280239;3042836372843 -50 49280237;-8148806982567 -51 49280236;2142016095367 -51 49280235\
    \x3b1624712683855 -50 49280233;-662974558813 -50 49280232;-3110013367115 -51 49280231;3959\
    553549781 -49 49280199;734493398977 -48 49280135;-28939886521 -51 49280072;-1341370065105 \
    -49 49280071;-2716993636199 -51 49280007;1424719030071 -51 49216751;3131739392923 -50 4921\
    6749;2152396925077 -51 49216748;395555221611 -50 49216747;-1930002985531 -51 49216745;1603\
    140226113 -49 49216744;-1569845355477 -50 49216743;-478376578623 -46 49216647;449726564326\
    3 -51 49216584;-9419171446919 -51 49216583;-3551539626919 -51 49216523;16681368496345 -51 \
    49216519;174221985711 -48 49214703;7098675777871 -50 49214701;87474630935 -47 49214700;-65\
    4942588049 -50 49214699;-321199132753 -47 49214697;-9311191768627 -51 49214696;-1966086100\
    69 -46 49214695;-27184368701 -49 49214599;-13171789786933 -51 49214536;6262072099201 -51 4\
    9214535;5405094688795 -51 49214471;816957319945 -48 45612303;725361674595 -48 45612299;-68\
    10777464855 -51 45612298;-800557449015 -51 45612296;3110378605407 -51 45612271;-6078088471\
    583 -51 45612267;-13943971274171 -51 45612266;8831319610381 -51 45612264;6378614872815 -5\
    1 45612263;1041847643165 -49 45612232;1112717605665 -49 45612231;-322726102403 -50 4561220\
    0;-5675925154285 -51 45612199;-1910989863323 -51 45612136;443386606643 -50 45612135;699953\
    2191625 -51 45612104;911214193499 -51 45612103;3051528557129 -50 45612072;8526311651 -50 4\
    5612071;-8213092641137 -51 45612040;542149334065 -47 45612039;-1654972881921 -51 45610255;\
    -243947546071 -50 45610251;8445881792843 -51 45610250;-7531759137745 -51 45610248;72152314\
    40889 -51 45610223;-5587359202529 -50 45610219;-715380245303 -50 45610218;74370440433 -50 \
    45610216;1888900598821 -49 45610215;5811124740971 -51 45610184;-327393311095 -51 45610183;\
    -483274796031 -50 45610152;7453256488635 -51 45610151;165485979221 -49 45610088;-251019533\
    725 -51 45610087;9682682817849 -51 45610056;4057235447033 -51 45610055;-4611813425783 -51 \
    45609992;4475714136555 -51 45609991;493929546089 -50 45546767;7954921160691 -51 45546763;3\
    141573251687 -50 45546762;99040854753 -47 45546760;499168730433 -50 45546735;-252645927755\
    3 -51 45546731;-2470357987465 -51 45546730;7737547502997 -51 45546728;-3605900498265 -51 4\
    5546727;102785157949 -45 45546664;568022841561 -48 45546663;-579893102229 -50 45546600;-23\
    55767551093 -51 45546599;2281190822727 -49 45546568;-19808490812513 -51 45546567;-24561530\
    74867 -51 45546536;521150665333 -48 45546535;-2116239609843 -51 45546504;816839377189 -49 \
    45546503;9751594084537 -51 45544719;1661591853575 -50 45544715;-1242258435461 -51 45544714\
    \x3b31165345951 -48 45544712;-3508469729127 -51 45544687;-9263070662589 -50 45544683;-1472\
    521022561 -50 45544682;7754071155899 -50 45544680;1460904344055 -49 45544679;600897583953 \
    -49 45544616;10180463889917 -51 45544615;-6919007210849 -51 45544552;3211627402063 -51 455\
    44551;874415424355 -50 45544520;-14952755476403 -51 45544519;2103014893285 -50 45544456;-5\
    393665028043 -51 45544455;-9127014982345 -51 45088015;-2203189261783 -51 45088013;49372654\
    13985 -51 45088011;-1266628478551 -49 45088009;-1794087242029 -50 45088008;-3856378091625 \
    -51 45087951;21392986675 -46 45087949;4770192988995 -51 45087947;-13480291722061 -51 45087\
    945;-3089827174115 -49 45087944;8320533137719 -51 45087943;500312472627 -51 45087942;56975\
    9133887 -49 45087849;-107483587529 -45 45087848;-226297767531 -47 45087847;2688574043761 -\
    49 45087846;2845456640689 -50 45087785;-3981490759423 -50 45087784;7272302035847 -51 45087\
    783;8236708017715 -51 45087782;-8798500141273 -51 45087752;411310798585 -51 45087750;14106\
    8506471 -46 45083951;-206248102495 -47 45083949;-643048079427 -49 45083947;11845626265559 \
    -51 45083945;-9747881048243 -51 45083913;3899613338575 -49 45083881;3531685452409 -50 4508\
    3855;1044303507203 -50 45083853;674583992487 -47 45083851;-2156657061253 -48 45083849;-306\
    978375737 -48 45083848;7674117605637 -51 45083847;-1325905319931 -48 45083846;-40678461892\
    59 -49 45083785;-9533331528007 -51 45083782;1495307308165 -50 45083753;6010118589713 -50 4\
    5083750;55737654095 -47 45083689;-3233354938791 -50 45083686;-2437101447301 -50 45083657;1\
    042790451121 -49 45083654;17038935688949 -51 44956975;1195050894467 -49 44956973;-13041992\
    2957 -45 44956969;16240184942641 -51 44956941;-595676165793 -51 44956937;4562243993931 -5\
    0 44956879;-1258217339811 -50 44956873;278470340107 -49 44956872;3435209875443 -51 4495687\
    0;-8128005415479 -50 44956809;-4002796813923 -51 44956806;4414776112361 -50 44956749;-2120\
    586473673 -49 44956745;-8332782107335 -51 44956742;-613727380947 -48 44956685;315521212435\
    9 -50 44956681;10698872474715 -51 44956678;-527972025031 -49 44948911;11977452841727 -51 4\
    4948909;14977531147357 -51 44948845;5019903388791 -51 44948781;885633877575 -47 44948749;-\
    3130812257319 -51 44948687;6989940807003 -51 44948685;-806374404563 -47 44948683;-13018704\
    54937 -48 44948681;-914783237627 -50 44948680;-5626294484741 -51 44948678;6305421945487 -5\
    1 44948621;-5284584458985 -51 44948614;-1059760616707 -50 44948557;-10747236297381 -51 449\
    48550;3266485528181 -50 44948525;-2504834147743 -50 44948518;11115192556583 -51 44948493;4\
    292770473235 -51 44948486;383271305921 -46 43515119;-2432553387235 -50 43515114;8026142697\
    051 -50 43515112;-2705590962311 -50 43515111;10977347414277 -51 43515079;-12524481637493 -\
    51 43515047;3911608424689 -51 43514952;5800691561429 -51 43514951;505961525041 -50 4351491\
    9;5214580970251 -51 43514887;-5937165420975 -50 43512911;8820758102015 -51 43512906;123896\
    16815673 -51 43512904;-14374480566415 -51 43512903;1161843444623 -51 43512901;-18789551858\
    95 -49 43512900;-12339431176859 -51 43512899;-16269692658065 -51 43512898;-5457009293189 -\
    50 43512834;-301174829409 -51 43449583;6813579193285 -50 43449578;-722606663809 -50 434495\
    76;33891498681927 -52 43449575;241820861065 -47 42990799;-13874401099533 -51 42990797;2635\
    120674887 -50 42990793;-10125457118549 -51 42990791;-436961114507 -49 42990790;-3073414559\
    93 -49 42990633;5120999143501 -51 42990631;-7572294729505 -51 42990630;818562907353 -49 42\
    990598;1135502032701 -51 42974447;13495308872293 -51 42974445;1686661712869 -51 42974441;-\
    10792643502947 -51 42974440;-131822003113 -49 42974439;13976278086773 -51 42974407;7315847\
    68435 -50 42974280;3589833944311 -51 42974279;-5035990955545 -50 42974247;95886830235 -49 \
    42974215;-1708186525917 -51 40893647;-2753853895281 -48 40893643;-324433143175 -49 4089364\
    1;-3500482724267 -50 40893639;16628787840421 -51 40893638;-3074269659563 -50 40893574;-371\
    2024518325 -51 40893479;10268677699323 -51 40893478;-12971217992097 -51 40893446;-57388346\
    47773 -49 40885455;-2915942272609 -51 40885452;-519320737499 -50 40885451;680987865093 -4\
    9 40885449;-9682466695473 -51 40885448;-1593045204295 -50 40885447;1821237960799 -51 40885\
    446;-3557816450965 -50 40885382;-322554830921 -51 40885287;-8625393252785 -51 40885286;110\
    3061737257 -51 40885254;325147748365 -51 40631503;5634266076899 -51 40631500;-379219976010\
    7 -51 40631499;9204610578523 -51 40631497;-1697310774971 -49 40631495;-1335111800085 -50 4\
    0631494;5487151607811 -50 40631430;2995732018247 -50 40631398;-251159177689 -49 40631335;2\
    104547294199 -50 40631334;1502014928129 -50 40631302;-364053760793 -48 40623311;-878214534\
    9595 -51 40623308;731089432971 -48 40623307;-2573149525795 -51 40623305;-1539844018527 -4\
    9 40623303;12243777313391 -51 40623302;4795104335523 -50 40623238;-5526779387589 -51 40623\
    143;6927345187447 -51 40623142;-7944258132205 -51 40623110;-57997709169 -45 40500591;-4372\
    639112075 -50 40500588;-1727147921895 -49 40500587;1335515866229 -48 40500523;161773877375\
    77 -51 40500427;-5274477636137 -51 40500363;-665734003987 -51 40500300;-4555018027015 -51 \
    40500299;-9607174407883 -51 40500267;3765026767561 -51 40500235;2762176043635 -51 40484207\
    \x3b-12474355552107 -51 40484204;2629873999101 -50 40484203;517995353621 -50 40484139;-582\
    0111116805 -50 40484043;-652452832551 -50 40483916;9194861371231 -51 40483915;-37948816156\
    27 -51 40483883;2140036884223 -51 40483851;725361674595 -48 7339244;816957319945 -48 73392\
    43;-6810777464855 -51 7339241;1041847643165 -49 7339240;-800557449015 -51 7339239;-4637046\
    6659 -45 7339211;-13943971274171 -51 7339209;13282190033041 -51 7339207;6378614872815 -51 \
    7339206;-322726102403 -50 7339143;-5675925154285 -51 7339142;3051528557129 -50 7339080;-19\
    10989863323 -51 7339079;225956459147 -49 7339078;6999532191625 -51 7339047;911214193499 -5\
    1 7339046;-8213092641137 -51 7339015;542149334065 -47 7339014;-243947546071 -50 7331052;-1\
    654972881921 -51 7331051;8445881792843 -51 7331049;5811124740971 -51 7331048;-753175913774\
    5 -51 7331047;-5587359202529 -50 7331020;7215231440889 -51 7331019;-715380245303 -50 73310\
    17;-327393311095 -51 7331016;74370440433 -50 7331015;1888900598821 -49 7331014;-4832747960\
    31 -50 7330951;7453256488635 -51 7330950;165485979221 -49 7330887;-251019533725 -51 733088\
    6;9682682817849 -51 7330855;4057235447033 -51 7330854;-4611813425783 -51 7330823;447571413\
    6555 -51 7330822;7954921160691 -51 7077100;493929546089 -50 7077099;3141573251687 -50 7077\
    097;99040854753 -47 7077095;-2498408632509 -50 7077065;8735884963863 -51 7077063;-36059004\
    98265 -51 7077062;102785157949 -45 7076971;-2456153074867 -51 7076967;544586753447 -47 707\
    6966;-579893102229 -50 7076935;-2355767551093 -51 7076934;2281190822727 -49 7076875;-21162\
    39609843 -51 7076871;-16541133303757 -51 7076870;-1242258435461 -51 7060844;31165345951 -4\
    8 7060843;1661591853575 -50 7060779;9751594084537 -51 7060715;-1472521022561 -50 7060684;7\
    754071155899 -50 7060683;-9263070662589 -50 7060681;-3508469729127 -51 7060679;14609043440\
    55 -49 7060678;600897583953 -49 7060587;10180463889917 -51 7060582;-6919007210849 -51 7060\
    555;3211627402063 -51 7060550;2103014893285 -50 7060523;-5393665028043 -51 7060518;8744154\
    24355 -50 7060491;-14952755476403 -51 7060486;383271305921 -46 3144907;6112240639807 -51 3\
    144904;8026142697051 -50 3144903;-2705590962311 -50 3144902;-11512558587411 -51 3144806;39\
    11608424689 -51 3144743;5800691561429 -51 3144742;5214580970251 -51 3144710;-593716542097\
    5 -50 3128363;8820758102015 -51 3128360;12389616815673 -51 3128359;-14374480566415 -51 312\
    8358;-1878955185895 -49 3128357;1161843444623 -51 3128355;-12339431176859 -51 3128354;-162\
    69692658065 -51 3128353;-5457009293189 -50 3128321;-301174829409 -51 2620619;681357919328\
    5 -50 2620616;-722606663809 -50 2620615;33891498681927 -52 2620614;1693859034877 -51 27023\
    245238632448;-2192576839797 -51 27023245238603776;-6848415680399 -50 27023245238600192;-25\
    25824270739 -50 27023245238599744;-8756402163319 -51 27023245238599688;2176919504731 -49 2\
    7023245234438144;10233885183907 -51 27023245234409472;-6396576614995 -51 27023245234405888\
    \x3b18568918040717 -51 27023245234405440;-2094436868837 -51 27023245234405384;-15546698011\
    073 -51 27023245232340992;-3460352260171 -51 27023245232312320;-26389204644427 -51 2702324\
    5232308288;7840675472735 -51 27023245232308232;-426574713767 -51 27023245230215168;-116008\
    98989517 -51 27023245230211584;8867494929559 -51 27023245230211136;11016478618283 -51 2702\
    3245230211080;9017759349261 -51 27023245095997440;77463980601 -44 27023245095993856;-38970\
    7855957 -51 27023245095993408;37149282945 -50 27023245095993352;3395583286693 -50 27023244\
    963876864;-4993355913141 -51 27023244963873280;14244455505109 -51 27023244963872832;-18482\
    58568945 -50 27023244963872776;-1048734475159 -51 27023244961779712;5129447009119 -51 2702\
    3244961776128;-1438067515267 -49 27023244961775680;7464296664853 -51 27023244961775624;-28\
    14096523017 -51 27023244894670848;2596766738055 -51 27023244894667264;-379550556319 -48 27\
    023244894666816;-128910198371 -44 27023244894666760"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 18 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ)
    orbit (18 : Fin 376) 18 358 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (18 : Fin 376)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (18 : Fin 376) 18 64 294 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (18 : Fin
      376) 82 64 230 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (18 : Fin
      376) 146 64 166 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (18 : Fin
      376) 210 64 102 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (18 : Fin
      376) 274 64 38 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq, part320_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 18 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 18 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows018Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows019Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 19 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "24293330748587 -51 2739;301324403\
    6881 -51 2740;5055496911603 -51 2743;717438852315 -51 2744;-7026193083265 -51 2745;-2322640770\
    523 -51 2746;10535630377191 -51 902;-482552003717 -51 1132;-6462105018277 -50 2749;11791298293\
    553 -51 2750;-2203124966687 -51 2747;-2542863357409 -51 2748;1107205700575 -50 2751;3071262005\
    85 -46 2752;-918222301935 -51 1366;19511989914105 -51 1728;-1599159800223 -51 1364;56427836803\
    57 -51 1726;2678924524751 -51 2082;-1931771201465 -50 2305;439703216221 -48 2526;-376517239420\
    3 -50 2753;2701079468529 -51 2754;-5407558444647 -50 2755;4117971318685 -51 2757;634442409171\
    7 -51 2756;16314295756435 -51 2758;8641540998485 -51 2759;16788985667683 -51 2761;-57802852289\
    81 -51 2760;-9216174190941 -51 2762;-3452767263727 -51 2763;-19906363480121 -51 2764;127537319\
    3851 -51 2813;-404636027835 -51 2814;-13966508147809 -51 2817;-655788427175 -50 2818;773836474\
    015 -50 2815;5206951665749 -51 2816;-589487878903 -48 2819;-8660575192717 -51 2820;30535504732\
    9 -48 2823;5071714022485 -51 2824;1732579733465 -50 2821;1642668257037 -51 2822;-135529371041\
    1 -51 2825;2189680041159 -49 2826;8426138138659 -50 2827;6124659685267 -50 2828;4114009968313 \
    -50 2829;7217849512769 -51 2830;12297616112997 -51 2832;-484778508347 -48 2831;1151356342333 -\
    51 2833;-2697718474425 -51 2834;-1124273694713 -51 2836;-6585768055625 -50 2835;237150597303 -\
    51 2837;-12873321221377 -51 2838;-2953135514281 -51 2839;6128737230643 -51 2840;4830686550523 \
    -51 2842;7263293448355 -51 2841;-14214386109623 -51 2843"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (19 : Fin 376) 19 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (19 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (19 : Fin 376)) 4503599627370496 true 19 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-2305962205023 -50 2845;246601872\
    5511 -50 2844;3474289858455 -51 2846;5129600075293 -50 2847;-1162082891869 -49 2848;-614706479\
    9947 -51 2849;-8990045134461 -51 2850;-7425432135533 -50 2852;-2944122786827 -50 2851;10944892\
    97393 -48 2853;554010568407 -51 2854;-5374312422121 -50 2856;-283815861761 -49 2855;2198747316\
    877 -50 2857;-4864679119799 -50 2858;-6802335399839 -51 2859;17025744878713 -51 2860;-25853063\
    4653 -48 2765;-1264278765923 -51 2766;2029614307063 -49 2769;11738527911867 -51 2770;-41849480\
    47667 -51 2767;-7998484457821 -51 2768;5740760659245 -51 2771;-630543222021 -51 2772;-27191939\
    69417 -50 2775;203767442351 -48 2776;8204641712027 -50 2773;-4566852446791 -51 2774;-190327527\
    5223 -51 2777;6290881188999 -51 2778;2562441274089 -51 2779;3708450390955 -51 2780;16858085879\
    75 -49 2781;-2110775025979 -50 2782;-2364042304363 -50 2784;-613243164203 -47 2783;-1835380587\
    867 -49 2785;-159567963199 -46 2786;-163095404751 -46 2788;6060904658975 -50 2787;341377905208\
    3 -51 2789;-113379528125 -49 2790;2199938912445 -51 2791;4881323929705 -51 2792;3335886782651 \
    -50 2794;-3777299859511 -49 2793;-656761399793 -51 2795;9257591917475 -50 2797;-5124092299181 \
    -50 2796;-11572038745747 -50 2798;-15537929720597 -51 2799;5168224992475 -50 2800;900068960671\
    7 -51 2801;1889882212611 -51 2802;-324471600171 -48 2804;-5982190303397 -51 2803;450365862030\
    7 -51 2805;-8011974853631 -51 2806;-9549518646575 -51 2808;9042201464323 -51 2807;146202069800\
    1 -49 2809;-3041942995351 -51 2810;-8403511617667 -51 2811"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (19 : Fin 376) 83 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (19 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (19 : Fin 376)) 4503599627370496 true 83 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-3152901328935 -49 2812;353280891\
    2257 -51 2861;-11587031435105 -51 2863;8742660543519 -51 2862;199771455141 -51 2864;-303905278\
    0553 -51 2866;9359174037469 -51 2865;-2003006426771 -50 2867;1892267312779 -49 2868;-124647503\
    1109 -50 2870;-12264395307277 -51 2869;2506421944815 -50 2871;1406966718739 -51 2873;332367482\
    9785 -50 2872;11727057613333 -51 2874;1401372682599 -48 2875;2536432805513 -51 2877;-228736256\
    7785 -50 2876;-7789042539505 -51 2878;1400682633311 -51 2879;3305541619657 -51 2881;1087326705\
    397 -51 2880;571749191181 -48 2882;611527425187 -49 2884;-134156708767 -45 2883;866022001421 -\
    50 2885;58460038061 -50 2887;-4720470078483 -51 2886;514705691195 -51 2888;1492579121729 -51 2\
    889;-3595683590305 -50 2890;-3116456061901 -50 2892;33532059310011 -51 2891;10623959369655 -5\
    1 2893;-8030010887931 -51 2895;4003898786579 -51 2894;-3919447225621 -51 2896;-3580267355305 -\
    50 2897;-1260076026361 -49 2899;-1175006320581 -48 2898;-789211246177 -48 2900;1994270388295 -\
    48 2901;2462241156265 -49 2902;7207807672351 -51 2904;-1825989879535 -50 2903;1907329767277 -5\
    0 2905;7546602697751 -51 2906;-1813880832579 -49 2909;-3909231208751 -49 2910;935336471121 -5\
    1 2907;-5523759232763 -51 2908;-17098218029965 -51 2911;-445237493065 -48 2912;-869979089543 -\
    47 2915;2745650854593 -51 2916;-11987948469847 -51 2913;1249752456355 -47 2914;3626583765141 -\
    49 2917;1670058599741 -49 2918;-1720507981689 -49 2919;4753963611997 -50 2920;-9886827288957 -\
    51 2921;-2123232661049 -48 2922;-4817539322523 -51 2924"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (19 : Fin 376) 147 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (19 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (19 : Fin 376)) 4503599627370496 true 147 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "1898694518203 -49 2923;-520836382\
    135 -47 2925;2224050107807 -48 2926;4115130238691 -50 2928;15069097095331 -51 2927;-6439251967\
    287 -50 2929;-6845007009 -43 2930;-4509693119839 -51 2931;5540051643399 -51 2932;-610760886595\
    5 -50 2934;-2493227790503 -51 2933;-6732163912419 -51 2935;-6168112629113 -51 2937;-3082715202\
    247 -51 2936;-10775543024135 -51 2938;-9171635461091 -51 2939;4597706108821 -51 2940;-74313802\
    36635 -50 2941;3289309615023 -51 2942;1814015736247 -50 2944;4694215120027 -50 2943;1030327968\
    4155 -50 2945;-4818522673495 -51 2946;14262737989825 -51 2948;-6942299295609 -51 2947;58802107\
    87915 -50 2949;20609165242223 -51 2950;1727723828173 -49 2951;-957719771073 -51 2952;824249644\
    1723 -51 2997;12143721126177 -51 2999;-6039025836179 -51 2998;-129642614963 -49 3000;305238085\
    9135 -49 3002;591278904537 -48 3001;-2009280620897 -51 3003;1385606607557 -49 3004;-1092752273\
    989 -49 3005;672991671365 -49 3006;-3108320557913 -49 3007;-779973899667 -47 3009;273027978982\
    7 -50 3008;4169994781629 -50 3010;-2052746892051 -49 3011;-2743096480723 -51 3013;-10991422466\
    661 -51 3012;-1064419861181 -47 3014;-3304892566723 -51 3015;-9766699878701 -51 3016;-22039641\
    979823 -51 3017;-9021743005521 -50 3018;-8143657420815 -51 3020;-152961821781 -46 3019;-510125\
    8618397 -51 3021;-1357024084043 -49 3023;-2899880509187 -51 3022;8468532745981 -51 3024;-49060\
    88371971 -51 3025;-1267168182301 -51 3026;-17440192742723 -51 3027;-1087977549807 -51 3028;104\
    3992252547 -49 3029;-3377808070785 -49 3031;2459118289335 -49 3030"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (19 : Fin 376) 211 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (19 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (19 : Fin 376)) 4503599627370496 true 211 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-3470450784389 -51 3032;-31593026\
    1395 -47 3033;2362441923981 -50 3035;-263739762275 -51 3034;2307347092457 -51 3036;-1227815397\
    1659 -51 3037;-11037353478583 -50 3038;35817984517 -47 3039;-2093456420757 -51 3040;4724652861\
    745 -50 2953;-3029447991597 -51 2955;-3635286917303 -50 2954;5905180113459 -51 2956;-525528985\
    2247 -51 2958;1615763800921 -50 2957;-7190130845125 -50 2959;86760456945 -47 2960;251644436294\
    5 -50 2961;1627907912917 -50 2962;9412490956597 -51 2963;178411061581 -48 2965;10455896557317 \
    -51 2964;-14343924096735 -51 2966;-3038107368327 -51 2967;5046939020333 -50 2969;131738604436\
    1 -50 2968;9019317295 -44 2970;-9974794170035 -51 2971;-1112228369567 -49 2972;-6135829178691 \
    -50 2973;9473716120991 -51 2974;14451634974009 -51 2976;-8407884527059 -51 2975;-497281585515\
    5 -50 2977;4488085839091 -50 2979;2744557654145 -50 2978;-3720046935873 -51 2980;-109839467480\
    63 -51 2981;3029247777237 -50 2982;2334050287265 -48 2983;-16558792129557 -51 2984;-3265075944\
    17 -51 2985;27947256275359 -51 2987;-7081412844185 -51 2986;1126404600383 -51 2988;32654850591\
    97 -49 2989;-3945018943215 -50 2991;1720188678129 -50 2990;19663754167509 -51 2992;35533381854\
    09 -49 2993;-908057711937 -49 2994;8810281539103 -51 2995;953469441741 -49 2996;254886339051 -\
    49 3041;-1126558568955 -51 3043;1219184697325 -50 3042;3561240949721 -49 3044;14355972201775 -\
    51 3046;11573193818969 -50 3045;6849922221563 -51 3047;-12304003068727 -51 3048;9559183475947 \
    -51 3050;-11686950584627 -51 3049;-11770271113047 -51 3051"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (19 : Fin 376) 275 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (19 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (19 : Fin 376)) 4503599627370496 true 275 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "-3524698399349 -51 3052;325881906\
    8533 -51 3054;-2218853362147 -48 3053;3167809022453 -51 3055;16294518003579 -51 3056;241407929\
    35 -44 3058;-223271042535 -51 3057;-240062743269 -47 3059;-1937967602515 -51 3060;834916026555\
    5 -51 3062;-743817876933 -49 3061;1682176664231 -51 3063;6528096120555 -50 3064;-1363224578464\
    7 -51 3066;-3080848639501 -49 3065;-4101234934487 -50 3067;-38559367529 -51 3069;-415264961386\
    9 -51 3068;10120220656213 -51 3070;-7419996626615 -51 3071;-5044456448213 -50 3072;-1987237416\
    57 -48 3074;7102054410625 -51 3073;1148859479847 -49 3075;480683966759 -47 3076;-1482455519538\
    7 -51 3078;-1163581074881 -50 3077;1010845517073 -50 3079;-179721489947 -47 3080;575380622215 \
    -50 3082;-3076492545215 -50 3081;-821049714811 -47 3083;-16678774707103 -51 3084;-291704023375\
    1 -51 3085;-8031215641851 -50 3087;-963348514051 -49 3086;-8387769946375 -50 3088"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (19 : Fin 376) 339 37 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (19 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (19 : Fin 376)) 4503599627370496 true 339 37 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-2917040233751 -51 27039187962167808;\
    1010845517073 -50 27039187953782784;-8387769946375 -50 27039187953779200;-14824555195387 -\
    51 27039187951685632;-8031215641851 -50 27039187951682048;-1163581074881 -50 2703918794958\
    8480;-963348514051 -49 27039187949584896;-821049714811 -47 27039187945390592;575380622215 \
    -50 27039187943293440;-3076492545215 -50 27039187941196288;-179721489947 -47 2703918782166\
    2208;480683966759 -47 27039187806982144;-16678774707103 -51 27039187806978560;-19379676025\
    15 -51 27039119511158784;1682176664231 -51 27039119509061632;8349160265555 -51 27039119506\
    964480;-743817876933 -49 27039119504867328;-240062743269 -47 27039119502770176;2414079293\
    5 -44 27039119500673024;-223271042535 -51 27039119498575872;3167809022453 -51 270391193643\
    58144;-5044456448213 -50 27039119242691072;-4101234934487 -50 27039119234306048;1148859479\
    847 -49 27039119234302464;3258819068533 -51 27039119232237568;-13632245784647 -51 27039119\
    232208896;-198723741657 -48 27039119232205312;-2218853362147 -48 27039119230140416;-308084\
    8639501 -49 27039119230111744;7102054410625 -51 27039119230108160;10120220656213 -51 27039\
    119225913856;-38559367529 -51 27039119223816704;-4152649613869 -51 27039119221719552;16294\
    518003579 -51 27039119102214144;-3524698399349 -51 27039119095922688;6528096120555 -50 270\
    39119087505408;-7419996626615 -51 27039119087501824;-11770271113047 -51 27039114945626120;\
    3561240949721 -49 27039114939338752;9559183475947 -51 27039114939334664;-1126558568955 -5\
    1 27039114937237512;6849922221563 -51 27039114930950144;-11686950584627 -51 27039114930946\
    056;14355972201775 -51 27039114928852992;1219184697325 -50 27039114928848904;1157319381896\
    9 -50 27039114926751752;254886339051 -49 27039114792538112;-12304003068727 -51 27039114792\
    534024;-11037353478583 -50 27036989006024704;-2093456420757 -51 27036989003927552;35817984\
    517 -47 27036988999733248;-3470450784389 -51 27036988997636096;2459118289335 -49 270369889\
    95538944;2307347092457 -51 27036988989247488;-263739762275 -51 27036988987150336;953469441\
    741 -49 27036988871806976;-908057711937 -49 27036988869709824;8810281539103 -51 2703698886\
    5515520;-3377808070785 -49 27036988863447040;27947256275359 -51 27036988863418368;-3159302\
    61395 -47 27036988861349888;1126404600383 -51 27036988861321216;3265485059197 -49 27036988\
    859224064;-7081412844185 -51 27036988857126912;-791288509617 -49 27036988855029760;3692800\
    097925 -50 27036988852932608;3553338185409 -49 27036988850835456;1720188678129 -50 2703698\
    8848738304;1043992252547 -49 27036988785823744;-326507594417 -51 27036988781629440;-220396\
    41979823 -51 27036851902644224;-3304892566723 -51 27036851900547072;-10991422466661 -51 27\
    036851894255616;-9766699878701 -51 27036851833438208;-1064419861181 -47 27036851827146752;\
    -6135829178691 -50 27036851701317632;-656003152523 -49 27036851692929024;-823610216127 -4\
    9 27036851690831872;1317386044361 -50 27036851686637568;-1087977549807 -51 270368516341765\
    12;2730279789827 -50 27036851625820160;-152961821781 -46 27036851625791488;-1267168182301 \
    -51 27036851625787904;-5101258618397 -51 27036851623694336;-17440192742723 -51 27036851623\
    690752;178411061581 -48 27036851619528704;-8143657420815 -51 27036851619496448;-2899880509\
    187 -51 27036851617399296;4169994781629 -50 27036851497893888;-2052746892051 -49 270368514\
    91602432;-8691015732531 -50 27036851485310976;-4906088371971 -51 27036851483185152;8468532\
    745981 -51 27036851483181568;-16558792129557 -51 27036851365741056;-779973899667 -47 27036\
    851363676160;14451634974009 -51 27036851363643904;-4972815855155 -50 27036851359449600;-31\
    08320557913 -49 27036851357384704;3029247777237 -50 27036851357352448;2334050287265 -48 27\
    036851355255296;9934193756957 -50 27036851351093248;-8407884527059 -51 27036851351060992;-\
    9021743005521 -50 27036851348967424;1774037671005 -50 27036851348963840;-10983946748063 -5\
    1 27036851346866688;-3720046935873 -51 27036851344769536;9473716120991 -51 270368513426723\
    84;2744557654145 -50 27036851340575232;-957719771073 -51 27035889360179200;1727723828173 -\
    49 27035889358082048;1814015736247 -50 27035889351790592;15788036694815 -51 27035889347596\
    288;4694215120027 -50 27035889345499136;14262737989825 -51 27035889343401984;3236958681805\
    3 -51 27035889339207680;-6942299295609 -51 27035889337110528;3289309615023 -51 27035889270\
    001664;7207807672351 -51 27034789848551424;3098492432995 -50 27034789842259968;-3919447225\
    621 -51 27034789840162816;-15190545598541 -51 27034789835968512;4003898786579 -51 27034789\
    833871360;-789211246177 -48 27034789831774208;2728464750229 -49 27034789827579904;-1175006\
    320581 -48 27034789825482752;10623959369655 -51 27034789758373888;3305541619657 -51 270345\
    15239108608;1087326705397 -51 27034515234914304;1400682633311 -51 27034515232817152;-77890\
    42539505 -51 27034515230720000;2536432805513 -51 27034515226525696;-2287362567785 -50 2703\
    4515224428544;11727057613333 -51 27034515157319680;1401372682599 -48 27034515090210816;-31\
    16456061901 -50 27034514970644480;33532059310011 -51 27034514966450176;-3595683590305 -50 \
    27034514964353024;866022001421 -50 27034514962255872;1406966718739 -51 27034514958090240;6\
    11527425187 -49 27034514958061568;3323674829785 -50 27034514955993088;-134156708767 -45 27\
    034514955964416;514705691195 -51 27034514953867264;1492579121729 -51 27034514951770112;584\
    60038061 -50 27034514949672960;-4720470078483 -51 27034514947575808;2506421944815 -50 2703\
    4514888884224;571749191181 -48 27034514880466944;-6039025836179 -51 27034513427136576;5912\
    78904537 -48 27034513422942272;8242496441723 -51 27034513355833408;672991671365 -49 270345\
    13288724544;-129642614963 -49 27034513091592704;-2009280620897 -51 27034513087397952;-1092\
    752273989 -49 27034513020289088;1385606607557 -49 27034512953180224;12143721126177 -51 270\
    34512823157248;-3029447991597 -51 27034512823156800;6954233584293 -51 27034512818962496;47\
    24652861745 -50 27034512816865344;1627907912917 -50 27034512814768192;5905180113459 -51 27\
    034512810573888;-7190130845125 -50 27034512808476736;2516444362945 -50 27034512806379584;8\
    6760456945 -47 27034512804282432;-3635286917303 -50 27034512802185280;1615763800921 -50 27\
    034512800088128;199771455141 -51 27034497782386688;-1246475031109 -50 27034497782382656;-1\
    1587031435105 -51 27034497778188352;-2003006426771 -50 27034497773998080;-12264395307277 -\
    51 27034497773994048;-3039052780553 -51 27034497769803776;8742660543519 -51 27034497769799\
    744;9359174037469 -51 27034497767702592;3532808912257 -51 27034497700597760;1892267312779 \
    -49 27034497700593728;-6845007009 -43 27034378068590592;4115130238691 -50 2703437806439628\
    8;15069097095331 -51 27034378062299136;-4509693119839 -51 27034377995190272;-643925196728\
    7 -50 27034377793863680;2224050107807 -48 27034377726754816;4597706108821 -51 270343775987\
    96288;-4817539322523 -51 27034377594634240;-6107608865955 -50 27034377594601984;1898694518\
    203 -49 27034377592537088;-2493227790503 -51 27034377592504832;-7431380236635 -50 27034377\
    590407680;-6732163912419 -51 27034377584116224;-9171635461091 -51 27034377582019072;-61681\
    12629113 -51 27034377579921920;-3082715202247 -51 27034377577824768;-2123232661049 -48 270\
    34377525428224;5540051643399 -51 27034377510715904;-520836382135 -47 27034377458319360;-10\
    775543024135 -51 27034377443607040;4753963611997 -50 27034214658474496;-3909231208751 -49 \
    27034214654280192;-5523759232763 -51 27034214652183040;2745650854593 -51 27034214647988736\
    \x3b1249752456355 -47 27034214645891584;7546602697751 -51 27034214578782720;-988682728895\
    7 -51 27034214511673856;-445237493065 -48 27034214249533440;1670058599741 -49 270342142432\
    38400;17025744878713 -51 27025993818443776;-6802335399839 -51 27025993816346624;1094489297\
    393 -48 27025993814249472;554010568407 -51 27025993812152320;-2944122786827 -50 2702599381\
    0055168;2198747316877 -50 27025993805860864;-4864679119799 -50 27025993803763712;-28381586\
    1761 -49 27025993801666560;-21015116933407 -51 27025993749237760;4503658620307 -51 2702599\
    3747140608;-7425432135533 -50 27025993742974976;-10607747654999 -51 27025993742946304;-598\
    2190303397 -51 27025993740849152;1462020698001 -49 27025993738752000;-2917510810771 -48 27\
    025993734557696;9042201464323 -51 27025993732460544;-8990045134461 -51 27025993667448832;1\
    889882212611 -51 27025993665351680;-2953135514281 -51 27025719209000960;-12873321221377 -5\
    1 27025719206903808;237150597303 -51 27025719204806656;-6585768055625 -50 2702571920061235\
    2;350857372783 -47 27025719137697792;-6796844759245 -51 27025719133503488;6060904658975 -5\
    0 27025719131406336;1151356342333 -51 27025719005577216;-2697718474425 -51 270257189992857\
    60;-3111924293459 -49 27025718997188608;-14214386109623 -51 27025718936342528;-61470647999\
    47 -51 27025718936338944;-484778508347 -48 27025718932176896;7263293448355 -51 27025718932\
    148224;-1162082891869 -49 27025718932144640;-2364042304363 -50 27025718930079744;483068655\
    0523 -51 27025718930047488;5129600075293 -50 27025718925856768;3474289858455 -51 270257189\
    25853184;2466018725511 -50 27025718923756032;-656761399793 -51 27025718806315520;122976161\
    12997 -51 27025718804250624;3335886782651 -50 27025718804218368;9000689606717 -51 27025718\
    802121216;7217849512769 -51 27025718797959168;5168224992475 -50 27025718797926912;-7016720\
    339603 -50 27025718795862016;-3777299859511 -49 27025718795829760;-15537929720597 -51 2702\
    5718793732608;-11572038745747 -50 27025718791635456;6128737230643 -51 27025718789541888;17\
    37907428113 -48 27025718789538304;4881323929705 -51 27025718787441152;-5124092299181 -50 2\
    7025718785344000;-8660575192717 -51 27025427151192576;5206951665749 -51 27025427149095424;\
    2189680041159 -49 27025427144901120;1642668257037 -51 27025427142803968;-404636027835 -51 \
    27025427075695104;4114009968313 -50 27025427008586240;6124659685267 -50 27025426874368512;\
    -630543222021 -51 27025426748539392;-655788427175 -50 27025426746445824;11738527911867 -5\
    1 27025426746442240;6290881188999 -51 27025426742247936;6701853561293 -51 2702542674015078\
    4;-1264278765923 -51 27025426738053632;1685808587975 -49 27025426735956480;3708450390955 -\
    51 27025426731762176;-7998484457821 -51 27025426729665024;-4566852446791 -51 2702542672756\
    7872;-19906363480121 -51 27023794725982208;3119479594365 -48 27023794721787904;41179713186\
    85 -51 27023794719690752;6344424091717 -51 27023794717593600;-3167235363667 -49 2702379471\
    3399296;16788985667683 -51 27023794711302144;-5780285228981 -51 27023794709204992;-5407558\
    444647 -50 27023794642096128;-2322640770523 -51 27023245238632448;717438852315 -51 2702324\
    5234438144;3013244036881 -51 27023245230243840;2701079468529 -51 27023244970168320;3071262\
    00585 -46 27023244965974016;11791298293553 -51 27023244963876864;-2542863357409 -51 270232\
    44961779712;439703216221 -48 27023244959682560;-1931771201465 -50 27023244957585408;195119\
    89914105 -51 27023244955488256;5642783680357 -51 27023244953391104;-482552003717 -51 27023\
    244886282240;-3765172394203 -50 22518545826976256;-7026193083265 -51 22518545826972672;256\
    2441274089 -51 22518545826972224;8426138138659 -50 22518545826972168;-1720507981689 -49 22\
    518545826972161;1107205700575 -50 22518545824879104;5740760659245 -51 22518545824875072;-5\
    89487878903 -48 22518545824875016;-17098218029965 -51 22518545824875009;-6462105018277 -5\
    0 22518545822781952;2029614307063 -49 22518545822777920;-13966508147809 -51 22518545822777\
    864;-1813880832579 -49 22518545822777857;-2203124966687 -51 22518545820684800;-41849480476\
    67 -51 22518545820680768;773836474015 -50 22518545820680712;935336471121 -51 2251854582068\
    0705;2678924524751 -51 22518545818587648;5055496911603 -51 22518545818584064;-190327527522\
    3 -51 22518545818583616;-1355293710411 -51 22518545818583560;3626583765141 -49 22518545818\
    583553;-918222301935 -51 22518545816490496;-1497773780101 -50 22518545816486408;-869979089\
    543 -47 22518545816486401;-1599159800223 -51 22518545814393344;24293330748587 -51 22518545\
    814389760;8204641712027 -50 22518545814389312;1732579733465 -50 22518545814389256;-1198794\
    8469847 -51 22518545814389249;10535630377191 -51 22518545747284480;-258530634653 -48 22518\
    545747280448;1275373193851 -51 22518545747280392;1907329767277 -50 22518545747280385"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 19 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ)
    orbit (19 : Fin 376) 19 357 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (19 : Fin 376)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (19 : Fin 376) 19 64 293 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (19 : Fin
      376) 83 64 229 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (19 : Fin
      376) 147 64 165 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (19 : Fin
      376) 211 64 101 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (19 : Fin
      376) 275 64 37 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq, part320_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 19 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 19 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows019Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows020Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 20 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "21730368439437 -52 3089;-5089\
    178630403 -51 3091;-3933568557915 -51 3092;1393028485801 -49 3093;-1002116317169 -51 3094;\
    1918808143971 -50 903;1468276859317 -50 1133;538298795933 -49 2750;-10960464981379 -51 309\
    6;-1172207262983 -51 2748;-1372258134595 -50 3095;1329276051485 -48 3097;1533057077125 -5\
    1 3098;-3363409347139 -51 1367;425601962289 -50 1729;-4322214141023 -51 1365;-256636907388\
    9 -51 1727;-4480857719511 -51 2083;1614317815365 -51 2306;2054918008527 -50 2527;-33536350\
    8477 -51 3099;-3482129312783 -51 3100;-1766492238975 -51 3101;-2748293831139 -51 3103;1127\
    41667297 -51 3102;1021600581147 -49 3104;-1457332253265 -51 3105;1960621916845 -50 3107;-1\
    452023975313 -50 3106;51058866125 -47 3108;992002359295 -48 3109;348827690809 -51 3110;-10\
    864825959483 -51 3159;5775799085681 -50 3160;2653083211315 -51 3163;-546462476535 -50 3164\
    \x3b-94283588525 -47 3161;-6228805909677 -51 3162;4011838692647 -51 3165;403887266963 -51 \
    3166;-603346459903 -51 3169;-119368519813 -48 3170;405630229091 -48 3167;2599353140097 -5\
    1 3168;-13012263867 -44 3171;-744034231371 -51 3172;2512191250051 -51 3173;8638858591615 -\
    51 3174;-4904145838155 -50 3175;6605092539281 -51 3176;-6937885916181 -50 3178;-1861286224\
    3297 -51 3177;-2235800188409 -50 3179;4886154867601 -51 3180;-3207087237227 -51 3182;88411\
    45343785 -51 3181;8522228093793 -51 3183;3450988939017 -51 3184;-7744874691461 -51 3185;77\
    41048008697 -50 3186;-5657147154589 -51 3188;2786419270845 -50 3187;-516886402443 -49 3189\
    \x3b-553082332293 -51 3191"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (20 : Fin 376) 20 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (20 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (20 : Fin 376)) 4503599627370496 true 20 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "277891714913 -50 3190;4309013\
    32961 -48 3192;-2497229550451 -50 3193;-5561156722483 -50 3194;-3462288331015 -50 3195;178\
    766943095 -51 3196;-5718006601925 -50 3198;-95459152059 -45 3197;-3495187524471 -50 3199;-\
    2990603515581 -51 3200;354008151597 -50 3202;-8465039296665 -51 3201;412510500511 -51 3203\
    \x3b3341808948435 -50 3204;17023608259 -43 3205;-993949455535 -50 3206;-792372070053 -49 3\
    111;116616871035 -48 3112;-1509960010157 -51 3115;-1183269471975 -51 3116;1807191173341 -4\
    9 3113;1765350907695 -50 3114;7645772509807 -51 3117;866412041571 -49 3118;2227496851601 -\
    50 3121;3691332567907 -50 3122;-613982102561 -51 3119;7566100880993 -50 3120;1215463063673\
    3 -51 3123;-10354054549411 -51 3124;-11303940400659 -51 3125;4181221978675 -51 3126;905676\
    623991 -50 3127;-1547028396545 -49 3128;-4784026765263 -50 3130;101069929861 -50 3129;6145\
    71967643 -49 3131;-198099805317 -47 3132;1468564925573 -51 3134;-266803538777 -50 3133;-22\
    21916905099 -50 3135;-5665597233877 -51 3136;-8064959770813 -51 3137;-7498956267169 -51 31\
    38;-1860842773587 -50 3140;-3576271146867 -51 3139;-6155906200199 -51 3141;10761621354637 \
    -51 3143;-1072334061449 -50 3142;2253479387325 -50 3144;508530570489 -50 3145;-74582419606\
    63 -51 3146;-4508416098131 -51 3147;-2169043933927 -50 3148;13760583167 -46 3150;-12124217\
    717585 -51 3149;1291628485615 -50 3151;5344383415359 -51 3152;-499400002757 -49 3154;17615\
    3843649 -46 3153;-655995654249 -49 3155;734933417743 -50 3156;10887991551453 -51 3157;-372\
    8391452975 -51 3158"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (20 : Fin 376) 84 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (20 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (20 : Fin 376)) 4503599627370496 true 84 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-9189393623049 -51 3207;-43247649\
    92289 -50 3209;1605355427269 -51 3208;-2333567861683 -50 3210;-2349958902061 -50 3212;64607834\
    90349 -51 3211;9565045251521 -51 3213;-555645845241 -50 3214;-3207336684187 -51 3216;-79434886\
    0817 -50 3215;10263292374797 -51 3217;-2176108930547 -51 3219;9233907472317 -51 3218;-31173574\
    79489 -50 3220;414539867209 -49 3221;-1165619000255 -48 3223;526802743357 -49 3222;-3491161167\
    55 -50 3224;413148411679 -46 3225;-5153569633133 -51 3227;-292780161611 -51 3226;-212068801978\
    3 -51 3228;1285322533185 -50 3230;-14956419768741 -51 3229;5948956176929 -51 3231;84056083856\
    1 -48 3233;429865635739 -51 3232;-1408364239297 -50 3234;2342192040755 -51 3235;2336468817031 \
    -51 3236;-369789631355 -51 3238;2574292932435 -50 3237;127425807065 -49 3239;-1544472164949 -5\
    0 3241;-1752178715701 -50 3240;-1929902391419 -51 3242;-9435363805675 -51 3243;3712807794047 -\
    51 3245;2167185500345 -49 3244;-2060348421541 -50 3246;7267694913315 -51 3247;63221604141 -49 \
    3248;-3202190031965 -51 3250;1636552055371 -51 3249;-650843865685 -49 3251;-283503055461 -49 3\
    252;-2218437193231 -51 3255;-12018407259039 -51 3256;-16604838031 -45 3253;4149976125611 -51 3\
    254;-13072367357609 -51 3257;-821121328055 -49 3258;-7003518661387 -51 3261;12554598066985 -5\
    1 3262;-1533772724691 -49 3259;-1266817301533 -50 3260;972936119945 -50 3263;2358108650673 -4\
    9 3264;4293516162485 -50 3265;-2901345257749 -49 3266;1234257134181 -51 3267;-1127977259169 -4\
    8 3268;-1323117134075 -51 3270;-1074510286911 -51 3269"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (20 : Fin 376) 148 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (20 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (20 : Fin 376)) 4503599627370496 true 148 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-671711546563 -48 3271;8150564463\
    397 -51 3272;749601623389 -48 3274;645420906337 -48 3273;392237569849 -51 3275;3312551489837 -\
    50 3276;-1403770029315 -51 3277;44782455503 -49 3278;1004593549795 -50 3280;4820065696459 -50 \
    3279;4892539275995 -51 3281;3674221281867 -51 3283;1319252681497 -49 3282;-8621139786925 -51 3\
    284;-9635250377335 -51 3285;1062937906975 -51 3286;-2683053529599 -51 3287;-3925262721381 -51 \
    3288;-2698276607121 -50 3290;4055722272933 -51 3289;-838336248965 -51 3291;527005025447 -50 32\
    92;11531826594787 -51 3294;429885537025 -48 3293;4654304363239 -50 3295;-4843009662599 -51 329\
    6;731538453481 -49 3297;1569150231023 -51 3298;-1001699558025 -49 3343;5304095671859 -51 3345;\
    -876548449453 -50 3344;-560672479839 -50 3346;5134531264825 -51 3348;643648962787 -48 3347;-39\
    86311328571 -51 3349;7176039083389 -51 3350;684951914377 -50 3351;-1649316097319 -49 3352;-717\
    9865669429 -50 3353;-884626385073 -51 3355;-7154710917089 -51 3354;3850889508741 -50 3356;-165\
    5824143539 -51 3357;-5848997240931 -51 3359;3472825600993 -49 3358;1469321543475 -50 3360;-594\
    77330111 -46 3361;-8116911845369 -51 3362;205051810231 -50 3363;1306510660689 -51 3364;-969982\
    3840407 -51 3366;-150747640401 -45 3365;-13703144214201 -51 3367;-580034178321 -48 3369;139533\
    0333939 -51 3368;-1500020448069 -51 3370;-1883278785485 -50 3371;-3364997183797 -49 3372;-9954\
    90391903 -51 3373;32171476207 -43 3374;1368659218375 -50 3375;-2257860653851 -50 3377;11045271\
    327111 -51 3376;-2182076681815 -50 3378"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (20 : Fin 376) 212 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (20 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (20 : Fin 376)) 4503599627370496 true 212 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-1606551117839 -48 3379;-6615\
    48134315 -49 3381;3348567599145 -50 3380;1828635415193 -51 3382;9418474762335 -51 3383;-23\
    76518987877 -51 3384;7562764317543 -51 3385;-6034198617211 -51 3386;2900512845677 -51 3299\
    \x3b-1342829187045 -51 3301;-1220179262365 -51 3300;5016152817807 -51 3302;-2757599224977 \
    -50 3304;4535936225589 -50 3303;-4575745146845 -51 3305;4390372993327 -51 3306;-1778620378\
    777 -51 3307;60725195757 -45 3308;-3672607867115 -51 3309;-2984805258689 -51 3311;11231355\
    675209 -51 3310;-1288284267613 -49 3312;851688146839 -51 3313;-766845413501 -51 3315;12981\
    30919773 -49 3314;662574697569 -49 3316;5200698052831 -51 3317;-2863122320879 -49 3318;-14\
    62203687459 -51 3319;-11967483171623 -51 3320;1694510252139 -50 3322;3641816447043 -51 332\
    1;-3086625294575 -49 3323;1052177242255 -49 3325;-388081384015 -48 3324;394195334881 -50 3\
    326;6536510699931 -51 3327;3794725841607 -50 3328;-1851720636595 -51 3329;1188588328321 -4\
    9 3330;-561360175147 -48 3331;-707633490149 -47 3333;4505603428235 -51 3332;-373815166794\
    9 -50 3334;-3623800247933 -51 3335;26613152069 -44 3337;12001898633401 -51 3336;2629653896\
    271 -50 3338;396923624735 -48 3339;833608604189 -51 3340;1911108959665 -51 3341;-132006454\
    09771 -51 3342;-2921158784977 -51 3387;85535979891 -51 3389;-3688603290569 -51 3388;-70667\
    6951707 -50 3390;8848761629987 -51 3392;7950057470457 -51 3391;945185840595 -51 3393;-5133\
    0645403 -46 3394;-4936427442751 -51 3396;-10166856574807 -51 3395;971156009039 -51 3397;-2\
    13406342545 -48 3398"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (20 : Fin 376) 276 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (20 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (20 : Fin 376)) 4503599627370496 true 276 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "-202926380969 -50 3400;1572658212\
    769 -51 3399;-2310791103593 -51 3401;-516278986153 -49 3402;-3501091882107 -51 3404;-166133813\
    0621 -49 3403;-6167639693151 -51 3405;93738135405 -51 3406;-4167075589601 -51 3408;48494502169\
    97 -50 3407;-3979802809655 -51 3409;6744974835991 -51 3410;-622879750517 -49 3412;13297016110\
    1 -48 3411;-4786747794469 -51 3413;2786023781845 -50 3415;358464711207 -49 3414;2487055146391 \
    -51 3416;459074505769 -47 3417;5276666804125 -51 3418;-2030737326443 -51 3420;2286667223231 -5\
    1 3419;-15844224787555 -51 3421;800730025065 -50 3422;1383293685381 -51 3424;13813547728701 -5\
    1 3423;338981187049 -51 3425;362602200083 -50 3426;-4244964009491 -50 3428;2307465671683 -51 3\
    427;441167917903 -47 3429;-430110227187 -51 3430;2591686097587 -50 3431;-1769709084575 -51 343\
    3;-1471333175919 -49 3432;-416417970951 -50 3434"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (20 : Fin 376) 340 36 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (20 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (20 : Fin 376)) 4503599627370496 true 340 36 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2591686097587 -50 50330991;4411679179\
    03 -47 50330989;-4244964009491 -50 50330988;2307465671683 -51 50330987;-493854754853 -51 5\
    0330763;-193207699597 -50 50330700;7928215025025 -51 50330699;1171349822943 -51 50330667;3\
    62602200083 -50 50330635;5276666804125 -51 50329967;2487055146391 -51 50329965;27860237818\
    45 -50 50329964;358464711207 -49 50329963;-2578871572753 -48 50329739;-4522256328511 -51 5\
    0329676;3350428512039 -51 50329675;14090166928295 -51 50329643;93738135405 -51 50265455;-6\
    167639693151 -51 50265453;-3501091882107 -51 50265452;-1661338130621 -49 50265451;-3979802\
    809655 -51 50265387;-4167075589601 -51 50265324;4849450216997 -50 50265323;-2310791103593 \
    -51 50265227;-202926380969 -50 50265164;1572658212769 -51 50265163;-213406342545 -48 50265\
    131;-516278986153 -49 50265099;-51330645403 -46 50264431;945185840595 -51 50264429;8848761\
    629987 -51 50264428;7950057470457 -51 50264427;971156009039 -51 50264363;-4936427442751 -5\
    1 50264300;-10166856574807 -51 50264299;-706676951707 -50 50264203;85535979891 -51 5026414\
    0;-3688603290569 -51 50264139;-2921158784977 -51 50264107;-2376518987877 -51 50068879;1828\
    635415193 -51 50068877;3348567599145 -50 50068876;833608604189 -51 50068847;2629653896271 \
    -50 50068845;190072731893 -49 50068844;12001898633401 -51 50068843;-6034198617211 -51 5006\
    8780;-13200645409771 -51 50068779;7562764317543 -51 50068716;1911108959665 -51 50068715;94\
    18474762335 -51 50068684;396923624735 -48 50068683;-2182076681815 -50 50068620;-3738151667\
    949 -50 50068619;11045271327111 -51 50068588;-707633490149 -47 50068587;-2257860653851 -5\
    0 50068556;4505603428235 -51 50068555;1368659218375 -50 50068524;-561360175147 -48 5006852\
    3;-1606551117839 -48 50068492;-3623800247933 -51 50068491;-3364997183797 -49 50067855;-150\
    0020448069 -51 50067853;1395330333939 -51 50067852;3794725841607 -50 50067823;39419533488\
    1 -50 50067821;-107891114387 -49 50067820;-388081384015 -48 50067819;32171476207 -43 50067\
    756;1188588328321 -49 50067755;-995490391903 -51 50067692;-1851720636595 -51 50067691;-188\
    3278785485 -50 50067660;6536510699931 -51 50067659;-13703144214201 -51 50067596;-308662529\
    4575 -49 50067595;-150747640401 -45 50067564;1694510252139 -50 50067563;-9699823840407 -5\
    1 50067532;3641816447043 -51 50067531;1306510660689 -51 50067500;-11967483171623 -51 50067\
    499;-59477330111 -46 50003343;1469321543475 -50 50003341;3472825600993 -49 50003340;520069\
    8052831 -51 50003311;662574697569 -49 50003309;-206745082951 -46 50003308;1298130919773 -4\
    9 50003307;205051810231 -50 50003244;-1462203687459 -51 50003243;-8116911845369 -51 500031\
    80;-2863122320879 -49 50003179;3850889508741 -50 50003084;-1288284267613 -49 50003083;-715\
    4710917089 -51 50003052;-2984805258689 -51 50003051;-884626385073 -51 50003020;11231355675\
    209 -51 50003019;-7179865669429 -50 50002988;-3672607867115 -51 50002987;-1655824143539 -5\
    1 50002956;851688146839 -51 50002955;7176039083389 -51 50002319;-3986311328571 -51 5000231\
    7;643648962787 -48 50002316;4390372993327 -51 50002287;-4575745146845 -51 50002285;-380667\
    185129 -51 50002284;4535936225589 -50 50002283;-1649316097319 -49 50002220;60725195757 -4\
    5 50002219;684951914377 -50 50002156;-1778620378777 -51 50002155;-560672479839 -50 5000206\
    0;5016152817807 -51 50002059;-876548449453 -50 50002028;-1342829187045 -51 50002027;530409\
    5671859 -51 50001996;-1220179262365 -51 50001995;-1001699558025 -49 50001964;290051284567\
    7 -51 50001963;731538453481 -49 49937775;4654304363239 -50 49937773;11531826594787 -51 499\
    37772;429885537025 -48 49937771;1569150231023 -51 49937707;-4843009662599 -51 49937611;-83\
    8336248965 -51 49937547;-2698276607121 -50 49937484;4055722272933 -51 49937483;-3925262721\
    381 -51 49937451;527005025447 -50 49937419;1062937906975 -51 49936751;-8621139786925 -51 4\
    9936749;3674221281867 -51 49936748;1319252681497 -49 49936747;-2683053529599 -51 49936683;\
    -9635250377335 -51 49936587;4892539275995 -51 49936523;1004593549795 -50 49936460;48200656\
    96459 -50 49936459;44782455503 -49 49936427;3312551489837 -50 49872239;392237569849 -51 49\
    872237;749601623389 -48 49872236;645420906337 -48 49872235;-1403770029315 -51 49872171;-67\
    1711546563 -48 49872011;-1323117134075 -51 49871948;-1074510286911 -51 49871947;-112797725\
    9169 -48 49871915;8150564463397 -51 49871883;-2901345257749 -49 49871215;2358108650673 -4\
    9 49871213;12554598066985 -51 49871212;-1266817301533 -50 49871211;1234257134181 -51 49871\
    147;-821121328055 -49 49870987;-12018407259039 -51 49870924;4149976125611 -51 49870923;-28\
    3503055461 -49 49870891;63221604141 -49 49806575;-3202190031965 -51 49806572;163655205537\
    1 -51 49806571;-2060348421541 -50 49806570;3712807794047 -51 49806568;2167185500345 -49 49\
    806567;7267694913315 -51 49806535;-1929902391419 -51 49806475;-1544472164949 -50 49806408;\
    -1752178715701 -50 49806407;-9435363805675 -51 49806347;127425807065 -49 49806343;23364688\
    17031 -51 49804527;-369789631355 -51 49804524;2574292932435 -50 49804523;-1408364239297 -5\
    0 49804522;840560838561 -48 49804520;429865635739 -51 49804519;2342192040755 -51 49804487;\
    5948956176929 -51 49804455;1285322533185 -50 49804360;-14956419768741 -51 49804359;-212068\
    8019783 -51 49804295;413148411679 -46 49741039;-5153569633133 -51 49741036;-292780161611 -\
    51 49741035;-349116116755 -50 49741034;-1165619000255 -48 49741032;526802743357 -49 497410\
    31;-3117357479489 -50 49740939;-2176108930547 -51 49740872;9233907472317 -51 49740871;4145\
    39867209 -49 49740811;10263292374797 -51 49740807;-555645845241 -50 49738991;-320733668418\
    7 -51 49738988;-794348860817 -50 49738987;9565045251521 -51 49738986;-2349958902061 -50 49\
    738984;6460783490349 -51 49738983;-2333567861683 -50 49738919;-4324764992289 -50 49738824;\
    1605355427269 -51 49738823;-9189393623049 -51 49738759;2591686097587 -50 49282287;-4164179\
    70951 -50 49282285;-1769709084575 -51 49282284;-1471333175919 -49 49282283;441167917903 -4\
    7 49282281;-4244964009491 -50 49282280;2307465671683 -51 49282279;-430110227187 -51 492822\
    47;338981187049 -51 49282183;1383293685381 -51 49282120;13813547728701 -51 49282119;362602\
    200083 -50 49282059;800730025065 -50 49282055;5276666804125 -51 49280239;-15844224787555 -\
    51 49280237;-2030737326443 -51 49280236;2286667223231 -51 49280235;2487055146391 -51 49280\
    233;2786023781845 -50 49280232;358464711207 -49 49280231;459074505769 -47 49280199;-478674\
    7794469 -51 49280135;-622879750517 -49 49280072;132970161101 -48 49280071;6744974835991 -5\
    1 49280007;93738135405 -51 49216751;-3979802809655 -51 49216749;-4167075589601 -51 4921674\
    8;4849450216997 -50 49216747;-6167639693151 -51 49216745;-3501091882107 -51 49216744;-1661\
    338130621 -49 49216743;-2310791103593 -51 49216647;-202926380969 -50 49216584;157265821276\
    9 -51 49216583;-516278986153 -49 49216523;-213406342545 -48 49216519;-51330645403 -46 4921\
    4703;971156009039 -51 49214701;-4936427442751 -51 49214700;-10166856574807 -51 49214699;94\
    5185840595 -51 49214697;8848761629987 -51 49214696;7950057470457 -51 49214695;-70667695170\
    7 -50 49214599;85535979891 -51 49214536;-3688603290569 -51 49214535;-2921158784977 -51 492\
    14471;17023608259 -43 45612303;-993949455535 -50 45612299;412510500511 -51 45612298;-84650\
    39296665 -51 45612296;10887991551453 -51 45612271;-3728391452975 -51 45612267;-65599565424\
    9 -49 45612266;-644791853917 -50 45612264;176153843649 -46 45612263;3341808948435 -50 4561\
    2232;734933417743 -50 45612231;-3495187524471 -50 45612200;1291628485615 -50 45612199;-954\
    59152059 -45 45612136;13760583167 -46 45612135;-5718006601925 -50 45612104;-1212421771758\
    5 -51 45612103;-2990603515581 -51 45612072;5344383415359 -51 45612071;178766943095 -51 456\
    12040;-2169043933927 -50 45612039;-5561156722483 -50 45610255;-3462288331015 -50 45610251;\
    430901332961 -48 45610250;277891714913 -50 45610248;-7458241960663 -51 45610223;-450841609\
    8131 -51 45610219;2253479387325 -50 45610218;1276067377793 -48 45610216;-1072334061449 -5\
    0 45610215;-2497229550451 -50 45610184;508530570489 -50 45610183;-516886402443 -49 4561015\
    2;-6155906200199 -51 45610151;2786419270845 -50 45610088;-1860842773587 -50 45610087;-5657\
    147154589 -51 45610056;-3576271146867 -51 45610055;7741048008697 -50 45609992;-74989562671\
    69 -51 45609991;3450988939017 -51 45546767;-7744874691461 -51 45546763;8522228093793 -51 4\
    5546762;8841145343785 -51 45546760;-5665597233877 -51 45546735;-8064959770813 -51 45546731\
    \x3b-2221916905099 -50 45546730;-869261155827 -50 45546728;-266803538777 -50 45546727;-223\
    5800188409 -50 45546664;614571967643 -49 45546663;-18612862243297 -51 45546600;-4784026765\
    263 -50 45546599;-6937885916181 -50 45546568;101069929861 -50 45546567;4886154867601 -51 4\
    5546536;-198099805317 -47 45546535;6605092539281 -51 45546504;-1547028396545 -49 45546503;\
    8638858591615 -51 45544719;-4904145838155 -50 45544715;-744034231371 -51 45544714;25993531\
    40097 -51 45544712;4181221978675 -51 45544687;905676623991 -50 45544683;-10354054549411 -5\
    1 45544682;3213858488655 -50 45544680;7566100880993 -50 45544679;403887266963 -51 45544616\
    \x3b866412041571 -49 45544615;-6228805909677 -51 45544552;-1183269471975 -51 45544551;-546\
    462476535 -50 45544520;1765350907695 -50 45544519;5775799085681 -50 45544456;116616871035 \
    -48 45544455;-2376518987877 -51 45088015;-6034198617211 -51 45088013;7562764317543 -51 450\
    88011;1828635415193 -51 45088009;3348567599145 -50 45088008;-13200645409771 -51 45087951;8\
    33608604189 -51 45087949;1911108959665 -51 45087947;190072731893 -49 45087945;146777825548\
    77 -51 45087944;396923624735 -48 45087943;12001898633401 -51 45087942;-2182076681815 -50 4\
    5087849;11045271327111 -51 45087848;-707633490149 -47 45087847;-3738151667949 -50 45087846\
    \x3b-2257860653851 -50 45087785;-1606551117839 -48 45087784;-3623800247933 -51 45087783;45\
    05603428235 -51 45087782;1368659218375 -50 45087752;-561360175147 -48 45087750;3217147620\
    7 -43 45083951;-3364997183797 -49 45083949;-995490391903 -51 45083947;1395330333939 -51 45\
    083945;-1500020448069 -51 45083913;-1883278785485 -50 45083881;1188588328321 -49 45083855;\
    3794725841607 -50 45083853;-1851720636595 -51 45083851;-107891114387 -49 45083849;39419533\
    4881 -50 45083848;6536510699931 -51 45083847;-388081384015 -48 45083846;-150747640401 -45 \
    45083785;1694510252139 -50 45083782;-13703144214201 -51 45083753;-3086625294575 -49 450837\
    50;-9699823840407 -51 45083689;3641816447043 -51 45083686;1306510660689 -51 45083657;-1196\
    7483171623 -51 45083654;205051810231 -50 44956975;-59477330111 -46 44956973;3472825600993 \
    -49 44956969;-8116911845369 -51 44956941;1469321543475 -50 44956937;-1462203687459 -51 449\
    56879;-1415144601601 -51 44956873;-1100273811655 -48 44956872;1298130919773 -49 44956870;-\
    7154710917089 -51 44956809;-2984805258689 -51 44956806;3850889508741 -50 44956749;-1655824\
    143539 -51 44956745;-4301448923613 -51 44956742;-884626385073 -51 44956685;-7179865669429 \
    -50 44956681;3779373904047 -50 44956678;-1649316097319 -49 44948911;643648962787 -48 44948\
    909;-3986311328571 -51 44948845;7176039083389 -51 44948781;684951914377 -50 44948749;60725\
    195757 -45 44948687;-380667185129 -51 44948685;-4575745146845 -51 44948683;4390372993327 -\
    51 44948681;-1778620378777 -51 44948680;4535936225589 -50 44948678;-876548449453 -50 44948\
    621;-1342829187045 -51 44948614;-560672479839 -50 44948557;5016152817807 -51 44948550;-100\
    1699558025 -49 44948525;2900512845677 -51 44948518;5304095671859 -51 44948493;-12201792623\
    65 -51 44948486;348827690809 -51 43515119;51058866125 -47 43515114;1960621916845 -50 43515\
    112;-1452023975313 -50 43515111;992002359295 -48 43515079;1021600581147 -49 43515047;-2748\
    293831139 -51 43514952;112741667297 -51 43514951;-1457332253265 -51 43514919;-176649223897\
    5 -51 43514887;-3482129312783 -51 43512911;1533057077125 -51 43512906;-10960464981379 -51 \
    43512904;-1372258134595 -50 43512903;1614317815365 -51 43512901;2054918008527 -50 43512900\
    \x3b425601962289 -50 43512899;-2566369073889 -51 43512898;1468276859317 -50 43512834;-1002\
    116317169 -51 43449583;-3933568557915 -51 43449578;21730368439437 -52 43449575;15691502310\
    23 -51 42990799;731538453481 -49 42990797;11531826594787 -51 42990793;4465599063879 -51 42\
    990791;429885537025 -48 42990790;-2698276607121 -50 42990633;215673801929 -51 42990631;405\
    5722272933 -51 42990630;-3925262721381 -51 42990598;1062937906975 -51 42974447;-2683053529\
    599 -51 42974445;-9635250377335 -51 42974441;3674221281867 -51 42974440;1319252681497 -49 \
    42974439;-8621139786925 -51 42974407;1004593549795 -50 42974280;4820065696459 -50 42974279\
    \x3b4892539275995 -51 42974247;44782455503 -49 42974215;-3202190031965 -51 40893647;188943\
    8471935 -51 40893643;-2060348421541 -50 40893641;5490251353681 -50 40893639;2167185500345 \
    -49 40893638;-1929902391419 -51 40893574;-12524308135573 -51 40893479;-1752178715701 -50 4\
    0893478;127425807065 -49 40893446;-369789631355 -51 40885455;2574292932435 -50 40885452;23\
    36468817031 -51 40885451;-1408364239297 -50 40885449;2342192040755 -51 40885448;8405608385\
    61 -48 40885447;429865635739 -51 40885446;5948956176929 -51 40885382;1285322533185 -50 408\
    85287;-14956419768741 -51 40885286;-2120688019783 -51 40885254;-5153569633133 -51 40631503\
    \x3b-292780161611 -51 40631500;413148411679 -46 40631499;-349116116755 -50 40631497;-11656\
    19000255 -48 40631495;526802743357 -49 40631494;-3117357479489 -50 40631430;414539867209 -\
    49 40631398;-2176108930547 -51 40631335;9233907472317 -51 40631334;10263292374797 -51 4063\
    1302;-3207336684187 -51 40623311;-794348860817 -50 40623308;-555645845241 -50 40623307;956\
    5045251521 -51 40623305;-2349958902061 -50 40623303;6460783490349 -51 40623302;-2333567861\
    683 -50 40623238;-4324764992289 -50 40623143;1605355427269 -51 40623142;-9189393623049 -5\
    1 40623110;3312551489837 -50 40500591;749601623389 -48 40500588;645420906337 -48 40500587;\
    -1403770029315 -51 40500523;392237569849 -51 40500427;8150564463397 -51 40500363;-13231171\
    34075 -51 40500300;-1074510286911 -51 40500299;-1127977259169 -48 40500267;-671711546563 -\
    48 40500235;-2901345257749 -49 40484207;12554598066985 -51 40484204;-1266817301533 -50 404\
    84203;1234257134181 -51 40484139;2358108650673 -49 40484043;-12018407259039 -51 40483916;4\
    149976125611 -51 40483915;-283503055461 -49 40483883;-821121328055 -49 40483851;-993949455\
    535 -50 7339244;17023608259 -43 7339243;412510500511 -51 7339241;3341808948435 -50 7339240\
    \x3b-8465039296665 -51 7339239;3579800049239 -50 7339211;-655995654249 -49 7339209;4507078\
    1913 -49 7339207;176153843649 -46 7339206;-3495187524471 -50 7339143;1291628485615 -50 733\
    9142;-2990603515581 -51 7339080;-95459152059 -45 7339079;5784722076703 -51 7339078;-571800\
    6601925 -50 7339047;-12124217717585 -51 7339046;178766943095 -51 7339015;-2169043933927 -5\
    0 7339014;-3462288331015 -50 7331052;-5561156722483 -50 7331051;430901332961 -48 7331049;-\
    2497229550451 -50 7331048;277891714913 -50 7331047;-4508416098131 -51 7331020;-74582419606\
    63 -51 7331019;2253479387325 -50 7331017;508530570489 -50 7331016;1276067377793 -48 733101\
    5;-1072334061449 -50 7331014;-516886402443 -49 7330951;-6155906200199 -51 7330950;27864192\
    70845 -50 7330887;-1860842773587 -50 7330886;-5657147154589 -51 7330855;-3576271146867 -5\
    1 7330854;7741048008697 -50 7330823;-7498956267169 -51 7330822;-7744874691461 -51 7077100;\
    3450988939017 -51 7077099;8522228093793 -51 7077097;8841145343785 -51 7077095;-12508793581\
    011 -51 7077065;-7404119545531 -51 7077063;-266803538777 -50 7077062;-2235800188409 -50 70\
    76971;4886154867601 -51 7076967;-177827253625 -49 7076966;-18612862243297 -51 7076935;-478\
    4026765263 -50 7076934;-6937885916181 -50 7076875;6605092539281 -51 7076871;-299298686322\
    9 -50 7076870;-744034231371 -51 7060844;2599353140097 -51 7060843;-4904145838155 -50 70607\
    79;8638858591615 -51 7060715;-10354054549411 -51 7060684;3213858488655 -50 7060683;9056766\
    23991 -50 7060681;4181221978675 -51 7060679;7566100880993 -50 7060678;403887266963 -51 706\
    0587;866412041571 -49 7060582;-6228805909677 -51 7060555;-1183269471975 -51 7060550;577579\
    9085681 -50 7060523;116616871035 -48 7060518;-546462476535 -50 7060491;1765350907695 -50 7\
    060486;348827690809 -51 3144907;1094120091545 -48 3144904;1960621916845 -50 3144903;-14520\
    23975313 -50 3144902;2629070071323 -51 3144806;-2748293831139 -51 3144743;112741667297 -5\
    1 3144742;-1766492238975 -51 3144710;-3482129312783 -51 3128363;1533057077125 -51 3128360;\
    -10960464981379 -51 3128359;-1372258134595 -50 3128358;2054918008527 -50 3128357;161431781\
    5365 -51 3128355;425601962289 -50 3128354;-2566369073889 -51 3128353;1468276859317 -50 312\
    8321;-1002116317169 -51 2620619;-3933568557915 -51 2620616;21730368439437 -52 2620614;1393\
    028485801 -49 27023245238632448;-335363508477 -51 27023245238603776;-11303940400659 -51 27\
    023245238600192;2512191250051 -51 27023245238599744;4293516162485 -50 27023245238599688;-5\
    089178630403 -51 27023245234438144;-4480857719511 -51 27023245234409472;12154630636733 -5\
    1 27023245234405888;-13012263867 -44 27023245234405440;972936119945 -50 27023245234405384;\
    -3363409347139 -51 27023245232312320;3851647243299 -51 27023245232308288;-7003518661387 -5\
    1 27023245232308232;-4322214141023 -51 27023245230215168;-613982102561 -51 270232452302115\
    84;405630229091 -48 27023245230211136;-1533772724691 -49 27023245230211080;1329276051485 -\
    48 27023245095997440;7645772509807 -51 27023245095993856;4011838692647 -51 270232450959934\
    08;-13072367357609 -51 27023245095993352;538298795933 -49 27023244963876864;2653083211315 \
    -51 27023244963873280;-1509960010157 -51 27023244963872832;-2218437193231 -51 270232449638\
    72776;-1172207262983 -51 27023244961779712;1807191173341 -49 27023244961776128;-9428358852\
    5 -47 27023244961775680;-16604838031 -45 27023244961775624;1918808143971 -50 2702324489467\
    0848;-792372070053 -49 27023244894667264;-10864825959483 -51 27023244894666816;-6508438656\
    85 -49 27023244894666760"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 20 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ)
    orbit (20 : Fin 376) 20 356 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (20 : Fin 376)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (20 : Fin 376) 20 64 292 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (20 : Fin
      376) 84 64 228 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (20 : Fin
      376) 148 64 164 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (20 : Fin
      376) 212 64 100 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (20 : Fin
      376) 276 64 36 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq, part320_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 20 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 20 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows020Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource347UpperRows021Count001



open ReplayOrbitCoefficients.Generated.UpperBlock347

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock347.termSlice 21 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "30697452346633 -51 3435;187170148\
    5467 -50 3436;2785395614289 -51 3437;-2354111654905 -50 3438;2480069425371 -50 904;-1490598810\
    997 -50 1134;169241957229 -47 2751;2474260419601 -51 3097;12820729710493 -51 2751;-27178237963\
    99 -51 3097;-14185729368547 -51 3439;1219603651957 -49 3440;-3306428277019 -50 1368;8048860597\
    63 -47 1730;-4450949372405 -51 1368;1647032144691 -51 1730;4215023539119 -51 2084;-95138442186\
    25 -51 2307;1249739771319 -49 2528;4900015128349 -51 3441;7389082319019 -51 3442;485056694331 \
    -50 3443;745398572723 -50 3444;110472795437 -47 3444;-6025127768511 -51 3445;14222861400797 -5\
    1 3446;12765539860721 -51 3447;2445429642585 -50 3447;16902921266067 -51 3448;-3964360126779 -\
    50 3449;7156743220519 -51 3450;20956140034897 -51 3451;-3732848157605 -51 3452;-1549990349632\
    7 -51 3453;6787418829945 -50 3454;-204188310457 -51 3455;1548000090695 -51 3456;754812437633 -\
    48 3457;13898088852641 -51 3458;-1648353411615 -51 3459;6421519893867 -50 3460;-813138253829 -\
    49 3461;-1376344573599 -51 3462;-5358916548643 -51 3463;9208870964919 -51 3464;73019106855 -4\
    8 3465;11380976395321 -51 3466;2231644818691 -51 3467;-6748753074401 -51 3468;-3301015906843 -\
    50 3469;5388602667513 -50 3470;4102595647983 -51 3471;-3091668492249 -51 3472;945686739847 -5\
    1 3473;-1698526055125 -51 3474;-5111690214195 -51 3475;-451715198353 -50 3476;1603428504673 -4\
    9 3477;-1201734223879 -50 3478;3278638144393 -51 3479;7449659465427 -50 3480;-12848809526813 -\
    51 3481;5462596102869 -51 3482;-15540088514631 -51 3483"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (21 : Fin 376) 21 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (21 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (21 : Fin 376)) 4503599627370496 true 21 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "538425402977 -49 3484;-2700149941\
    89 -50 3485;2157486329639 -50 3486;-6760578073453 -51 3487;6639148154093 -51 3488;45256166337 \
    -50 3489;20188866615461 -51 3490;3332461220291 -51 3491;995366463367 -51 3492;-97354199767 -4\
    5 3493;1567090454415 -48 3494;6090173761083 -51 3495;3516685407189 -50 3496;1449482957755 -51 \
    3497;-60359216605 -51 3498;-11296896679437 -51 3451;-6942464989509 -51 3452;14266002999097 -5\
    1 3455;-228780989367 -51 3456;-986695211125 -47 3453;-12591205222977 -51 3454;5745522380417 -5\
    0 3457;128527956025 -48 3458;-367457222919 -51 3461;4112120755667 -50 3462;-21726638301645 -5\
    1 3459;-1770568952705 -51 3460;-3581499365739 -51 3463;18750113757779 -51 3464;-4101589925737 \
    -51 3465;415824126119 -46 3466;5540699254413 -51 3467;-4079772790909 -51 3468;445895249763 -4\
    7 3470;-9382410258213 -51 3469;16128529502917 -51 3471;-3022363804849 -51 3472;-1224726541045 \
    -47 3474;4575030705169 -51 3473;13384350484589 -51 3475;5772710239417 -51 3476;-5964511520591 \
    -51 3477;1914179481821 -51 3478;-446547941989 -51 3480;2982786958583 -49 3479;-2274845550777 -\
    49 3481;8789037155915 -51 3483;-6507190223847 -50 3482;4123156541141 -51 3484;-6209837296803 -\
    50 3485;1151416090527 -48 3486;-2593173141871 -51 3487;-211201806775 -49 3488;-19967409126225 \
    -51 3490;3806664100313 -51 3489;-24418672115971 -51 3491;-2946538453739 -50 3492;852239921856\
    3 -51 3494;-10197190111961 -51 3493;-1062838398201 -51 3495;11750113869449 -50 3496;1179474732\
    4309 -51 3497;7319394602613 -50 3498;2327458477789 -51 3499"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (21 : Fin 376) 85 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (21 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (21 : Fin 376)) 4503599627370496 true 85 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-544474298501 -51 3500;-126484633\
    62161 -51 3500;8409066696663 -51 3501;5273993730803 -50 3502;4675166442697 -50 3502;-132365867\
    4893 -51 3503;1048253951217 -51 3504;2756120326357 -50 3505;3342410668815 -50 3505;-7127814031\
    551 -50 3506;10522856176585 -51 3507;20870780531661 -51 3507;-2317431280009 -51 3508;178394130\
    5581 -51 3509;4432629272373 -50 3510;-14566713555319 -51 3510;206418809175 -51 3511;-278481030\
    2923 -49 3512;-14165371964485 -51 3513;4275507392479 -49 3513;5235863918249 -49 3514;-68174181\
    7289 -51 3515;10407611755021 -51 3515;-8111155614337 -51 3516;-8410430694165 -51 3517;-4190622\
    727171 -51 3517;7117120332195 -51 3518;-1653440899595 -49 3519;-1110762375823 -47 3520;4574143\
    53559 -48 3521;7516115425543 -50 3521;-2305258538531 -50 3522;2004441432823 -50 3523;-61348563\
    67511 -50 3523;-3717848449861 -51 3524;-3522422015953 -51 3525;1276790275455 -49 3526;74302219\
    5733 -49 3526;-8987376945029 -51 3527;17689047914903 -51 3528;-2680554891097 -51 3529;12345755\
    21391 -51 3530;-7541538718207 -51 3530;4644123639549 -50 3531;68137146147 -50 3532;15983588616\
    87 -49 3533;-900970156039 -48 3534;-346067241309 -47 3533;-7161202626837 -51 3534;-52220329381\
    53 -50 3535;1722036643409 -49 3536;-1616411733647 -49 3537;-1340710772901 -51 3538;88865390273\
    9 -50 3537;9805144356319 -50 3538;-3902915804855 -51 3539;21333517384449 -51 3540;-24762935419\
    197 -51 3541;6150638643447 -50 3542;-8015901987569 -51 3543;3111177536841 -51 3544;-4593478721\
    1 -49 3545;1954928579563 -49 3545;4294739808771 -51 3546"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (21 : Fin 376) 149 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (21 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (21 : Fin 376)) 4503599627370496 true 149 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-2317820425717 -50 3547;-59748914\
    9415 -51 3548;9189939489221 -51 3548;-29630614849 -42 3549;-3939465094447 -51 3550;-2967315690\
    81 -49 3551;-17325229732969 -51 3552;-126404672909 -48 3553;6248479262513 -51 3553;28208993004\
    9 -48 3554;996260423519 -50 3555;-14453082213145 -51 3555;11845521085555 -51 3556;596972365032\
    1 -51 3557;1420914792081 -51 3558;5614655647793 -50 3559;7138782505169 -51 3560;-1157416066363\
    7 -51 3561;-23884287982891 -51 3561;5798479422827 -50 3562;-897138745899 -50 3563;126624269536\
    39 -51 3564;-82298261301 -48 3564;12740533406665 -51 3565;-2407303128789 -50 3566;-72909064038\
    73 -51 3567;5156778387281 -51 3568;-253791683371 -51 3569;1707743852455 -48 3570;-66148918354\
    1 -49 3571;-5164566286077 -51 3572;5233284445551 -51 3573;16553875827631 -51 3574;-16992058944\
    313 -51 3575;-1769976078805 -51 3576;4813269793247 -51 3577;2757458474803 -50 3578;14742300695\
    15 -48 3579;13232641729907 -51 3580;-10162810066203 -51 3581;-10306987785413 -51 3582;80573430\
    6351 -51 3583;2237404065593 -49 3584;-1855593846577 -51 3585;-6035486830925 -50 3586;-17523009\
    62559 -49 3587;-3976644434423 -49 3588;-422691824779 -51 3589;-12489936810391 -50 3590;1537383\
    705749 -50 3591;4812863668913 -51 3592;9100651253987 -50 3593;2968602893055 -51 3594;-18544845\
    145095 -51 3595;-2061126959491 -50 3596;1020633712931 -50 3597;937136609135 -49 3598;-89293738\
    63303 -51 3599;-2067273939457 -49 3600;3084317683813 -50 3601;-5382036117305 -51 3602;-1309169\
    9434069 -51 3603;-4105921640911 -51 3604;9255839769513 -51 3605"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (21 : Fin 376) 213 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (21 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (21 : Fin 376)) 4503599627370496 true 213 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "10783905082143 -51 3606;-15860837\
    236021 -51 3607;602490081629 -51 3608;688885942611 -50 3609;-16049959304709 -51 3610;853500121\
    3911 -50 3611;1676738269911 -50 3612;17760948003779 -51 3569;-1863728910241 -50 3571;484647026\
    0831 -51 3570;505362707589 -47 3572;1625829094565 -50 3574;-41484701197 -49 3573;-193735838781\
    5 -50 3575;3367835492467 -51 3576;1779836468787 -51 3577;5164044564661 -50 3578;9354011819319 \
    -51 3579;-2634613794969 -50 3581;-1957157300693 -51 3580;4768372367283 -50 3582;2644724212583 \
    -51 3583;1965825993427 -50 3585;-7376452113703 -50 3584;-5208780645459 -51 3586;-416821729730\
    3 -50 3587;6047779946299 -50 3588;-9553438933145 -51 3589;8076155816013 -51 3590;-415462531724\
    1 -49 3592;6075489490537 -51 3591;-6980249072541 -51 3593;11678998612591 -51 3595;-18819557352\
    5 -50 3594;-7615429445863 -51 3596;-4767612825487 -51 3597;-12462338777831 -51 3598;-348299465\
    8601 -51 3599;-1130313029673 -47 3600;-12282262484549 -51 3601;12282623694101 -51 3603;-816052\
    755985 -49 3602;15979893143595 -51 3604;5488277617279 -50 3605;-1224938720815 -49 3607;-817567\
    2847313 -50 3606;7987935859507 -51 3608;-9239056184587 -50 3609;-10792255250709 -51 3610;32637\
    7357379 -46 3611;2666181702283 -51 3612;-7167148258233 -50 3613;-3589498870057 -51 3614;196934\
    8102665 -51 3614;1630378549253 -50 3615;291125697591 -49 3616;1051323683947 -50 3616;-59620764\
    1981 -47 3617;-21155335799091 -51 3618;8633453273201 -50 3619;8591929524535 -51 3619;125600153\
    771 -49 3620;-3103348207189 -50 3621;-1980006592259 -50 3622"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (21 : Fin 376) 277 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (21 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (21 : Fin 376)) 4503599627370496 true 277 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "-1863023367285 -48 3622;-30512754\
    27241 -50 3623;-3844835876283 -49 3624;3485960472723 -50 3625;312929856509 -47 3625;-652308915\
    8355 -51 3626;2804662514793 -50 3627;-3339649870625 -50 3628;-1551349614121 -51 3628;-13232707\
    242135 -51 3629;824174975551 -47 3630;361587793121 -48 3631;354181411299 -50 3631;29993661181\
    7 -50 3632;7566673990239 -51 3633;6399111600731 -50 3633;14260010760535 -51 3634;133601565405\
    1 -48 3635;-15066920341299 -50 3636;5309553175277 -50 3637;353987364813 -50 3637;1299597045210\
    5 -51 3638;232008582583 -51 3639;4350098687943 -51 3640;20514690318211 -51 3640;7221930818783 \
    -51 3641;205006736205 -48 3642;1922106166473 -50 3643;-10394060674225 -51 3643;-217296176611 -\
    48 3644;-1203619799461 -48 3645;9276139718677 -51 3646;5043855137953 -50 3647;-137396193725 -5\
    1 3647;-3319075653807 -50 3648"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (21 : Fin 376) 341 35 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block347.matrixQ orbit (21 : Fin 376)
    (ReplaySquareRows.Block347.matrixRow (21 : Fin 376)) 4503599627370496 true 341 35 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-3319075653807 -50 3648;9\
    950314082181 -51 3647;9276139718677 -51 3646;-1203619799461 -48 3645;-217296176611 -48 364\
    4;-6549848341279 -51 3643;205006736205 -48 3642;7221930818783 -51 3641;12432394503077 -50 \
    3640;232008582583 -51 3639;12995970452105 -51 3638;2831770270045 -49 3637;-15066920341299 \
    -50 3636;1336015654051 -48 3635;14260010760535 -51 3634;20364897191701 -51 3633;2999366118\
    17 -50 3632;1800532583783 -50 3631;824174975551 -47 3630;-13232707242135 -51 3629;-8230649\
    355371 -51 3628;2804662514793 -50 3627;-6523089158355 -51 3626;5989399324795 -50 3625;-384\
    4835876283 -49 3624;-3051275427241 -50 3623;-9432100061399 -50 3622;-3103348207189 -50 362\
    1;125600153771 -49 3620;25858836070937 -51 3619;-21155335799091 -51 3618;-596207641981 -4\
    7 3617;1633575079129 -50 3616;1630378549253 -50 3615;-50629711481 -46 3614;-7167148258233 \
    -50 3613;6019658242105 -51 3612;13757038931975 -50 3611;-13421107277709 -50 3610;-10687712\
    80247 -47 3609;536901621321 -47 3608;-20760592119281 -51 3607;-5567440612483 -51 3606;2023\
    2395004071 -51 3605;2968492875671 -49 3604;-12641808437 -45 3603;-8646247141245 -51 3602;-\
    6113627116923 -51 3601;-6588526058149 -49 3600;-775773032619 -47 3599;-8713792341291 -51 3\
    598;-2726345399625 -51 3597;-11737683364845 -51 3596;-858230816563 -48 3595;2592211746005 \
    -51 3594;11221053435433 -51 3593;-11805637600051 -51 3592;9150256902035 -51 3591;-16903717\
    804769 -51 3590;-2494032689481 -49 3589;-1905508922547 -50 3588;-7672819222421 -50 3587;-1\
    7279754307309 -51 3586;2076058140277 -51 3585;-2901643982517 -50 3584;1725229259467 -50 35\
    83;-770243050847 -51 3582;-15432037656141 -51 3581;5637742214607 -50 3580;21147852375439 -\
    51 3579;990187879933 -47 3578;3296553131017 -50 3577;798929706831 -50 3576;-2086677571994\
    3 -51 3575;19805534016761 -51 3574;5067345640763 -51 3573;2921237035347 -51 3572;-31867072\
    77323 -50 3571;18508421080471 -51 3570;2188394540051 -48 3569;5156778387281 -51 3568;-7290\
    906403873 -51 3567;-2407303128789 -50 3566;12740533406665 -51 3565;12004040863231 -51 3564\
    \x3b-897138745899 -50 3563;5798479422827 -50 3562;-277019130051 -44 3561;7138782505169 -5\
    1 3560;5614655647793 -50 3559;1420914792081 -51 3558;5969723650321 -51 3557;1184552108555\
    5 -51 3556;-12460561366107 -51 3555;282089930049 -48 3554;5237241879241 -51 3553;-17325229\
    732969 -51 3552;-296731569081 -49 3551;-3939465094447 -51 3550;-29630614849 -42 3549;42962\
    25169903 -50 3548;-2317820425717 -50 3547;4294739808771 -51 3546;59656056011 -44 3545;3111\
    177536841 -51 3544;-8015901987569 -51 3543;6150638643447 -50 3542;-24762935419197 -51 3541\
    \x3b21333517384449 -51 3540;-3902915804855 -51 3539;18269577939737 -51 3538;-234416956455\
    5 -50 3537;1722036643409 -49 3536;-5222032938153 -50 3535;-14368963875149 -51 3534;2140898\
    96451 -49 3533;68137146147 -50 3532;4644123639549 -50 3531;-394185199801 -47 3530;-2680554\
    891097 -51 3529;17689047914903 -51 3528;-8987376945029 -51 3527;504953117797 -47 3526;-352\
    2422015953 -51 3525;-3717848449861 -51 3524;-129075466709 -45 3523;-2305258538531 -50 3522\
    \x3b9345772839779 -50 3521;-1110762375823 -47 3520;-1653440899595 -49 3519;7117120332195 -\
    51 3518;-1575131677667 -48 3517;-8111155614337 -51 3516;2431467484433 -49 3515;52358639182\
    49 -49 3514;2936657605431 -51 3513;-2784810302923 -49 3512;206418809175 -51 3511;-57014550\
    10573 -51 3510;1783941305581 -51 3509;-2317431280009 -51 3508;15696818354123 -50 3507;-712\
    7814031551 -50 3506;1524632748793 -48 3505;1048253951217 -51 3504;-1323658674893 -51 3503;\
    2487290043375 -48 3502;8409066696663 -51 3501;-6596468830331 -50 3500;2327458477789 -51 34\
    99;14578429988621 -51 3498;827764392629 -47 3497;7633399638319 -49 3496;2513667681441 -50 \
    3495;21059122853883 -51 3494;-16427858897049 -51 3493;-4897710444111 -51 3492;-32947204524\
    5 -45 3491;55364372309 -49 3490;3897176432987 -51 3489;5794340926993 -51 3488;-23384378038\
    31 -49 3487;6763150691747 -50 3486;-404990768187 -46 3485;6276858153049 -51 3484;-16877628\
    39679 -49 3483;-7551784344825 -51 3482;-21948191729921 -51 3481;14452770988865 -51 3480;15\
    209785978725 -51 3479;-489288965937 -51 3478;449202498101 -51 3477;4869279842711 -51 3476;\
    4136330135197 -50 3475;-21294150711845 -51 3474;690089680627 -48 3473;-3057016148549 -50 3\
    472;5057781287725 -49 3471;8955764665617 -50 3470;-15984442071899 -51 3469;-5414262932655 \
    -50 3468;485771504569 -47 3467;24687348431129 -51 3466;-3517437070897 -51 3465;13979492361\
    349 -50 3464;-4470207957191 -50 3463;6847896937735 -51 3462;-3620010238235 -51 3461;110724\
    70835029 -51 3460;-5843747928315 -49 3459;14926312500841 -51 3458;8764772130949 -50 3457;8\
    2451193833 -47 3456;109857927255 -44 3455;983632436913 -51 3454;-31287026874327 -51 3453;-\
    5337656573557 -50 3452;2414810838865 -49 3451;7156743220519 -51 3450;-3964360126779 -50 34\
    49;16902921266067 -51 3448;17656399145891 -51 3447;14222861400797 -51 3446;-6025127768511 \
    -51 3445;1629180936219 -50 3444;485056694331 -50 3443;7389082319019 -51 3442;490001512834\
    9 -51 3441;1219603651957 -49 3440;-14185729368547 -51 3439;-2354111654905 -50 3438;2785395\
    614289 -51 3437;1871701485467 -50 3436;30697452346633 -51 3435;-121781688399 -50 3097;1552\
    8601026157 -51 2751;1249739771319 -49 2528;-9513844218625 -51 2307;4215023539119 -51 2084;\
    14525209100899 -51 1730;-11063805926443 -51 1368;-1490598810997 -50 1134;2480069425371 -5\
    0 904"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "9276139718677 -51 27039188096385536;7\
    221930818783 -51 27039188088000512;-3319075653807 -50 27039188087996928;-217296176611 -48 \
    27039188079608320;12432394503077 -50 27039187953811456;9950314082181 -51 27039187953779200\
    \x3b-6549848341279 -51 27039187945390592;205006736205 -48 27039187825856512;232008582583 -\
    51 27039187811176448;-1203619799461 -48 27039187811172864;2804662514793 -50 27039119645376\
    512;-13232707242135 -51 27039119643279360;-6523089158355 -51 27039119636987904;-8230649355\
    371 -51 27039119509061632;5989399324795 -50 27039119502770176;-15066920341299 -50 27039119\
    376908800;-3051275427241 -50 27039119368552448;299936611817 -50 27039119368523776;12995970\
    452105 -51 27039119368520192;1800532583783 -50 27039119364329472;2831770270045 -49 2703911\
    9364325888;14260010760535 -51 27039119360131584;-9432100061399 -50 27039119234334720;20364\
    897191701 -51 27039119225913856;-3844835876283 -49 27039119106408448;-3103348207189 -50 27\
    039119100116992;824174975551 -47 27039119091699712;1336015654051 -48 27039119091696128;125\
    600153771 -49 27039115079847936;25858836070937 -51 27039115075649544;1630378549253 -50 270\
    39115073556480;-596207641981 -47 27039115065167872;-50629711481 -46 27039114939367424;1633\
    575079129 -50 27039114930950144;-21155335799091 -51 27039114807214088;-7167148258233 -50 2\
    7039114796732416;6019658242105 -51 27036989006024704;-13421107277709 -50 27036989003927552\
    \x3b13757038931975 -50 27036988999733248;-12641808437 -45 27036988997636096;2968492875671 \
    -49 27036988995538944;-20760592119281 -51 27036988989247488;536901621321 -47 2703698898715\
    0336;20232395004071 -51 27036988863447040;-8646247141245 -51 27036988861349888;-1068771280\
    247 -47 27036988855029760;-5567440612483 -51 27036988852932608;-6113627116923 -51 27036988\
    785823744;-2494032689481 -49 27036851835535360;-7672819222421 -50 27036851833438208;-19055\
    08922547 -50 27036851829243904;2076058140277 -51 27036851827146752;-17279754307309 -51 270\
    36851825049600;-2901643982517 -50 27036851690831872;-15432037656141 -51 27036851623723008;\
    -6588526058149 -49 27036851499958784;-11805637600051 -51 27036851497861632;-770243050847 -\
    51 27036851493699584;11221053435433 -51 27036851493667328;-8713792341291 -51 2703685149157\
    0176;1725229259467 -50 27036851489505280;-775773032619 -47 27036851489473024;915025690203\
    5 -51 27036851485278720;-858230816563 -48 27036851483181568;-2726345399625 -51 27036851481\
    084416;-11737683364845 -51 27036851478987264;5637742214607 -50 27036851359481856;211478523\
    75439 -51 27036851355287552;-16903717804769 -51 27036851346870272;2592211746005 -51 270368\
    51344769536;-7290906403873 -51 27035889360179200;5156778387281 -51 27035889358082048;-8971\
    38745899 -50 27035889351790592;-277019130051 -44 27035889347596288;5798479422827 -50 27035\
    889345499136;-2407303128789 -50 27035889343401984;12004040863231 -51 27035889339207680;127\
    40533406665 -51 27035889337110528;7138782505169 -51 27035889270001664;-8987518087913 -51 2\
    7034790043586560;-3717848449861 -51 27034790041489408;-8987376945029 -51 27034790033100800\
    \x3b-11783251885329 -51 27034789840191488;25768297799655 -51 27034789831774208;-2305258538\
    531 -50 27034789764665344;2936657605431 -51 27034515436240896;-2784810302923 -49 270345154\
    34143744;206418809175 -51 27034515432046592;-5701455010573 -51 27034515230720000;934577283\
    9779 -50 27034515167776768;-1110762375823 -47 27034515165679616;-2317431280009 -51 2703451\
    5163611136;-8111155614337 -51 27034515163582464;2431467484433 -49 27034515157291008;711712\
    0332195 -51 27034515155193856;1783941305581 -51 27034515096502272;-1653440899595 -49 27034\
    515088084992;15696818354123 -50 27034514962284544;-1575131677667 -48 27034514953867264;-71\
    27814031551 -50 27034514895175680;5235863918249 -49 27034514886758400;-3186707277323 -50 2\
    7034513091592256;19805534016761 -51 27034513087397952;2188394540051 -48 27034513085300800;\
    990187879933 -47 27034513083203648;2921237035347 -51 27034513079009344;-20866775719943 -5\
    1 27034513076912192;3296553131017 -50 27034513009803328;798929706831 -50 27034512942694464\
    \x3b18508421080471 -51 27034512810574336;5067345640763 -51 27034512808476736;152463274879\
    3 -48 27034497987903552;8409066696663 -51 27034497983713280;-1323658674893 -51 27034497975\
    324672;-6596468830331 -50 27034497782415360;2487290043375 -48 27034497773998080;1048253951\
    217 -51 27034497719468096;2327458477789 -51 27034497706889216;-3939465094447 -51 270343778\
    00155136;4296225169903 -50 27034377793863680;-296731569081 -49 27034377791766528;-29630614\
    849 -42 27034377785475072;-2317820425717 -50 27034377718366208;59656056011 -44 27034377584\
    148480;3111177536841 -51 27034377517039616;1420914792081 -51 27034377464578560;52372418792\
    41 -51 27034377458287104;5614655647793 -50 27034377456189952;4294739808771 -51 27034377449\
    930752;282089930049 -48 27034377449898496;5969723650321 -51 27034377447801344;-12460561366\
    107 -51 27034377443607040;-17325229732969 -51 27034377441509888;11845521085555 -51 2703437\
    7439412736;6150638643447 -50 27034214255821312;-14368963875149 -51 27034214249529856;18269\
    577939737 -51 27034214243238400;68137146147 -50 27034214241141248;-8015901987569 -51 27034\
    214239044096;1722036643409 -49 27034214232752640;21333517384449 -51 27034214230655488;2782\
    2660270685 -51 27025993950564352;-329472045245 -45 27025993948467200;2513667681441 -50 270\
    25993940078592;-4676252954875 -51 27025993814278144;51592721407159 -51 27025993805860864;3\
    897176432987 -51 27025993747169280;-16427858897049 -51 27025993738752000;5794340926993 -5\
    1 27025993671643136;449202498101 -51 27025719343218688;4136330135197 -50 27025719339024384\
    \x3b4869279842711 -51 27025719209000960;-21294150711845 -51 27025719204806656;69008968062\
    7 -48 27025719137697792;5057781287725 -49 27025719007674368;-21948191729921 -51 2702571900\
    7642112;14452770988865 -51 27025719005544960;-3057016148549 -50 27025719003480064;-2338437\
    803831 -49 27025719003447808;6763150691747 -50 27025718999253504;15209785978725 -51 270257\
    18997156352;-404990768187 -46 27025718995059200;6276858153049 -51 27025718992962048;895576\
    4665617 -50 27025718936371200;-1687762839679 -49 27025718925853184;-15984442071899 -51 270\
    25718806347776;-5414262932655 -50 27025718802153472;-489288965937 -51 27025718793736192;-7\
    551784344825 -51 27025718791635456;14926312500841 -51 27025427218301440;13979492361349 -5\
    0 27025427212009984;82451193833 -47 27025427151196160;6847896937735 -51 27025427144901120;\
    -5337656573557 -50 27025427077792256;485771504569 -47 27025427010683392;24687348431129 -5\
    1 27025426876465664;983632436913 -51 27025426748542976;11072470835029 -51 2702542674224793\
    6;7156743220519 -51 27023794860199936;14222861400797 -51 27023794858102784;-6025127768511 \
    -51 27023794856005632;-3964360126779 -50 27023794849714176;16902921266067 -51 270237948476\
    17024;1629180936219 -50 27023794721816576;17656399145891 -51 27023794713399296;48505669433\
    1 -50 27023794646290432;-2354111654905 -50 27023245372850176;1871701485467 -50 27023245368\
    655872;7389082319019 -51 27023245104386048;1219603651957 -49 27023245100191744;-1217816883\
    99 -50 27023245095997440;1249739771319 -49 27023245093900288;-9513844218625 -51 2702324509\
    1803136;14525209100899 -51 27023244957585408;-1490598810997 -50 27023244890476544;49000151\
    28349 -51 22518545961193984;2785395614289 -51 22518545961190400;-3517437070897 -51 2251854\
    5961189896;-24762935419197 -51 22518545961189889;-14185729368547 -51 22518545959096832;876\
    4772130949 -50 22518545959092744;-5222032938153 -50 22518545959092737;4215023539119 -51 22\
    518545952805376;30697452346633 -51 22518545952801792;-4470207957191 -50 22518545952801288;\
    -3902915804855 -51 22518545952801281;15528601026157 -51 22518545824879104;-31287026874327 \
    -51 22518545824878656;109857927255 -44 22518545824878600;214089896451 -49 2251854582487859\
    3;-11063805926443 -51 22518545818587648;-5843747928315 -49 22518545818583616;-362001023823\
    5 -51 22518545818583560;-2344169564555 -50 22518545818583553;2480069425371 -50 22518545751\
    478784;2414810838865 -49 22518545751474696;4644123639549 -50 22518545751474689"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 21 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ)
    orbit (21 : Fin 376) 21 355 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block347.matrixQ orbit (21 : Fin 376)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit
    (21 : Fin 376) 21 64 291 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (21 : Fin
      376) 85 64 227 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (21 : Fin
      376) 149 64 163 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (21 : Fin
      376) 213 64 99 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block347.matrixQ) orbit (21 : Fin
      376) 277 64 35 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq, part320_eq]

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 21 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 21 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource347UpperRows021Count001
end
end
end
