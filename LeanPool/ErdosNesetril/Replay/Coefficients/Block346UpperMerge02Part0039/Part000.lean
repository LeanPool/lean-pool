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

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows312Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 312 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "23564133579815 -51 15532;12800\
    77559329 -49 15533;-952732213285 -50 15533;-3305500005161 -51 15534;3342701962521 -51 15499;92\
    49484051653 -51 15499;-9038181691433 -50 15520;-3891271792153 -50 15429;-21452033703723 -51 15\
    429;220034604021 -46 15456;-8883032727629 -51 15477;1594199362487 -50 15535;114181259231 -47 1\
    5536;-2115251834037 -51 15536;-2634784736205 -48 15537;481727028833 -50 15538;-1845465218811 -\
    51 15538;20700837637087 -51 15539;-954357833943 -47 15540;-1719726962283 -49 15541;-2760383531\
    65 -49 15541;4796467272207 -51 15542;-108392657423 -48 15543;8536492987641 -50 15544;-59595955\
    0781 -48 15545;-2275064663775 -51 15545;-448322219789 -49 15546"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-448322219789 -49 15546;-\
    7042741070023 -51 15545;8536492987641 -50 15544;-108392657423 -48 15543;4796467272207 -51 \
    15542;-249470664431 -46 15541;-954357833943 -47 15540;20700837637087 -51 15539;-8820111611\
    45 -51 15538;-2634784736205 -48 15537;-288351686341 -51 15536;1594199362487 -50 15535;-330\
    5500005161 -51 15534;1607422905373 -50 15533;23564133579815 -51 15532;-9038181691433 -50 1\
    5520;6296093007087 -50 15499;-8883032727629 -51 15477;220034604021 -46 15456;-292345772880\
    29 -51 15429"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "4796467272207 -51 534641873;2070083763708\
    7 -51 534641871;-249470664431 -46 534641866;-882011161145 -51 534641864;8536492987641 -50 5346\
    41862;-108392657423 -48 534641746;-448322219789 -49 534641734;-954357833943 -47 534641682;-704\
    2741070023 -51 534641670;-9750173987013 -51 469693457;-954357833943 -47 469693455;-62387887819\
    87 -51 469693453;-2170729131709 -51 469693451;-24625452535647 -51 469693444;-8213103917509 -5\
    1 469693442;633168271883 -46 469693440;-8883032727629 -51 436139025;-16056766971917 -50 436139\
    019;-4232685740049 -49 436139010;1594199362487 -50 436139008;-3305500005161 -51 402584587;1607\
    422905373 -50 402584578;23564133579815 -51 402584576;-3305500005161 -51 134149132;160742290537\
    3 -50 134149123;23564133579815 -51 134149120"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 312 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (312 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (312 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (312 : Fin 339)) 4503599627370496 true 312 27 (by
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
    expand_routedSlice 312 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 312 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows312Count001

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows313Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 313 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "10608019083065 -50 15547;33205\
    94876623 -49 15548;3278253172413 -51 15549;-1803910334065 -49 15500;-1717209179041 -51 15501;2\
    740552401437 -50 15521;3994367558811 -50 15430;-3397185091633 -50 15431;1166139889727 -48 1545\
    7;12390784961903 -51 15478;622649712095 -51 15536;-261411948651 -51 15550;1050861894825 -50 15\
    551;35155430009 -51 15552;2898086666479 -50 15553;8761105273975 -51 15554;6119919863729 -51 15\
    555;-3461978980845 -50 15556;2059637066763 -50 15557;12140996076495 -50 15558;446576661251 -5\
    0 15559;-584931648937 -49 15560;2861411493029 -49 15561;-3921896548383 -50 15562;898298203387 \
    -50 15563;-3857492584803 -51 15564"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "446576661251 -50 534641937;3040191201671\
    9 -51 534641934;8761105273975 -51 534641933;2059637066763 -50 534641930;2898086666479 -50 5346\
    41929;2861411493029 -49 534641864;-6197219180551 -51 534641736;-1281840388729 -49 534641676;-3\
    921896548383 -50 534641672;-584931648937 -49 469693585;-3461978980845 -50 469693583;4465766612\
    51 -50 469693582;6119919863729 -51 469693580;-3857492584803 -51 469693579;12140996076495 -50 4\
    69693578;2059637066763 -50 469693573;12390784961903 -51 469693522;2740552401437 -50 469693518;\
    1166139889727 -48 469693517;35155430009 -51 469693516;3521948047467 -50 469693514;-12494434441\
    23 -49 469693513;1050861894825 -50 469693512;-709734001651 -50 469693509;18117752607 -48 46969\
    3508;-261411948651 -51 469693507;2861411493029 -49 469693444;622649712095 -51 469693442;123907\
    84961903 -51 436139090;2740552401437 -50 436139086;9364274547825 -51 436139084;-1717209179041 \
    -51 436139082;-293290399601 -47 436139080;-1803910334065 -49 436139077;7727323168971 -51 43613\
    9075;622649712095 -51 436139010;3278253172413 -51 402584652;3320594876623 -49 402584648;106080\
    19083065 -50 402584643;3278253172413 -51 134149229;3320594876623 -49 134149225;10608019083065 \
    -50 134149220"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 313 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (313 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (313 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (313 : Fin 339)) 4503599627370496 true 313 26 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 313 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 313 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows313Count001

namespace EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0156



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows312Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows313Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "446576661251 -50 534641937;3040191201671\
    9 -51 534641934;8761105273975 -51 534641933;2059637066763 -50 534641930;2898086666479 -50 5346\
    41929;4796467272207 -51 534641873;20700837637087 -51 534641871;-249470664431 -46 534641866;105\
    63634810971 -51 534641864;8536492987641 -50 534641862;-108392657423 -48 534641746;-61972191805\
    51 -51 534641736;-448322219789 -49 534641734;-954357833943 -47 534641682;-1281840388729 -49 53\
    4641676;-3921896548383 -50 534641672;-7042741070023 -51 534641670;-584931648937 -49 469693585;\
    -3461978980845 -50 469693583;446576661251 -50 469693582;6119919863729 -51 469693580;-385749258\
    4803 -51 469693579;12140996076495 -50 469693578;2059637066763 -50 469693573;12390784961903 -5\
    1 469693522;2740552401437 -50 469693518;1166139889727 -48 469693517;35155430009 -51 469693516;\
    3521948047467 -50 469693514;-1249443444123 -49 469693513;1050861894825 -50 469693512;-70973400\
    1651 -50 469693509;18117752607 -48 469693508;-261411948651 -51 469693507;-9750173987013 -51 46\
    9693457;-954357833943 -47 469693455;-6238788781987 -51 469693453;-2170729131709 -51 469693451;\
    -13179806563531 -51 469693444;-3795227102707 -50 469693442;633168271883 -46 469693440;12390784\
    961903 -51 436139090;2740552401437 -50 436139086;9364274547825 -51 436139084;-1717209179041 -5\
    1 436139082;-293290399601 -47 436139080;-1803910334065 -49 436139077;7727323168971 -51 4361390\
    75;-8883032727629 -51 436139025;-16056766971917 -50 436139019;-16308093248101 -51 436139010;15\
    94199362487 -50 436139008;3278253172413 -51 402584652;3320594876623 -49 402584648;106080190830\
    65 -50 402584643;-3305500005161 -51 402584587;1607422905373 -50 402584578;23564133579815 -51 4\
    02584576;3278253172413 -51 134149229;3320594876623 -49 134149225;10608019083065 -50 134149220;\
    -3305500005161 -51 134149132;1607422905373 -50 134149123;23564133579815 -51 134149120"

theorem rowsMatch : ReplayPlan346350.merge 68 1745040236779110505405806543221424469
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows312Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows313Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource346UpperRows312Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows313Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows312Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows313Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource346UpperRows312Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows313Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows312Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows313Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0156

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows314Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 314 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "15877482241059 -51 15547;4\
    710292684789 -51 15549;-7764970033893 -51 15501;-370887681807 -51 15500;401435833061 -49 1\
    5521;8808195782399 -51 15431;3512925529729 -51 15430;-2965207790469 -50 15457;-25251994088\
    43 -51 15478;-9394589459103 -51 15536;2156376459095 -51 15551;346317459885 -50 15550;27601\
    03766961 -50 15552;5983790651953 -50 15554;43001346647 -45 15553;1112708749281 -51 15555;-\
    2931415049653 -51 15556;-106739341979 -51 15558;5474397525929 -50 15557;7639551432351 -51 \
    15559;-12163947915361 -51 15560;3079610511767 -49 15561;1627583900017 -51 15563;-210052403\
    9461 -49 15562;-998522745073 -51 15564"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "7639551432351 -51 534641937;502984703651 \
    -50 534641934;5983790651953 -50 534641933;5474397525929 -50 534641930;43001346647 -45 53464192\
    9;3079610511767 -49 534641864;-6581235330217 -50 534641736;-325957787409 -49 534641676;-210052\
    4039461 -49 534641672;-12163947915361 -51 469693585;-2931415049653 -51 469693583;763955143235\
    1 -51 469693582;1112708749281 -51 469693580;-998522745073 -51 469693579;-106739341979 -51 4696\
    93578;5474397525929 -50 469693573;-2525199408843 -51 469693522;401435833061 -49 469693518;-296\
    5207790469 -50 469693517;2760103766961 -50 469693516;4202611270013 -51 469693514;652236230151 \
    -47 469693513;2156376459095 -51 469693512;2381198503601 -51 469693509;-4889170628115 -51 46969\
    3508;346317459885 -50 469693507;3079610511767 -49 469693444;-9394589459103 -51 469693442;-2525\
    199408843 -51 436139090;401435833061 -49 436139086;-51276005877 -48 436139084;-7764970033893 -\
    51 436139082;5482286120747 -50 436139080;-370887681807 -51 436139077;4205560449499 -51 4361390\
    75;-9394589459103 -51 436139010;4710292684789 -51 402584652;15877482241059 -51 402584643;47102\
    92684789 -51 134149229;15877482241059 -51 134149220"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 314 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (314 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (314 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (314 : Fin 339)) 4503599627370496 true 314 25 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 314 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 314 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows314Count001

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows315Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 315 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "36294039850319 -52 15565;9\
    267272523831 -51 15502;-3092329413095 -51 15502;3945485558151 -50 15522;158857447427 -47 1\
    5432;11932273771401 -51 15432;1162340683381 -51 15458;-5005532967293 -51 15479;82344431077\
    93 -51 15537;-2624779819851 -51 15552;1837479052915 -50 15552;1589034761633 -49 15566;-163\
    56520034799 -51 15567;809523488019 -49 15567;545856832003 -47 15568;-4936768430809 -50 155\
    69;2691228805759 -51 15570;7811678548991 -51 15570;301403605931 -47 15571;-2621316164723 -\
    50 15572;-1575527434061 -50 15573;-9027398878293 -51 15574;212888280423 -49 15574;-4605815\
    314121 -49 15575"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-4605815314121 -49 15575;-817\
    5845756601 -51 15574;-1575527434061 -50 15573;-2621316164723 -50 15572;301403605931 -47 15571;\
    5251453677375 -50 15570;-4936768430809 -50 15569;545856832003 -47 15568;-13118426082723 -51 15\
    567;1589034761633 -49 15566;36294039850319 -52 15565;1050178285979 -51 15552;8234443107793 -5\
    1 15537;3945485558151 -50 15522;385933944421 -47 15502;-5005532967293 -51 15479;1162340683381 \
    -51 15458;14473992930233 -51 15432"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "301403605931 -47 534642001;5251453677\
    375 -50 534641999;545856832003 -47 534641998;-13118426082723 -51 534641934;-1575527434061 \
    -50 534641871;-4605815314121 -49 534641743;-2621316164723 -50 534641738;-8175845756601 -5\
    1 534641679;-4936768430809 -50 534641678;-2621316164723 -50 469693873;-4936768430809 -50 4\
    69693871;301403605931 -47 469693870;-5005532967293 -51 469693810;8312340214175 -50 4696938\
    06;-17260920573103 -51 469693805;1589034761633 -49 469693804;5251453677375 -50 469693582;3\
    85933944421 -47 469693580;14473992930233 -51 469693579;-13118426082723 -51 469693518;-8175\
    845756601 -51 469693517;1050178285979 -51 469693516;-1575527434061 -50 469693453;823444310\
    7793 -51 469693451;-5005532967293 -51 436139378;3945485558151 -50 436139374;7518479729913 \
    -51 436139372;385933944421 -47 436139086;3881042804053 -49 436139084;8234443107793 -51 436\
    139019;36294039850319 -52 402584940;36294039850319 -52 134149517"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 315 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (315 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (315 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (315 : Fin 339)) 4503599627370496 true 315 24 (by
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
    expand_routedSlice 315 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 315 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows315Count001

namespace EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0157



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows314Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows315Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "301403605931 -47 534642001;5251453677\
    375 -50 534641999;545856832003 -47 534641998;7639551432351 -51 534641937;-12112456675421 -\
    51 534641934;5983790651953 -50 534641933;5474397525929 -50 534641930;43001346647 -45 53464\
    1929;-1575527434061 -50 534641871;3079610511767 -49 534641864;-4605815314121 -49 534641743\
    \x3b-2621316164723 -50 534641738;-6581235330217 -50 534641736;-8175845756601 -51 534641679\
    \x3b-4936768430809 -50 534641678;-325957787409 -49 534641676;-2100524039461 -49 534641672;\
    -2621316164723 -50 469693873;-4936768430809 -50 469693871;301403605931 -47 469693870;-5005\
    532967293 -51 469693810;8312340214175 -50 469693806;-17260920573103 -51 469693805;15890347\
    61633 -49 469693804;-12163947915361 -51 469693585;-2931415049653 -51 469693583;18142458787\
    101 -51 469693582;7287651860017 -51 469693580;1684433773145 -48 469693579;-106739341979 -5\
    1 469693578;5474397525929 -50 469693573;-2525199408843 -51 469693522;-11512682750479 -51 4\
    69693518;-14106261337539 -51 469693517;6570385819901 -51 469693516;4202611270013 -51 46969\
    3514;652236230151 -47 469693513;2156376459095 -51 469693512;2381198503601 -51 469693509;-4\
    889170628115 -51 469693508;346317459885 -50 469693507;-1575527434061 -50 469693453;8234443\
    107793 -51 469693451;3079610511767 -49 469693444;-9394589459103 -51 469693442;-50055329672\
    93 -51 436139378;3945485558151 -50 436139374;7518479729913 -51 436139372;-2525199408843 -5\
    1 436139090;1945171610745 -49 436139086;3778490792299 -49 436139084;-7764970033893 -51 436\
    139082;5482286120747 -50 436139080;-370887681807 -51 436139077;4205560449499 -51 436139075\
    \x3b8234443107793 -51 436139019;-9394589459103 -51 436139010;36294039850319 -52 402584940;\
    4710292684789 -51 402584652;15877482241059 -51 402584643;36294039850319 -52 134149517;4710\
    292684789 -51 134149229;15877482241059 -51 134149220"

theorem rowsMatch : ReplayPlan346350.merge 72 1351298452581109577236339867570471445
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows314Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows315Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource346UpperRows314Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows315Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows314Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows315Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource346UpperRows314Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows315Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows314Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows315Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0157

namespace EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0078



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0156.source ++
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0157.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "301403605931 -47 534642001;5251453677\
    375 -50 534641999;545856832003 -47 534641998;8532704754853 -51 534641937;9144727670649 -5\
    0 534641934;20728686577881 -51 534641933;1883508648173 -48 534641930;4274129759183 -50 534\
    641929;4796467272207 -51 534641873;17549782768965 -51 534641871;-249470664431 -46 53464186\
    6;22882076858039 -51 534641864;8536492987641 -50 534641862;-108392657423 -48 534641746;-46\
    05815314121 -49 534641743;-2621316164723 -50 534641738;-19359689840985 -51 534641736;-4483\
    22219789 -49 534641734;-954357833943 -47 534641682;-8175845756601 -51 534641679;-493676843\
    0809 -50 534641678;-803899088069 -48 534641676;-8122944627305 -50 534641672;-704274107002\
    3 -51 534641670;-2621316164723 -50 469693873;-4936768430809 -50 469693871;301403605931 -4\
    7 469693870;-5005532967293 -51 469693810;8312340214175 -50 469693806;-17260920573103 -51 4\
    69693805;1589034761633 -49 469693804;-14503674511109 -51 469693585;-9855373011343 -51 4696\
    93583;19035612109603 -51 469693582;6703785861873 -50 469693580;9617977600357 -51 469693579\
    \x3b24175252811011 -51 469693578;1883508648173 -48 469693573;2466396388265 -49 469693522;-\
    6031577947605 -51 469693518;-4777142219723 -51 469693517;3302770624955 -50 469693516;11246\
    507364947 -51 469693514;1359501476481 -49 469693513;4258100248745 -51 469693512;9617305002\
    99 -51 469693509;-4744228607259 -51 469693508;431222971119 -51 469693507;-9750173987013 -5\
    1 469693457;-954357833943 -47 469693455;-9389843650109 -51 469693453;1515928494021 -49 469\
    693451;-861364516463 -51 469693444;-16985043664517 -51 469693442;633168271883 -46 46969344\
    0;-5005532967293 -51 436139378;3945485558151 -50 436139374;7518479729913 -51 436139372;246\
    6396388265 -49 436139090;6630895622927 -50 436139086;24478237717021 -51 436139084;-4741089\
    606467 -50 436139082;3135962923939 -50 436139080;-7586529018067 -51 436139077;596644180923\
    5 -50 436139075;-8883032727629 -51 436139025;-23879090836041 -51 436139019;-6425670676801 \
    -49 436139010;1594199362487 -50 436139008;36294039850319 -52 402584940;3994272928601 -50 4\
    02584652;3320594876623 -49 402584648;37093520407189 -51 402584643;-3305500005161 -51 40258\
    4587;1607422905373 -50 402584578;23564133579815 -51 402584576;36294039850319 -52 134149517\
    \x3b3994272928601 -50 134149229;3320594876623 -49 134149225;37093520407189 -51 134149220;-\
    3305500005161 -51 134149132;1607422905373 -50 134149123;23564133579815 -51 134149120"

theorem rowsMatch : ReplayPlan346350.merge 127 782179528488127062519863534688169527051341572757
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0156.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0157.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0156.checked.append
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0157.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0156.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0157.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0156.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0157.keysMatch).trans
    (ReplayPlan346350.keys EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0156.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0157.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0078

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows316Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 316 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "11191868457649 -51 15489;-\
    6375646292047 -51 15490;-4933454560593 -51 15491;438683726549 -48 15415;-355597011385 -50 \
    15416;-4682613920611 -51 15447;1481025740273 -49 15469;5097124115937 -50 15492;47342079338\
    67 -51 15493;1124757385659 -51 15494;-5571398776335 -50 15495;-1268101738877 -48 15507;-71\
    65066075843 -51 15508;1394884038827 -51 15509;-8156889632349 -51 15510;-947680883431 -49 1\
    5503;-42527800465 -49 15504;-5793584992393 -50 15505;-45698423269 -44 15506;-264148868964\
    1 -50 15511;3671375930161 -50 15512;-1956164712363 -50 15513;-1722247037523 -50 15514"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1394884038827 -51 534642001;-57935849\
    92393 -50 534641999;-7165066075843 -51 534641998;-1268101738877 -48 534641994;-4252780046\
    5 -49 534641934;-947680883431 -49 534641930;-2641488689641 -50 534641866;-8156889632349 -5\
    1 534641743;-1722247037523 -50 534641738;-45698423269 -44 534641679;-1956164712363 -50 534\
    641678;3671375930161 -50 534641674;-8156889632349 -51 469693586;-45698423269 -44 469693583\
    \x3b1394884038827 -51 469693581;-1722247037523 -50 469693580;-5793584992393 -50 469693579;\
    -7165066075843 -51 469693577;-1268101738877 -48 469693572;-1956164712363 -50 469693514;-42\
    527800465 -49 469693513;3671375930161 -50 469693509;-947680883431 -49 469693508;-264148868\
    9641 -50 469693444;1481025740273 -49 402584751;-4933454560593 -51 402584750;-1582541147328\
    1 -51 402584747;-6375646292047 -51 402584746;11191868457649 -51 402584741;413563362889 -5\
    1 402584650;8243677746259 -51 402584645;5097124115937 -50 402584581;1481025740273 -49 1341\
    49295;-4933454560593 -51 134149294;-5571398776335 -50 134149292;-4682613920611 -51 1341492\
    91;-6375646292047 -51 134149290;11191868457649 -51 134149285;1124757385659 -51 134149226;4\
    734207933867 -51 134149221;-355597011385 -50 134149194;438683726549 -48 134149189;50971241\
    15937 -50 134149125"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 316 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (316 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (316 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (316 : Fin 339)) 4503599627370496 true 316 23 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 316 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 316 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows316Count001

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows317Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 317 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "27775116628157 -52 15489;-\
    1760700173003 -51 15491;337891282899 -51 15416;-89264042141 -49 15415;168588653037 -50 154\
    47;-910720645281 -50 15469;622333461819 -49 15492;-1423254250437 -51 15494;-282278564657 -\
    48 15493;2866103802577 -50 15495;12626264710449 -51 15508;22383586387 -49 15507;4686469247\
    53 -50 15509;1374285287885 -50 15510;-2668883400069 -51 15504;5705616350927 -51 15503;1051\
    0825832337 -51 15505;13843420045 -50 15506;-2075155253955 -51 15511;-378970720297 -46 1551\
    3;-214038403431 -49 15512;-739589041651 -48 15514"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "468646924753 -50 534642001;1051082583233\
    7 -51 534641999;12626264710449 -51 534641998;22383586387 -49 534641994;-2668883400069 -51 5346\
    41934;5705616350927 -51 534641930;-2075155253955 -51 534641866;1374285287885 -50 534641743;-73\
    9589041651 -48 534641738;13843420045 -50 534641679;-378970720297 -46 534641678;-214038403431 -\
    49 534641674;1374285287885 -50 469693586;13843420045 -50 469693583;468646924753 -50 469693581;\
    -739589041651 -48 469693580;10510825832337 -51 469693579;12626264710449 -51 469693577;22383586\
    387 -49 469693572;-378970720297 -46 469693514;-2668883400069 -51 469693513;-214038403431 -49 4\
    69693509;5705616350927 -51 469693508;-2075155253955 -51 469693444;-910720645281 -50 402584751;\
    -1760700173003 -51 402584750;1517346227807 -49 402584747;27775116628157 -52 402584741;-5426814\
    83769 -50 402584650;-653821171455 -49 402584645;622333461819 -49 402584581;-910720645281 -50 1\
    34149295;-1760700173003 -51 134149294;2866103802577 -50 134149292;168588653037 -50 134149291;2\
    7775116628157 -52 134149285;-1423254250437 -51 134149226;-282278564657 -48 134149221;337891282\
    899 -51 134149194;-89264042141 -49 134149189;622333461819 -49 134149125"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 317 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (317 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (317 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (317 : Fin 339)) 4503599627370496 true 317 22 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 317 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 317 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows317Count001

namespace EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0158



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows316Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows317Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2332177888333 -51 534642001;-10763441\
    52449 -51 534641999;2730599317303 -50 534641998;-2513819891367 -49 534641994;-283899460192\
    9 -51 534641934;1914892817203 -51 534641930;-7358132633237 -51 534641866;-5408319056579 -5\
    1 534641743;-4680603204127 -50 534641738;-2910855669171 -50 534641679;-8019696237115 -50 5\
    34641678;3243299123299 -50 534641674;-5408319056579 -51 469693586;-2910855669171 -50 46969\
    3583;2332177888333 -51 469693581;-4680603204127 -50 469693580;-1076344152449 -51 469693579\
    \x3b2730599317303 -50 469693577;-2513819891367 -49 469693572;-8019696237115 -50 469693514;\
    -2838994601929 -51 469693513;3243299123299 -50 469693509;1914892817203 -51 469693508;-7358\
    132633237 -51 469693444;2051330835265 -50 402584751;-1673538683399 -49 402584750;-97560265\
    62053 -51 402584747;-6375646292047 -51 402584746;50158853543455 -52 402584741;-67179960464\
    9 -51 402584650;5628393060439 -51 402584645;6341791039575 -50 402584581;2051330835265 -50 \
    134149295;-1673538683399 -49 134149294;-1352647486879 -49 134149292;-4345436614537 -51 134\
    149291;-6375646292047 -51 134149290;50158853543455 -52 134149285;-149248432389 -50 1341492\
    26;2475979416611 -51 134149221;-373302739871 -51 134149194;788103410957 -49 134149189;6341\
    791039575 -50 134149125"

theorem rowsMatch : ReplayPlan346350.merge 84 51571390201229641811405482
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows316Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows317Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource346UpperRows316Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows317Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows316Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows317Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource346UpperRows316Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows317Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows316Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows317Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0158

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows318Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 318 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "26709180111693 -52 15515;-4888\
    453023761 -51 15417;15655248326131 -51 15417;-1204043213153 -51 15448;1817346559387 -51 15470;\
    2317595352083 -51 15516;-4329125406115 -51 15517;1724756503479 -51 15517;7423508431919 -51 155\
    18;176273551163 -51 15526;3609253117563 -50 15526;-1555950865351 -49 15527;3071618932061 -51 1\
    5528;4790363364131 -50 15523;3632519351569 -50 15523;20083846681 -48 15524;2635686403947 -51 1\
    5525;-10196524596387 -51 15529;-1814063887121 -49 15530;-646275931145 -50 15530;-291230102164\
    7 -51 15531"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-2912301021647 -51 15531;-427\
    4403705387 -50 15530;-10196524596387 -51 15529;3071618932061 -51 15528;-1555950865351 -49 1552\
    7;7394779786289 -51 15526;2635686403947 -51 15525;20083846681 -48 15524;2105720678925 -48 1552\
    3;7423508431919 -51 15518;-651092225659 -49 15517;2317595352083 -51 15516;26709180111693 -52 1\
    5515;1817346559387 -51 15470;-1204043213153 -51 15448;5383397651185 -50 15417"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1555950865351 -49 534642225;755545055973\
    7 -51 534642001;2105720678925 -48 534641937;-10196524596387 -51 534641873;79658955207 -50 5346\
    41745;-5913121006827 -51 534641681;3071618932061 -51 469693874;2635686403947 -51 469693871;-15\
    55950865351 -49 469693869;-2912301021647 -51 469693806;20083846681 -48 469693805;739477978628\
    9 -51 469693581;-4274403705387 -50 469693518;2105720678925 -48 469693517;-10196524596387 -51 4\
    69693453;1817346559387 -51 402585039;26709180111693 -52 402585038;3109732609383 -50 402584942;\
    4081213199867 -50 402584654;2317595352083 -51 402584590;1817346559387 -51 134149583;2670918011\
    1693 -52 134149582;7423508431919 -51 134149518;-1204043213153 -51 134149486;-651092225659 -49 \
    134149230;5383397651185 -50 134149198;2317595352083 -51 134149134"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 318 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (318 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (318 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (318 : Fin 339)) 4503599627370496 true 318 21 (by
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
    expand_routedSlice 318 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 318 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows318Count001

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows319Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 319 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "3475009127467 -48 15411;10\
    2682974567 -47 15412;4453015841705 -51 15413;17766455073031 -51 15414;7334761720379 -51 15\
    418;-17591541684757 -51 15419;12882297014159 -51 15420;6256555745219 -51 15421;70666433626\
    57 -51 15437;-3451241420491 -51 15438;3032808699349 -50 15439;-4164885750879 -50 15440;-35\
    67471164931 -51 15433;23971793039153 -51 15434;-135668187975 -46 15435;-7433163980489 -51 \
    15436;-238088337363 -48 15441;6489762509705 -51 15442;-368233343915 -46 15443;-12172008302\
    61 -50 15444"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "3032808699349 -50 534641937;-34512414\
    20491 -51 534641934;2725261347457 -51 534641930;23971793039153 -51 534641929;-356747116493\
    1 -51 534641928;-238088337363 -48 534641864;-1345521645285 -48 534641736;-368233343915 -4\
    6 534641676;-14740647981 -45 534641672;-4164885750879 -50 469693522;-7433163980489 -51 469\
    693519;3032808699349 -50 469693517;-1217200830261 -50 469693516;-135668187975 -46 46969351\
    5;-3451241420491 -51 469693513;-368233343915 -46 469693512;23971793039153 -51 469693511;70\
    66643362657 -51 469693508;6489762509705 -51 469693507;-3567471164931 -51 469693506;-238088\
    337363 -48 469693442;17766455073031 -51 402584655;6256555745219 -51 402584652;445301584170\
    5 -51 402584651;12882297014159 -51 402584648;102682974567 -47 402584647;-17591541684757 -5\
    1 402584643;3475009127467 -48 402584642;7334761720379 -51 402584578;17766455073031 -51 134\
    149199;6256555745219 -51 134149196;4453015841705 -51 134149195;12882297014159 -51 13414919\
    2;102682974567 -47 134149191;-17591541684757 -51 134149187;3475009127467 -48 134149186;733\
    4761720379 -51 134149122"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 319 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (319 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (319 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (319 : Fin 339)) 4503599627370496 true 319 20 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 319 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 319 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows319Count001

namespace EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0159



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows318Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows319Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1555950865351 -49 534642225;75554505\
    59737 -51 534642001;11455691415049 -50 534641937;-3451241420491 -51 534641934;272526134745\
    7 -51 534641930;23971793039153 -51 534641929;-3567471164931 -51 534641928;-10196524596387 \
    -51 534641873;-238088337363 -48 534641864;79658955207 -50 534641745;-1345521645285 -48 534\
    641736;-5913121006827 -51 534641681;-368233343915 -46 534641676;-14740647981 -45 534641672\
    \x3b3071618932061 -51 469693874;2635686403947 -51 469693871;-1555950865351 -49 469693869;-\
    2912301021647 -51 469693806;20083846681 -48 469693805;7394779786289 -51 469693581;-4164885\
    750879 -50 469693522;-7433163980489 -51 469693519;-4274403705387 -50 469693518;11455691415\
    049 -50 469693517;-1217200830261 -50 469693516;-135668187975 -46 469693515;-3451241420491 \
    -51 469693513;-368233343915 -46 469693512;23971793039153 -51 469693511;7066643362657 -51 4\
    69693508;6489762509705 -51 469693507;-3567471164931 -51 469693506;-10196524596387 -51 4696\
    93453;-238088337363 -48 469693442;1817346559387 -51 402585039;26709180111693 -52 402585038\
    \x3b3109732609383 -50 402584942;17766455073031 -51 402584655;4081213199867 -50 402584654;6\
    256555745219 -51 402584652;4453015841705 -51 402584651;12882297014159 -51 402584648;102682\
    974567 -47 402584647;-17591541684757 -51 402584643;3475009127467 -48 402584642;23175953520\
    83 -51 402584590;7334761720379 -51 402584578;1817346559387 -51 134149583;26709180111693 -5\
    2 134149582;7423508431919 -51 134149518;-1204043213153 -51 134149486;-651092225659 -49 134\
    149230;17766455073031 -51 134149199;5383397651185 -50 134149198;6256555745219 -51 13414919\
    6;4453015841705 -51 134149195;12882297014159 -51 134149192;102682974567 -47 134149191;-175\
    91541684757 -51 134149187;3475009127467 -48 134149186;2317595352083 -51 134149134;73347617\
    20379 -51 134149122"

theorem rowsMatch : ReplayPlan346350.merge 64 442988113517681196216320095597696352
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows318Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows319Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource346UpperRows318Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows319Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows318Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows319Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource346UpperRows318Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows319Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows318Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows319Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0159

namespace EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0079



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0158.source ++
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0159.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1555950865351 -49 534642225;494381422403\
    5 -50 534642001;-1076344152449 -51 534641999;2730599317303 -50 534641998;-2513819891367 -49 53\
    4641994;11455691415049 -50 534641937;-1572559005605 -49 534641934;1160038541165 -49 534641930;\
    23971793039153 -51 534641929;-3567471164931 -51 534641928;-10196524596387 -51 534641873;-73581\
    32633237 -51 534641866;-238088337363 -48 534641864;79658955207 -50 534641745;-5408319056579 -5\
    1 534641743;-4680603204127 -50 534641738;-1345521645285 -48 534641736;-5913121006827 -51 53464\
    1681;-2910855669171 -50 534641679;-8019696237115 -50 534641678;-368233343915 -46 534641676;324\
    3299123299 -50 534641674;-14740647981 -45 534641672;3071618932061 -51 469693874;2635686403947 \
    -51 469693871;-1555950865351 -49 469693869;-2912301021647 -51 469693806;20083846681 -48 469693\
    805;-5408319056579 -51 469693586;-2910855669171 -50 469693583;4863478837311 -50 469693581;-468\
    0603204127 -50 469693580;-1076344152449 -51 469693579;2730599317303 -50 469693577;-25138198913\
    67 -49 469693572;-4164885750879 -50 469693522;-7433163980489 -51 469693519;-4274403705387 -50 \
    469693518;11455691415049 -50 469693517;-1217200830261 -50 469693516;-135668187975 -46 46969351\
    5;-8019696237115 -50 469693514;-1572559005605 -49 469693513;-368233343915 -46 469693512;239717\
    93039153 -51 469693511;3243299123299 -50 469693509;2245384044965 -49 469693508;6489762509705 -\
    51 469693507;-3567471164931 -51 469693506;-10196524596387 -51 469693453;-7358132633237 -51 469\
    693444;-238088337363 -48 469693442;1817346559387 -51 402585039;26709180111693 -52 402585038;31\
    09732609383 -50 402584942;2051330835265 -50 402584751;-1673538683399 -49 402584750;-9756026562\
    053 -51 402584747;-6375646292047 -51 402584746;50158853543455 -52 402584741;17766455073031 -5\
    1 402584655;4081213199867 -50 402584654;6256555745219 -51 402584652;4453015841705 -51 40258465\
    1;-671799604649 -51 402584650;12882297014159 -51 402584648;102682974567 -47 402584647;56283930\
    60439 -51 402584645;-17591541684757 -51 402584643;3475009127467 -48 402584642;2317595352083 -5\
    1 402584590;6341791039575 -50 402584581;7334761720379 -51 402584578;1817346559387 -51 13414958\
    3;26709180111693 -52 134149582;7423508431919 -51 134149518;-1204043213153 -51 134149486;205133\
    0835265 -50 134149295;-1673538683399 -49 134149294;-1352647486879 -49 134149292;-434543661453\
    7 -51 134149291;-6375646292047 -51 134149290;50158853543455 -52 134149285;-651092225659 -49 13\
    4149230;-149248432389 -50 134149226;2475979416611 -51 134149221;17766455073031 -51 134149199;5\
    383397651185 -50 134149198;6256555745219 -51 134149196;4453015841705 -51 134149195;-3733027398\
    71 -51 134149194;12882297014159 -51 134149192;102682974567 -47 134149191;788103410957 -49 1341\
    49189;-17591541684757 -51 134149187;3475009127467 -48 134149186;2317595352083 -51 134149134;63\
    41791039575 -50 134149125;7334761720379 -51 134149122"

theorem rowsMatch : ReplayPlan346350.merge 105
    (certificateNumeral% "8269854868466100586428764777394669131752695173619750642697")
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0158.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0159.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0158.checked.append
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0159.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0158.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0159.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0158.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0159.keysMatch).trans
    (ReplayPlan346350.keys EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0158.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0159.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0079

namespace EN.Certificate.ReplayResidualRows.Block346UpperMerge02Part0039



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0078.source ++
    EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0079.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1555950865351 -49 534642225;735504307148\
    3 -50 534642001;9426563202301 -51 534641999;7097453973327 -50 534641998;-2513819891367 -49 534\
    641994;31444087584951 -51 534641937;5999609659439 -50 534641934;20728686577881 -51 534641933;4\
    927055837511 -49 534641930;32520052557519 -51 534641929;-3567471164931 -51 534641928;-13500143\
    31045 -49 534641873;17549782768965 -51 534641871;-15341193895029 -51 534641866;20977370159135 \
    -51 534641864;8536492987641 -50 534641862;-108392657423 -48 534641746;79658955207 -50 53464174\
    5;-23831580313063 -51 534641743;-3650959684425 -49 534641738;-30123863003265 -51 534641736;-44\
    8322219789 -49 534641734;-954357833943 -47 534641682;-5913121006827 -51 534641681;-13997557094\
    943 -51 534641679;-3239116166981 -48 534641678;-2276832463729 -48 534641676;3243299123299 -50 \
    534641674;-8594645362697 -50 534641672;-7042741070023 -51 534641670;3071618932061 -51 46969387\
    4;-2621316164723 -50 469693873;-7237850457671 -51 469693871;301403605931 -47 469693870;-155595\
    0865351 -49 469693869;-5005532967293 -51 469693810;13712379406703 -51 469693806;-1710024979965\
    5 -51 469693805;1589034761633 -49 469693804;-5408319056579 -51 469693586;-14503674511109 -51 4\
    69693585;-15677084349685 -51 469693583;19035612109603 -51 469693582;4863478837311 -50 46969358\
    1;1011591328873 -49 469693580;2135408361977 -49 469693579;24175252811011 -51 469693578;2730599\
    317303 -50 469693577;1883508648173 -48 469693573;-2513819891367 -49 469693572;767907025651 -5\
    0 469693522;-7433163980489 -51 469693519;-14580385358379 -51 469693518;18134240610375 -51 4696\
    93517;1042784897347 -49 469693516;-135668187975 -46 469693515;-4792885109283 -51 469693514;-53\
    264382281 -47 469693513;-7525366756535 -51 469693512;23971793039153 -51 469693511;744832874689\
    7 -51 469693509;4237307572601 -51 469693508;865123185103 -48 469693507;-3567471164931 -51 4696\
    93506;-9750173987013 -51 469693457;-954357833943 -47 469693455;-612074007703 -46 469693453;151\
    5928494021 -49 469693451;-2054874287425 -49 469693444;-18889750363421 -51 469693442;6331682718\
    83 -46 469693440;-5005532967293 -51 436139378;3945485558151 -50 436139374;7518479729913 -51 43\
    6139372;2466396388265 -49 436139090;6630895622927 -50 436139086;24478237717021 -51 436139084;-\
    4741089606467 -50 436139082;3135962923939 -50 436139080;-7586529018067 -51 436139077;596644180\
    9235 -50 436139075;-8883032727629 -51 436139025;-23879090836041 -51 436139019;-6425670676801 -\
    49 436139010;1594199362487 -50 436139008;1817346559387 -51 402585039;26709180111693 -52 402585\
    038;3109732609383 -50 402584942;36294039850319 -52 402584940;2051330835265 -50 402584751;-1673\
    538683399 -49 402584750;-9756026562053 -51 402584747;-6375646292047 -51 402584746;501588535434\
    55 -52 402584741;17766455073031 -51 402584655;4081213199867 -50 402584654;14245101602421 -51 4\
    02584652;4453015841705 -51 402584651;-671799604649 -51 402584650;26164676520651 -51 402584648;\
    102682974567 -47 402584647;5628393060439 -51 402584645;152359208769 -44 402584643;347500912746\
    7 -48 402584642;2317595352083 -51 402584590;-3305500005161 -51 402584587;6341791039575 -50 402\
    584581;10549607531125 -51 402584578;23564133579815 -51 402584576;1817346559387 -51 134149583;2\
    6709180111693 -52 134149582;7423508431919 -51 134149518;36294039850319 -52 134149517;-12040432\
    13153 -51 134149486;2051330835265 -50 134149295;-1673538683399 -49 134149294;-1352647486879 -4\
    9 134149292;-4345436614537 -51 134149291;-6375646292047 -51 134149290;50158853543455 -52 13414\
    9285;-651092225659 -49 134149230;3994272928601 -50 134149229;-149248432389 -50 134149226;33205\
    94876623 -49 134149225;2475979416611 -51 134149221;37093520407189 -51 134149220;1776645507303\
    1 -51 134149199;5383397651185 -50 134149198;6256555745219 -51 134149196;4453015841705 -51 1341\
    49195;-373302739871 -51 134149194;12882297014159 -51 134149192;102682974567 -47 134149191;7881\
    03410957 -49 134149189;-17591541684757 -51 134149187;3475009127467 -48 134149186;231759535208\
    3 -51 134149134;-3305500005161 -51 134149132;6341791039575 -50 134149125;1607422905373 -50 134\
    149123;7334761720379 -51 134149122;23564133579815 -51 134149120"

theorem rowsMatch : ReplayPlan346350.merge 182
    (certificateNumeral% "207420376320744912165108784742057956855057374840236712909402702617651\
    0400010858932649")
    EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0078.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0079.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0078.checked.append
    EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0079.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0078.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0079.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0078.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0079.keysMatch).trans
    (ReplayPlan346350.keys EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0078.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0079.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block346UpperMerge02Part0039

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows320Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 320 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "16491941539947 -51 15411;-\
    11852431979083 -51 15413;1544810387771 -51 15414;-4876737796503 -50 15418;-1098525632417 -\
    50 15420;-2199475973155 -50 15419;619309328815 -49 15421;-445144694079 -47 15438;-42630369\
    82423 -50 15437;-7711519802723 -50 15439;-284874592523 -51 15440;-3374812201193 -51 15434;\
    -3540023048989 -51 15433;1580167960915 -51 15435;-111621248355 -47 15436;-1368274906993 -5\
    0 15441;-3053804996001 -51 15443;-1033709540935 -50 15442;-3774576639995 -50 15444"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-7711519802723 -50 534641937;-44514469407\
    9 -47 534641934;-6945906003931 -51 534641930;-3374812201193 -51 534641929;-3540023048989 -51 5\
    34641928;-1368274906993 -50 534641864;-7834027872513 -51 534641736;-3053804996001 -51 53464167\
    6;-1926679527775 -50 534641672;-284874592523 -51 469693522;-111621248355 -47 469693519;-771151\
    9802723 -50 469693517;-3774576639995 -50 469693516;1580167960915 -51 469693515;-445144694079 -\
    47 469693513;-3053804996001 -51 469693512;-3374812201193 -51 469693511;-4263036982423 -50 4696\
    93508;-1033709540935 -50 469693507;-3540023048989 -51 469693506;-1368274906993 -50 469693442;1\
    544810387771 -51 402584655;619309328815 -49 402584652;-11852431979083 -51 402584651;-109852563\
    2417 -50 402584648;-2199475973155 -50 402584643;16491941539947 -51 402584642;-4876737796503 -5\
    0 402584578;1544810387771 -51 134149199;619309328815 -49 134149196;-11852431979083 -51 1341491\
    95;-1098525632417 -50 134149192;-2199475973155 -50 134149187;16491941539947 -51 134149186;-487\
    6737796503 -50 134149122"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 320 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (320 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (320 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (320 : Fin 339)) 4503599627370496 true 320 19 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 320 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 320 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows320Count001

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows321Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 321 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "19163284526319 -52 15445;-\
    4642624982889 -50 15446;7983526275005 -51 15449;-4903994125337 -51 15450;4422087424755 -5\
    0 15450;1386985052989 -50 15451;4292089873369 -51 15462;244962697579 -46 15462;13641050978\
    775 -51 15463;3804088566157 -51 15464;2168113343057 -51 15459;4868885364559 -51 15459;-147\
    955379131 -49 15460;1536534794141 -49 15461;971705797141 -51 15465;-8022495403641 -51 1546\
    6;844541727249 -49 15466;-24933305651 -47 15467"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-24933305651 -47 15467;-46443\
    28494645 -51 15466;971705797141 -51 15465;3804088566157 -51 15464;13641050978775 -51 15463;121\
    30896195897 -51 15462;1536534794141 -49 15461;-147955379131 -49 15460;219906209613 -46 15459;1\
    386985052989 -50 15451;3940180724173 -51 15450;7983526275005 -51 15449;-4642624982889 -50 1544\
    6;19163284526319 -52 15445"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "13641050978775 -51 534642001;121308961958\
    97 -51 534641999;-147955379131 -49 534641994;219906209613 -46 534641930;971705797141 -51 53464\
    1871;-24933305651 -47 534641743;3804088566157 -51 534641738;-4644328494645 -51 534641679;15365\
    34794141 -49 534641674;3804088566157 -51 469693810;1536534794141 -49 469693807;13641050978775 \
    -51 469693805;-24933305651 -47 469693804;-147955379131 -49 469693803;12130896195897 -51 469693\
    579;-4644328494645 -51 469693516;219906209613 -46 469693515;971705797141 -51 469693451;-464262\
    4982889 -50 402584943;1386985052989 -50 402584940;19163284526319 -52 402584939;3940180724173 -\
    51 402584652;7983526275005 -51 402584587;-4642624982889 -50 134149487;1386985052989 -50 134149\
    484;19163284526319 -52 134149483;3940180724173 -51 134149227;7983526275005 -51 134149131"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 321 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (321 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (321 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (321 : Fin 339)) 4503599627370496 true 321 18 (by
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
    expand_routedSlice 321 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 321 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows321Count001

namespace EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0160



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows320Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows321Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "13641050978775 -51 534642001;121308961958\
    97 -51 534641999;-147955379131 -49 534641994;-7711519802723 -50 534641937;-445144694079 -47 53\
    4641934;91092703685 -51 534641930;-3374812201193 -51 534641929;-3540023048989 -51 534641928;97\
    1705797141 -51 534641871;-1368274906993 -50 534641864;-24933305651 -47 534641743;380408856615\
    7 -51 534641738;-7834027872513 -51 534641736;-4644328494645 -51 534641679;-3053804996001 -51 5\
    34641676;1536534794141 -49 534641674;-1926679527775 -50 534641672;3804088566157 -51 469693810;\
    1536534794141 -49 469693807;13641050978775 -51 469693805;-24933305651 -47 469693804;-147955379\
    131 -49 469693803;12130896195897 -51 469693579;-284874592523 -51 469693522;-111621248355 -47 4\
    69693519;-7711519802723 -50 469693517;-12193481774635 -51 469693516;8617166668531 -51 46969351\
    5;-445144694079 -47 469693513;-3053804996001 -51 469693512;-3374812201193 -51 469693511;-42630\
    36982423 -50 469693508;-1033709540935 -50 469693507;-3540023048989 -51 469693506;971705797141 \
    -51 469693451;-1368274906993 -50 469693442;-4642624982889 -50 402584943;1386985052989 -50 4025\
    84940;19163284526319 -52 402584939;1544810387771 -51 402584655;6417418039433 -51 402584652;-11\
    852431979083 -51 402584651;-1098525632417 -50 402584648;-2199475973155 -50 402584643;164919415\
    39947 -51 402584642;7983526275005 -51 402584587;-4876737796503 -50 402584578;-4642624982889 -5\
    0 134149487;1386985052989 -50 134149484;19163284526319 -52 134149483;3940180724173 -51 1341492\
    27;1544810387771 -51 134149199;619309328815 -49 134149196;-11852431979083 -51 134149195;-10985\
    25632417 -50 134149192;-2199475973155 -50 134149187;16491941539947 -51 134149186;798352627500\
    5 -51 134149131;-4876737796503 -50 134149122"

theorem rowsMatch : ReplayPlan346350.merge 63 20770872273050094445010271217977365
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows320Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows321Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource346UpperRows320Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows321Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows320Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows321Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource346UpperRows320Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows321Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows320Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows321Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0160

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows322Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 322 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "12512332124189 -50 15468;-7487\
    507082021 -51 15471;-4225915454535 -51 15472;928937797701 -51 15472;-5782072558613 -51 15473;-\
    4269650379357 -51 15483;12814057859 -48 15483;-3174873814423 -49 15484;-11089746626299 -51 154\
    85;-2077602613259 -51 15480;3696953874847 -49 15480;-19949369461983 -51 15481;369649490247 -5\
    1 15482;-11131433660023 -51 15486;8489398799395 -51 15487;-2516469606121 -50 15487;80355759444\
    3 -51 15488"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "803557594443 -51 15488;34\
    56459587153 -51 15487;-11131433660023 -51 15486;-11089746626299 -51 15485;-3174873814423 -\
    49 15484;-4167137916485 -51 15483;369649490247 -51 15482;-19949369461983 -51 15481;1271021\
    2886129 -51 15480;-5782072558613 -51 15473;-1648488828417 -50 15472;-7487507082021 -51 154\
    71;12512332124189 -50 15468"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-11131433660023 -51 534641874;-3174873814\
    423 -49 534641873;-4167137916485 -51 534641871;-19949369461983 -51 534641866;12710212886129 -5\
    1 534641864;803557594443 -51 534641746;-11089746626299 -51 534641734;3456459587153 -51 5346416\
    82;369649490247 -51 534641670;-11089746626299 -51 469694002;369649490247 -51 469693937;-317487\
    3814423 -49 469693873;803557594443 -51 469693810;-19949369461983 -51 469693809;-4167137916485 \
    -51 469693585;3456459587153 -51 469693522;12710212886129 -51 469693521;-11131433660023 -51 469\
    693457;12512332124189 -50 402585072;-5782072558613 -51 402584946;-1648488828417 -50 402584658;\
    -7487507082021 -51 402584591;12512332124189 -50 134149616;-5782072558613 -51 134149520;-164848\
    8828417 -50 134149232;-7487507082021 -51 134149135"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 322 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (322 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (322 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (322 : Fin 339)) 4503599627370496 true 322 17 (by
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
    expand_routedSlice 322 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 322 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows322Count001

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows323Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 323 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "44607997731747 -52 15532;-1000\
    2754252683 -51 15533;115140482877 -50 15533;10881500278103 -51 15534;-7103057797931 -51 15541;\
    2051860508317 -51 15541;16702990342819 -51 15542;-4484194897211 -50 15543;3673729811073 -50 15\
    538;14121380455705 -51 15538;356488653019 -50 15539;-430310649133 -47 15540;-1003036764753 -5\
    0 15544;-2162560501457 -51 15545;-380502001127 -49 15545;-3201858997013 -49 15546"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-3201858997013 -49 15546;-368\
    4568505965 -51 15545;-1003036764753 -50 15544;-4484194897211 -50 15543;16702990342819 -51 1554\
    2;-2525598644807 -50 15541;-430310649133 -47 15540;356488653019 -50 15539;21468840077851 -51 1\
    5538;10881500278103 -51 15534;-9772473286929 -51 15533;44607997731747 -52 15532"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "16702990342819 -51 534641873;35648865\
    3019 -50 534641871;-2525598644807 -50 534641866;21468840077851 -51 534641864;-100303676475\
    3 -50 534641862;-4484194897211 -50 534641746;-3201858997013 -49 534641734;-430310649133 -4\
    7 534641682;-3684568505965 -51 534641670;-4484194897211 -50 469693457;-430310649133 -47 46\
    9693455;16702990342819 -51 469693453;-6047229341007 -50 469693451;-2525598644807 -50 46969\
    3444;8892135785943 -50 469693442;-1003036764753 -50 469693440;10881500278103 -51 402584587\
    \x3b-9772473286929 -51 402584578;44607997731747 -52 402584576;10881500278103 -51 134149132\
    \x3b-9772473286929 -51 134149123;44607997731747 -52 134149120"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 323 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (323 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (323 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (323 : Fin 339)) 4503599627370496 true 323 16 (by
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
    expand_routedSlice 323 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 323 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows323Count001

namespace EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0161



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows322Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows323Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-11131433660023 -51 534641874;40034950851\
    27 -51 534641873;-3454160610447 -51 534641871;-25000566751597 -51 534641866;8544763240995 -49 \
    534641864;-1003036764753 -50 534641862;-8164832199979 -51 534641746;-23897182614351 -51 534641\
    734;-3428510798975 -51 534641682;-1657459507859 -50 534641670;-11089746626299 -51 469694002;36\
    9649490247 -51 469693937;-3174873814423 -49 469693873;803557594443 -51 469693810;-199493694619\
    83 -51 469693809;-4167137916485 -51 469693585;3456459587153 -51 469693522;12710212886129 -51 4\
    69693521;-20099823454445 -51 469693457;-430310649133 -47 469693455;16702990342819 -51 46969345\
    3;-6047229341007 -50 469693451;-2525598644807 -50 469693444;8892135785943 -50 469693442;-10030\
    36764753 -50 469693440;12512332124189 -50 402585072;-5782072558613 -51 402584946;-164848882841\
    7 -50 402584658;-7487507082021 -51 402584591;10881500278103 -51 402584587;-9772473286929 -51 4\
    02584578;44607997731747 -52 402584576;12512332124189 -50 134149616;-5782072558613 -51 13414952\
    0;-1648488828417 -50 134149232;-7487507082021 -51 134149135;10881500278103 -51 134149132;-9772\
    473286929 -51 134149123;44607997731747 -52 134149120"

theorem rowsMatch : ReplayPlan346350.merge 48 6053213244968576680
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows322Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows323Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource346UpperRows322Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows323Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows322Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows323Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource346UpperRows322Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows323Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows322Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows323Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0161

namespace EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0080



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0160.source ++
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0161.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "13641050978775 -51 534642001;12130896\
    195897 -51 534641999;-147955379131 -49 534641994;-7711519802723 -50 534641937;-44514469407\
    9 -47 534641934;91092703685 -51 534641930;-3374812201193 -51 534641929;-3540023048989 -51 \
    534641928;-11131433660023 -51 534641874;4003495085127 -51 534641873;-1241227406653 -50 534\
    641871;-25000566751597 -51 534641866;15721251574997 -50 534641864;-1003036764753 -50 53464\
    1862;-8164832199979 -51 534641746;-24933305651 -47 534641743;3804088566157 -51 534641738;-\
    7834027872513 -51 534641736;-23897182614351 -51 534641734;-3428510798975 -51 534641682;-46\
    44328494645 -51 534641679;-3053804996001 -51 534641676;1536534794141 -49 534641674;-192667\
    9527775 -50 534641672;-1657459507859 -50 534641670;-11089746626299 -51 469694002;369649490\
    247 -51 469693937;-3174873814423 -49 469693873;575955770075 -48 469693810;-19949369461983 \
    -51 469693809;1536534794141 -49 469693807;13641050978775 -51 469693805;-24933305651 -47 46\
    9693804;-147955379131 -49 469693803;-4167137916485 -51 469693585;12130896195897 -51 469693\
    579;1585792497315 -50 469693522;12710212886129 -51 469693521;-111621248355 -47 469693519;-\
    7711519802723 -50 469693517;-12193481774635 -51 469693516;8617166668531 -51 469693515;-445\
    144694079 -47 469693513;-3053804996001 -51 469693512;-3374812201193 -51 469693511;-4263036\
    982423 -50 469693508;-1033709540935 -50 469693507;-3540023048989 -51 469693506;-2009982345\
    4445 -51 469693457;-430310649133 -47 469693455;16702990342819 -51 469693453;-1112275288487\
    3 -51 469693451;-2525598644807 -50 469693444;3761930439475 -49 469693442;-1003036764753 -5\
    0 469693440;12512332124189 -50 402585072;-5782072558613 -51 402584946;-4642624982889 -50 4\
    02584943;1386985052989 -50 402584940;19163284526319 -52 402584939;-1648488828417 -50 40258\
    4658;1544810387771 -51 402584655;6417418039433 -51 402584652;-11852431979083 -51 402584651\
    \x3b-1098525632417 -50 402584648;-2199475973155 -50 402584643;16491941539947 -51 402584642\
    \x3b-7487507082021 -51 402584591;4716256638277 -49 402584587;-19525948879935 -51 402584578\
    \x3b44607997731747 -52 402584576;12512332124189 -50 134149616;-5782072558613 -51 134149520\
    \x3b-4642624982889 -50 134149487;1386985052989 -50 134149484;19163284526319 -52 134149483;\
    -1648488828417 -50 134149232;3940180724173 -51 134149227;1544810387771 -51 134149199;61930\
    9328815 -49 134149196;-11852431979083 -51 134149195;-1098525632417 -50 134149192;-21994759\
    73155 -50 134149187;16491941539947 -51 134149186;-7487507082021 -51 134149135;108815002781\
    03 -51 134149132;7983526275005 -51 134149131;-9772473286929 -51 134149123;-4876737796503 -\
    50 134149122;44607997731747 -52 134149120"

theorem rowsMatch : ReplayPlan346350.merge 98 25815970660966470311098630614056780649378850701377536
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0160.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0161.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0160.checked.append
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0161.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0160.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0161.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0160.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0161.keysMatch).trans
    (ReplayPlan346350.keys EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0160.rows
      EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0161.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block346UpperMerge01Part0080

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows324Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 324 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "7990647765651 -50 15547;-40973\
    64235751 -50 15548;-104031769865 -45 15549;1658781658517 -49 15557;7571407751231 -51 15558;-12\
    62221037883 -51 15559;-3081264518137 -50 15560;-3756499220873 -50 15553;-1930265486573 -50 155\
    54;-8892516260091 -51 15555;-778510509991 -49 15556;1742311396589 -50 15561;-9076584128361 -5\
    1 15562;922987742903 -49 15563;876465483427 -51 15564"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1262221037883 -51 534641937;-33027712721\
    5 -49 534641934;-1930265486573 -50 534641933;1658781658517 -49 534641930;-3756499220873 -50 53\
    4641929;1742311396589 -50 534641864;-5286063552847 -51 534641736;9029827057 -45 534641676;-907\
    6584128361 -51 534641672;-3081264518137 -50 469693585;-778510509991 -49 469693583;-12622210378\
    83 -51 469693582;-8892516260091 -51 469693580;876465483427 -51 469693579;7571407751231 -51 469\
    693578;1658781658517 -49 469693573;-1930265486573 -50 469693514;922987742903 -49 469693513;-37\
    56499220873 -50 469693509;-9076584128361 -51 469693508;1742311396589 -50 469693444;-1040317698\
    65 -45 402584652;-4097364235751 -50 402584648;7990647765651 -50 402584643;-104031769865 -45 13\
    4149229;-4097364235751 -50 134149225;7990647765651 -50 134149220"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 324 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (324 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (324 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (324 : Fin 339)) 4503599627370496 true 324 15 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 324 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 324 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows324Count001

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows325Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 325 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "31011275128569 -52 15547;-\
    1054853762765 -50 15549;4796514136289 -51 15558;533774825639 -48 15557;1784275478193 -50 1\
    5559;8539166099699 -51 15560;-5578795629177 -51 15554;3789539993143 -51 15553;-68553493747\
    17 -50 15555;5962710838601 -51 15556;-1464070126945 -50 15561;12421669333187 -51 15563;155\
    0202358339 -50 15562;1660379068171 -50 15564"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1784275478193 -50 534641937;-891418461314\
    5 -51 534641934;-5578795629177 -51 534641933;533774825639 -48 534641930;3789539993143 -51 5346\
    41929;-1464070126945 -50 534641864;11859924236041 -51 534641736;4596095042947 -49 534641676;15\
    50202358339 -50 534641672;8539166099699 -51 469693585;5962710838601 -51 469693583;178427547819\
    3 -50 469693582;-6855349374717 -50 469693580;1660379068171 -50 469693579;4796514136289 -51 469\
    693578;533774825639 -48 469693573;-5578795629177 -51 469693514;12421669333187 -51 469693513;37\
    89539993143 -51 469693509;1550202358339 -50 469693508;-1464070126945 -50 469693444;-1054853762\
    765 -50 402584652;31011275128569 -52 402584643;-1054853762765 -50 134149229;31011275128569 -5\
    2 134149220"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 325 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (325 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (325 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (325 : Fin 339)) 4503599627370496 true 325 14 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 325 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 325 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows325Count001

namespace EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0162



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows324Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows325Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2306329918503 -51 534641937;-102352931220\
    05 -51 534641934;-9439326602323 -51 534641933;2726331309795 -49 534641930;-3723458448603 -51 5\
    34641929;69560317411 -48 534641864;3286930341597 -50 534641736;4740572275859 -49 534641676;-59\
    76179411683 -51 534641672;2376637063425 -51 469693585;2848668798637 -51 469693583;230632991850\
    3 -51 469693582;-22603215009525 -51 469693580;4197223619769 -51 469693579;386497558985 -46 469\
    693578;2726331309795 -49 469693573;-9439326602323 -51 469693514;16113620304799 -51 469693513;-\
    3723458448603 -51 469693509;-5976179411683 -51 469693508;69560317411 -48 469693444;-4383870398\
    445 -50 402584652;-4097364235751 -50 402584648;62973866191173 -52 402584643;-4383870398445 -5\
    0 134149229;-4097364235751 -50 134149225;62973866191173 -52 134149220"

theorem rowsMatch : ReplayPlan346350.merge 52 9722614820547242
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows324Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows325Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource346UpperRows324Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows325Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows324Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows325Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource346UpperRows324Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows325Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows324Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows325Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0162

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows326Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 326 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "18806929319029 -51 15565;-5681\
    9423041 -50 15570;4535930185 -40 15570;4230775943861 -51 15571;8204851001091 -51 15572;3598348\
    594767 -49 15567;13989877056271 -51 15567;8918807738005 -50 15568;-599811646041 -49 15569;-255\
    6306467615 -49 15573;-545495975803 -47 15574;2900083065777 -51 15574;-9252005968763 -51 15575"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-9252005968763 -51 15575;-582\
    7852547071 -51 15574;-2556306467615 -49 15573;8204851001091 -51 15572;4230775943861 -51 15571;\
    4587973086399 -50 15570;-599811646041 -49 15569;8918807738005 -50 15568;28383271435339 -51 155\
    67;18806929319029 -51 15565"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "4230775943861 -51 534642001;458797308639\
    9 -50 534641999;8918807738005 -50 534641998;28383271435339 -51 534641934;-2556306467615 -49 53\
    4641871;-9252005968763 -51 534641743;8204851001091 -51 534641738;-5827852547071 -51 534641679;\
    -599811646041 -49 534641678;8204851001091 -51 469693873;-599811646041 -49 469693871;4230775943\
    861 -51 469693870;8918807738005 -50 469693806;-9252005968763 -51 469693805;4587973086399 -50 4\
    69693582;28383271435339 -51 469693518;-5827852547071 -51 469693517;-2556306467615 -49 46969345\
    3;18806929319029 -51 402584940;18806929319029 -51 134149517"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 326 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (326 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (326 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (326 : Fin 339)) 4503599627370496 true 326 13 (by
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
    expand_routedSlice 326 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 326 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows326Count001

namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows327Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 327 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "32064398937075 -52 15576;44177\
    38612579 -50 15577;-70259806451 -50 15578;1519998835253 -48 15579;-2026967687665 -50 15580;341\
    3076166117 -50 15581;26380889937 -49 15582;-883442557257 -51 15583;1304468637019 -51 15584;-30\
    87398886637 -51 15585;-3897230456935 -51 15586;4999492849033 -50 15587"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1304468637019 -51 534773138;26380889937 -\
    49 534773137;3413076166117 -50 534773136;-2026967687665 -50 534773135;-70259806451 -50 5347731\
    34;4417738612579 -50 534773133;32064398937075 -52 534773132;4999492849033 -50 534772908;-38972\
    30456935 -51 534772845;-3087398886637 -51 534772844;-883442557257 -51 534772783;1519998835253 \
    -48 534772780;1304468637019 -51 534771826;4999492849033 -50 534771822;-3897230456935 -51 53477\
    1821;-3087398886637 -51 534771820;26380889937 -49 534771818;3413076166117 -50 534771817;-20269\
    67687665 -50 534771816;-70259806451 -50 534771813;4417738612579 -50 534771812;32064398937075 -\
    52 534771811;-883442557257 -51 534771752;1519998835253 -48 534771747"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 327 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (327 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (327 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (327 : Fin 339)) 4503599627370496 true 327 12 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 327 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 327 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows327Count001

namespace EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0163



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows326Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows327Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1304468637019 -51 534773138;26380889937 -\
    49 534773137;3413076166117 -50 534773136;-2026967687665 -50 534773135;-70259806451 -50 5347731\
    34;4417738612579 -50 534773133;32064398937075 -52 534773132;4999492849033 -50 534772908;-38972\
    30456935 -51 534772845;-3087398886637 -51 534772844;-883442557257 -51 534772783;1519998835253 \
    -48 534772780;1304468637019 -51 534771826;4999492849033 -50 534771822;-3897230456935 -51 53477\
    1821;-3087398886637 -51 534771820;26380889937 -49 534771818;3413076166117 -50 534771817;-20269\
    67687665 -50 534771816;-70259806451 -50 534771813;4417738612579 -50 534771812;32064398937075 -\
    52 534771811;-883442557257 -51 534771752;1519998835253 -48 534771747;4230775943861 -51 5346420\
    01;4587973086399 -50 534641999;8918807738005 -50 534641998;28383271435339 -51 534641934;-25563\
    06467615 -49 534641871;-9252005968763 -51 534641743;8204851001091 -51 534641738;-582785254707\
    1 -51 534641679;-599811646041 -49 534641678;8204851001091 -51 469693873;-599811646041 -49 4696\
    93871;4230775943861 -51 469693870;8918807738005 -50 469693806;-9252005968763 -51 469693805;458\
    7973086399 -50 469693582;28383271435339 -51 469693518;-5827852547071 -51 469693517;-2556306467\
    615 -49 469693453;18806929319029 -51 402584940;18806929319029 -51 134149517"

theorem rowsMatch : ReplayPlan346350.merge 44 93824992236885
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows326Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows327Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource346UpperRows326Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows327Count001.checked).trans
    (ReplayPlan346350.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows326Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows327Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource346UpperRows326Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource346UpperRows327Count001.keysMatch).trans
    (ReplayPlan346350.keys
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows326Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource346UpperRows327Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block346UpperMerge00Part0163
