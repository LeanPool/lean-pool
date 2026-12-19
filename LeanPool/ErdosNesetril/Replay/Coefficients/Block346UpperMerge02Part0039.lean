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
public import LeanPool.ErdosNesetril.Replay.StreamRow
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.ZipColumns

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Block346UpperMerge02Part0039 -/
section
section
section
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
  checked_eq

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  checked_rfl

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
end

section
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
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  checked_rfl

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
end

section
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
  checked_eq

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
end

section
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
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  checked_rfl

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
end

section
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
  checked_eq

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  checked_rfl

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
end

section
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
  checked_eq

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
end

section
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
  checked_eq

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
end

section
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
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  checked_rfl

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
end

section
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
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  checked_rfl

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
end

section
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
  checked_eq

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
end

section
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
  checked_eq

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  checked_rfl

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
end

section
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
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  checked_rfl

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
end

section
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
  checked_eq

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
end

section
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
  checked_eq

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
end

section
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
  checked_eq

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
end
end

section
section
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
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  checked_rfl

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
end

section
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
  checked_eq

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  checked_rfl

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
end

section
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
  checked_eq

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
end

section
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
  checked_eq

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  checked_rfl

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
end

section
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
  checked_eq

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  checked_rfl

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
end

section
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
  checked_eq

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
end

section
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
  checked_eq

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
end

section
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
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  checked_rfl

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
end

section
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
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  checked_rfl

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
end

section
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
  checked_eq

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
end

section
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
  checked_eq

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  checked_rfl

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
end

section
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
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  checked_rfl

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
end

section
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
  checked_eq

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
end

section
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
  checked_eq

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
end

section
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
  checked_eq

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
end
end

section
section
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
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  checked_rfl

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
end

section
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
  checked_eq

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  checked_rfl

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
end

section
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
  checked_eq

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
end

section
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
  checked_eq

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  checked_rfl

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
end

section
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
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  checked_rfl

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
end

section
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
  checked_eq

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
end

section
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
  checked_eq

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
end

section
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
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  checked_rfl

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
end

section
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
  checked_eq

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  checked_rfl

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
end

section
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
  checked_eq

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
end

section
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
  checked_eq

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  checked_rfl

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
end

section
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
  checked_eq

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  checked_rfl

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
end

section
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
  checked_eq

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
end

section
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
  checked_eq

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
end

section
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
  checked_eq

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
end
end
end

/- ENReplay.Coefficients.BlockSource346UpperRows008Count001 -/
section
/- ENReplay.Coefficients.BlockSource346UpperRows008Count001 -/
section
section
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
  checked_eq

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
  checked_eq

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
  checked_eq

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
  checked_eq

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
  checked_eq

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
  checked_eq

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
  checked_rfl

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
end

section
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
  checked_eq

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
  checked_eq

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
  checked_eq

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
  checked_eq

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
  checked_eq

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "1201682402635 -51 986;21745313785\
    51 -49 987;-1988224356295 -50 989;17416862597365 -51 988;3836221393413 -51 990;-208024385743 -\
    46 991;2682418472431 -50 992;10542832421143 -51 994;926289224181 -50 993;6641845327137 -51 995"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (9 : Fin 339) 329 10 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (9 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (9 : Fin 339)) 4503599627370496 true 329 10 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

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
  checked_rfl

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
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows010Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 10 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "61018797738727 -52 996;-54264\
    9333387 -48 998;-10219824834359 -51 999;-4575711197157 -49 1000;-6636663941639 -51 1003;12\
    539862144723 -51 1004;-4538512934001 -50 1001;41509758398041 -51 1002;-41730490879 -46 100\
    5;-3419030641433 -51 1006;1087453425105 -49 1007;2927889461051 -50 1008;-13767913916863 -5\
    1 1011;5504381744883 -49 1012;-12505838443433 -51 1009;4045861167359 -50 1010;172379304926\
    9 -49 1013;-7236674116461 -51 1014;-782086482483 -51 688;3572124083317 -49 1016;1120562139\
    0331 -51 686;-838018229473 -51 1015;-369670284131 -46 1017;-6445559600455 -51 1018;-294925\
    0958695 -49 1019;-4788704683593 -50 1020;-5270226698117 -51 1021;2108874442347 -50 1023;-2\
    8472363917173 -51 1022;26130303146593 -50 1024;11621804322893 -50 1025;-16771505073307 -5\
    0 1027;-20912955904549 -51 1026;-2574214088441 -49 1028;-18807412512485 -51 1029;201186291\
    8329 -50 1030;-1100299646433 -50 1076;-10183878607337 -50 1077;-16649266752905 -51 1074;-7\
    725345202801 -51 1075;17568562332761 -51 1078;4270188051793 -51 1079;1387610269829 -50 108\
    2;-12755249772837 -50 1083;203444172315 -47 1080;1368529410865 -50 1081;934319049263 -48 1\
    084;435732802631 -49 1085;9010125364697 -51 1086;-2500397116715 -51 1087;2531129687573 -5\
    0 1088;972146655989 -51 1090;3396877290639 -50 1089;25942656374883 -51 1091;-667160254670\
    7 -51 1092;-17182288939975 -51 1094;-5346835271109 -51 1093;-8096592409169 -50 1095;-74368\
    8235569 -46 1096;-6531655132267 -51 1097;5632560411625 -51 1099;15049727125987 -51 1098;-4\
    116888469517 -51 1100;-1601882198973 -51 1102"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (10 : Fin 339) 10 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (10 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (10 : Fin 339)) 4503599627370496 true 10 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-4675458132935 -51 1101;-47895562\
    06067 -51 1103;-1599248351969 -51 1104;-1763935515071 -51 1105;2597206083689 -50 1106;85288473\
    24337 -50 1108;13229885527351 -51 1107;-143491943963 -51 1109;3588998529793 -50 1110;-49827602\
    20685 -51 1112;-10256575711119 -51 1111;2961375979245 -50 1113;-3897260513805 -51 1114;3309309\
    6173379 -51 1115;750475011921 -48 1116;-3709663324667 -50 1033;5180500279789 -51 1034;10468597\
    451865 -51 1031;-7228381579303 -51 1032;-906482552921 -51 1035;-7645433134993 -51 1036;1242989\
    5327761 -51 1039;-14090615767755 -51 1040;9113895269867 -51 1037;291333265121 -51 1038;-411947\
    1607809 -50 1041;5753852961055 -50 1042;-158126514223 -48 1043;3390265245695 -49 1044;19546822\
    106981 -51 1045;4933378183 -49 1047;-103859094177 -49 1046;3155180092567 -50 1048;81978634281\
    7 -51 1049;-495678117729 -47 1051;-10738956128717 -51 1050;7205293486939 -51 1052;351782782035\
    9 -51 1053;3345313966241 -49 1054;900728742727 -46 1056;-2448471806271 -51 1055;-475270293841\
    5 -51 1057;-13394208423801 -51 1059;2935812108171 -51 1058;-1887598909185 -51 1060;-6734019402\
    565 -51 1061;6082740163947 -51 1062;1862525948613 -50 1063;18246181452671 -51 1065;17877331572\
    295 -51 1064;-957956134495 -50 1066;12168760334909 -51 1067;-4553545997013 -50 1069;2896964163\
    351 -50 1068;-558171792307 -49 1070;5328595346187 -51 1071;6923713676963 -51 1072;111023861782\
    13 -51 1073;-19708426832333 -51 1118;-4580288955771 -51 1117;8406729090715 -50 1119;-511665126\
    1895 -50 1121;-5154222380177 -50 1120;-2798918404839 -50 1122"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (10 : Fin 339) 74 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (10 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (10 : Fin 339)) 4503599627370496 true 74 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-16823071590291 -51 1123;-1923075\
    6834303 -51 1125;-3161676110307 -50 1124;-239408843633 -49 1127;15386259105659 -51 1126;-90067\
    78135091 -51 1128;-177908589815 -48 1129;106734528429 -48 1131;835410760061 -51 1130;-26711874\
    27167 -50 1132;77472786435 -45 1133;3185146322319 -49 1135;-445360203027 -49 1134;173765075149\
    27 -51 1137;-3392012801085 -51 1136;-9233330696953 -50 1138;-11163407683159 -51 1140;-21382221\
    618819 -51 1139;2973392892565 -51 1141;4666004447199 -50 1142;2429575881417 -50 1143;-15028647\
    162075 -51 1145;-11584218724843 -50 1144;3427094067057 -50 1147;-8825846652059 -51 1146;-85361\
    3990963 -49 1148;4540920609097 -51 1149;-11136690357601 -51 1151;5378375444255 -51 1150;-90487\
    70354221 -51 1152;-1149257413709 -50 1153;9407984708701 -51 1154;-2094980279921 -51 1156;26149\
    60205077 -51 1155;-2185823158711 -50 1159;-684952756747 -47 1160;18000940311531 -51 1157;13874\
    454935387 -50 1158;996582056465 -50 1161;-7159186310987 -50 1162;3049526535307 -49 1165;-37418\
    434534049 -51 1166;-3694162289671 -49 1163;-5606027307231 -51 1164;12474319159863 -51 1167;153\
    739842721 -46 1168;2352760472373 -51 1169;2223075408335 -51 1170;1020877059215 -47 1171;-87757\
    10383477 -51 1173;-2441624557489 -49 1172;1430181384385 -50 1174;1170006755421 -51 1175;394476\
    915743 -47 1177;-5656190935725 -51 1176;2125561227617 -49 1178;-5626493390051 -51 1179;7497384\
    024119 -51 1180;-778953577269 -50 1182;559245307907 -50 1181;-9174390450657 -50 1183;905374692\
    8231 -50 1185;-1055957164211 -51 1184;-8824426856071 -51 1186"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (10 : Fin 339) 138 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (10 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (10 : Fin 339)) 4503599627370496 true 138 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-6093352132269 -50 1187;-34490510\
    95117 -51 1188;665182849533 -49 1189;8755527364013 -50 1191;-1537761420533 -48 1190;-918923817\
    7033 -51 1192;13260953772869 -51 1193;-11044221471159 -51 1195;15823950007129 -51 1194;7086723\
    678325 -50 1196;-5447889258105 -50 1197;670108506297 -47 1198;7222652519291 -51 1199;-29052336\
    08079 -51 1241;-19612908673057 -51 1240;14623409164331 -51 1242;-2644410998137 -48 1244;-62384\
    89928553 -51 1243;-2181164920535 -51 1245;-2250270487467 -49 1246;-7536411514903 -50 1247;-337\
    7968450729 -50 1248;-208684049945 -51 1250;-12730044171199 -50 1249;615934058479 -50 1251;9358\
    68015409 -48 1252;-12163928758699 -51 1254;460161003149 -51 1253;5070149840529 -50 1255;831040\
    4170559 -51 1256;-842709918151 -50 1257;20075161621095 -51 1258;-7824978625459 -51 1260;-24199\
    74057897 -49 1259;-10441589967451 -50 1261;-3593630010855 -50 1263;-2128564138805 -51 1262;-13\
    27617587849 -49 1264;9090145959643 -51 1265;1882040127183 -49 1266;-19620361761795 -51 1267;83\
    45781607513 -51 1268;1445570275983 -51 1270;10350196274043 -51 1269;10607300018183 -51 1271;79\
    41183566339 -50 1272;-7242782422851 -51 1274;1553717650813 -48 1273;3709773479187 -50 1275;-11\
    57135805721 -49 1276;-1266393716731 -51 1277;-1071284287221 -49 1278;5279159926381 -50 1279;24\
    94696719525 -51 1201;10319962838417 -51 1200;11861977018829 -50 1202;-7395706080415 -51 1204;-\
    2865709241929 -49 1203;-511185958829 -51 1205;396189596087 -51 1206;-3393690538157 -51 1207;-1\
    9719970211767 -51 1208;-16484466527261 -51 1210;8576324671761 -51 1209"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (10 : Fin 339) 202 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (10 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (10 : Fin 339)) 4503599627370496 true 202 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-1512030541157 -49 1211;-19129427\
    98943 -49 1212;-3609048268327 -51 1214;-2325756625211 -51 1213;-23131230123 -47 1215;-69499454\
    1413 -51 1216;-3736540846585 -51 1217;-3327667932739 -49 1218;1235327220337 -50 1220;318408065\
    7437 -50 1219;5137854036197 -51 1221;7028035978471 -51 1223;-1611843559 -39 1222;-108833681236\
    17 -51 1224;-2350210926301 -51 1225;-1515005672529 -50 1226;-6952144977589 -51 1227;2641324681\
    611 -51 1228;-1127232099329 -50 1230;12221196436679 -51 1229;-4944663978349 -51 1231;399645838\
    3455 -51 1232;2028868602519 -49 1234;-10045136638285 -50 1233;1242236847115 -51 1235;-36452134\
    25883 -50 1236;-5319347762409 -50 1237;2009656434791 -48 1238;-21973153974691 -51 1239;-173057\
    6178401 -50 1281;16894045530033 -50 1280;20936499618197 -51 1282;-8045707694505 -51 1284;-5472\
    722200599 -51 1283;-11049065730733 -51 1285;1174025011623 -50 1286;-1494486858213 -51 1288;-12\
    981236462071 -51 1287;5478226225583 -51 1289;4477256690551 -50 1291;13327509585863 -51 1290;87\
    92356812489 -51 1292;1929242633075 -48 1293;-5091965394189 -51 1295;16485267053245 -51 1294;52\
    99047757383 -51 1296;21785869213177 -51 1297;-20256100080781 -51 1299;-68866430089 -44 1298;-1\
    719815572371 -48 1300;-6712592109389 -51 1302;4409925896361 -50 1301;-4593816306029 -51 1303;-\
    10813987393005 -51 1305;-12728392830611 -51 1304;7709260166983 -51 1306;-18327113083337 -51 13\
    07;1229384389511 -49 1308;-10662513912607 -51 1310;2389579085943 -51 1309;-346233652715 -50 13\
    11;2529992666507 -50 1313;-12167727128115 -51 1312;1416611304947 -48 1314"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (10 : Fin 339) 266 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (10 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (10 : Fin 339)) 4503599627370496 true 266 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "-5582872187629 -51 1315;-11553487\
    36257 -51 1317;-8273000024483 -51 1316;14843550065371 -51 1318;3692418409507 -51 1319;-1223620\
    512541 -50 1320;-1749341016077 -49 1322;-3251737162761 -50 1321;-1730887886475 -49 1323"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (10 : Fin 339) 330 9 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (10 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (10 : Fin 339)) 4503599627370496 true 330 9 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1223620512541 -50 50265327;148435500\
    65371 -51 50265325;-1155348736257 -51 50265324;-8273000024483 -51 50265323;1416611304947 -\
    48 50265321;2529992666507 -50 50265320;-12167727128115 -51 50265319;-1730887886475 -49 502\
    65223;-1749341016077 -49 50265160;-3251737162761 -50 50265159;3692418409507 -51 50265127;-\
    5582872187629 -51 50265095;1229384389511 -49 50264303;7709260166983 -51 50264301;-10813987\
    393005 -51 50264300;-12728392830611 -51 50264299;-4593816306029 -51 50264297;-671259210938\
    9 -51 50264296;4409925896361 -50 50264295;-346233652715 -50 50264199;-10662513912607 -51 5\
    0264136;2389579085943 -51 50264135;-18327113083337 -51 50264103;21785869213177 -51 5026311\
    9;5299047757383 -51 50263117;-5091965394189 -51 50263116;16485267053245 -51 50263115;-1719\
    815572371 -48 50263113;-20256100080781 -51 50263112;-68866430089 -44 50263111;879235681248\
    9 -51 50263108;4477256690551 -50 50263107;13327509585863 -51 50263106;1929242633075 -48 50\
    263042;1174025011623 -50 50262095;-11049065730733 -51 50262093;-8045707694505 -51 50262092\
    \x3b-5472722200599 -51 50262091;5478226225583 -51 50262089;-1494486858213 -51 50262088;-12\
    981236462071 -51 50262087;20936499618197 -51 50262084;-1730576178401 -50 50262083;16894045\
    530033 -50 50262082;-1266393716731 -51 50066543;3709773479187 -50 50066541;1553717650813 -\
    48 50066540;-7242782422851 -51 50066539;5279159926381 -50 50066537;-1071284287221 -49 5006\
    6535;-1157135805721 -49 50066534;10607300018183 -51 50066532;10350196274043 -51 50066531;-\
    5319347762409 -50 50066511;1242236847115 -51 50066509;2028868602519 -49 50066508;-10045136\
    638285 -50 50066507;-21973153974691 -51 50066505;2009656434791 -48 50066503;-364521342588\
    3 -50 50066502;-4944663978349 -51 50066500;-808893922675 -51 50066499;12221196436679 -51 5\
    0066498;7941183566339 -50 50066435;3996458383455 -51 50066434;1882040127183 -49 50065519;-\
    1327617587849 -49 50065517;-2128564138805 -51 50065516;-3593630010855 -50 50065515;8345781\
    607513 -51 50065513;-19620361761795 -51 50065511;9090145959643 -51 50065510;-1044158996745\
    1 -50 50065508;-2419974057897 -49 50065507;-1515005672529 -50 50065487;-10883368123617 -5\
    1 50065485;7028035978471 -51 50065484;-1611843559 -39 50065483;2641324681611 -51 50065481;\
    -6952144977589 -51 50065479;-2350210926301 -51 50065478;5137854036197 -51 50065476;-535432\
    4184785 -51 50065475;3184080657437 -50 50065474;8310404170559 -51 50001007;5070149840529 -\
    50 50001005;460161003149 -51 50001004;-12163928758699 -51 50001003;20075161621095 -51 5000\
    1001;-842709918151 -50 50000999;615934058479 -50 50000996;-12730044171199 -50 50000995;-69\
    4994541413 -51 50000975;-23131230123 -47 50000973;-3609048268327 -51 50000972;-23257566252\
    11 -51 50000971;-3327667932739 -49 50000969;-3736540846585 -51 50000967;-1512030541157 -4\
    9 50000964;-8346575288603 -50 50000963;8576324671761 -51 50000962;935868015409 -48 5000089\
    9;-1912942798943 -49 50000898;-2250270487467 -49 49999983;-2181164920535 -51 49999981;-623\
    8489928553 -51 49999980;-2644410998137 -48 49999979;-3377968450729 -50 49999977;-753641151\
    4903 -50 49999975;14623409164331 -51 49999972;-19612908673057 -51 49999971;396189596087 -5\
    1 49999951;-511185958829 -51 49999949;-7395706080415 -51 49999948;-2865709241929 -49 49999\
    947;-19719970211767 -51 49999945;-3393690538157 -51 49999943;11861977018829 -50 49999940;-\
    205268444277 -50 49999939;10319962838417 -51 49999938;670108506297 -47 49935439;7086723678\
    325 -50 49935437;-11044221471159 -51 49935436;15823950007129 -51 49935435;7222652519291 -5\
    1 49935433;-5447889258105 -50 49935430;-9189238177033 -51 49935428;8755527364013 -50 49935\
    427;-1537761420533 -48 49935426;13260953772869 -51 49935362;-3449051095117 -51 49934415;-8\
    824426856071 -51 49934413;9053746928231 -50 49934412;-1055957164211 -51 49934411;665182849\
    533 -49 49934409;-6093352132269 -50 49934406;-9174390450657 -50 49934404;-778953577269 -5\
    0 49934403;559245307907 -50 49934402;-5626493390051 -51 49869903;2125561227617 -49 4986990\
    1;394476915743 -47 49869900;-5656190935725 -51 49869899;7497384024119 -51 49869897;1430181\
    384385 -50 49869892;-8775710383477 -51 49869891;-2441624557489 -49 49869890;1170006755421 \
    -51 49869826;2223075408335 -51 49868879;153739842721 -46 49868877;-37418434534049 -51 4986\
    8876;-5606027307231 -51 49868875;1020877059215 -47 49868873;-7159186310987 -50 49868868;-6\
    84952756747 -47 49868867;13874454935387 -50 49868866;9407984708701 -51 49804367;-904877035\
    4221 -51 49804365;-11136690357601 -51 49804364;5378375444255 -51 49804363;-2094980279921 -\
    51 49804360;2614960205077 -51 49804359;-1149257413709 -50 49804358;-853613990963 -49 49804\
    356;3427094067057 -50 49804355;-8825846652059 -51 49804354;4540920609097 -51 49804290;2429\
    575881417 -50 49803343;2973392892565 -51 49803338;-13096027422617 -50 49803336;-4455065906\
    8505 -51 49803335;4666004447199 -50 49803334;-9233330696953 -50 49803332;17376507514927 -5\
    1 49803331;-3392012801085 -51 49803330;77472786435 -45 49738831;-2671187427167 -50 4973882\
    9;106734528429 -48 49738828;835410760061 -51 49738827;3185146322319 -49 49738824;-44536020\
    3027 -49 49738823;-9006778135091 -51 49738820;-239408843633 -49 49738819;15386259105659 -5\
    1 49738818;-177908589815 -48 49738754;-16823071590291 -51 49737807;-2798918404839 -50 4973\
    7802;-29464059358093 -51 49737800;-2078974622621 -48 49737799;8406729090715 -50 49737796;-\
    19708426832333 -51 49737795;-4580288955771 -51 49737794;-1223620512541 -50 49280079;148435\
    50065371 -51 49280077;-1155348736257 -51 49280076;-8273000024483 -51 49280075;-17308878864\
    75 -49 49280073;-1749341016077 -49 49280072;-3251737162761 -50 49280071;3692418409507 -51 \
    49280070;1416611304947 -48 49280068;2529992666507 -50 49280067;-12167727128115 -51 4928006\
    6;-5582872187629 -51 49280002;1229384389511 -49 49279055;7016792861553 -51 49279049;-53691\
    25326403 -49 49279048;-2584703436167 -49 49279047;-18327113083337 -51 49279046;-4593816306\
    029 -51 49279044;-6712592109389 -51 49279043;4409925896361 -50 49279042;21785869213177 -5\
    1 49214543;5299047757383 -51 49214541;-5091965394189 -51 49214540;16485267053245 -51 49214\
    539;-1719815572371 -48 49214537;-20256100080781 -51 49214536;-68866430089 -44 49214535;879\
    2356812489 -51 49214532;4477256690551 -50 49214531;13327509585863 -51 49214530;19292426330\
    75 -48 49214466;1174025011623 -50 49213519;-2785419752575 -50 49213513;-4770097276359 -50 \
    49213512;-9226979331335 -50 49213511;20936499618197 -51 49213508;-1730576178401 -50 492135\
    07;16894045530033 -50 49213506;33093096173379 -51 45611119;750475011921 -48 45611115;29613\
    75979245 -50 45611114;-10256575711119 -51 45611112;-4982760220685 -51 45611111;-3897260513\
    805 -51 45611110;-143491943963 -51 45611109;13229885527351 -51 45611107;6923713676963 -51 \
    45611087;11102386178213 -51 45611083;-558171792307 -49 45611082;-4553545997013 -50 4561108\
    0;2896964163351 -50 45611079;5328595346187 -51 45611078;-957956134495 -50 45611077;3530387\
    6101345 -51 45611075;17877331572295 -51 45611074;3588998529793 -50 45611043;1216876033490\
    9 -51 45611042;-1763935515071 -51 45609071;2597206083689 -50 45609067;-4789556206067 -51 4\
    5609066;-4675458132935 -51 45609064;-1601882198973 -51 45609063;-1599248351969 -51 4560906\
    2;-4116888469517 -51 45609061;15049727125987 -51 45609059;6082740163947 -51 45609039;18625\
    25948613 -50 45609035;-1887598909185 -51 45609034;-13394208423801 -51 45609032;29358121081\
    71 -51 45609031;-6734019402565 -51 45609030;-4752702938415 -51 45609029;34455880178889 -5\
    1 45609027;-2448471806271 -51 45609026;-743688235569 -46 45545583;-6531655132267 -51 45545\
    579;-8096592409169 -50 45545578;-5346835271109 -51 45545576;-17182288939975 -51 45545575;2\
    5942656374883 -51 45545573;3396877290639 -50 45545571;3517827820359 -51 45545551;334531396\
    6241 -49 45545547;7205293486939 -51 45545546;-495678117729 -47 45545544;-10738956128717 -5\
    1 45545543;3155180092567 -50 45545541;991880168721 -51 45545539;-103859094177 -49 45545538\
    \x3b-6671602546707 -51 45545507;819786342817 -51 45545506;-2500397116715 -51 45543535;2531\
    129687573 -50 45543531;435732802631 -49 45543530;1368529410865 -50 45543528;-1275524977283\
    7 -50 45543527;4270188051793 -51 45543525;-7725345202801 -51 45543523;3390265245695 -49 45\
    543503;19546822106981 -51 45543499;5753852961055 -50 45543498;-14090615767755 -51 45543496\
    \x3b291333265121 -51 45543495;-7645433134993 -51 45543493;-15187256934885 -51 45543491;-72\
    28381579303 -51 45543490;-1266393716731 -51 45086831;5279159926381 -50 45086829;-107128428\
    7221 -49 45086827;3709773479187 -50 45086825;1553717650813 -48 45086824;-7242782422851 -5\
    1 45086823;-1157135805721 -49 45086822;10607300018183 -51 45086820;10350196274043 -51 4508\
    6819;-21973153974691 -51 45086767;-5319347762409 -50 45086765;2009656434791 -48 45086763;2\
    028868602519 -49 45086761;1242236847115 -51 45086760;-3645213425883 -50 45086759;-10045136\
    638285 -50 45086758;-808893922675 -51 45086756;10937703154329 -51 45086755;3996458383455 -\
    51 45086754;12221196436679 -51 45086753;8345781607513 -51 45082767;1882040127183 -49 45082\
    765;-19620361761795 -51 45082763;-2128564138805 -51 45082761;-1327617587849 -49 45082760;9\
    090145959643 -51 45082759;-3593630010855 -50 45082758;-2419974057897 -49 45082756;-1044158\
    9967451 -50 45082724;2641324681611 -51 45082671;-1515005672529 -50 45082669;-695214497758\
    9 -51 45082667;7028035978471 -51 45082665;-10883368123617 -51 45082664;-2350210926301 -51 \
    45082663;-1611843559 -39 45082662;-5354324184785 -51 45082660;5137854036197 -51 45082659;3\
    184080657437 -50 45082657;20075161621095 -51 44954767;460161003149 -51 44954765;5070149840\
    529 -50 44954763;8310404170559 -51 44954761;-842709918151 -50 44954760;-12163928758699 -5\
    1 44954758;-12730044171199 -50 44954756;935868015409 -48 44954724;615934058479 -50 4495469\
    2;-3327667932739 -49 44954639;-3609048268327 -51 44954637;-23131230123 -47 44954635;-69499\
    4541413 -51 44954633;-3736540846585 -51 44954632;-2325756625211 -51 44954630;-834657528860\
    3 -50 44954628;-1912942798943 -49 44954627;-1512030541157 -49 44954626;8576324671761 -51 4\
    4954624;-3377968450729 -50 44946575;-6238489928553 -51 44946573;-2181164920535 -51 4494657\
    1;-2250270487467 -49 44946569;-7536411514903 -50 44946568;-2644410998137 -48 44946566;-196\
    12908673057 -51 44946564;14623409164331 -51 44946500;-19719970211767 -51 44946447;-7395706\
    080415 -51 44946445;-511185958829 -51 44946443;396189596087 -51 44946441;-3393690538157 -5\
    1 44946440;-2865709241929 -49 44946438;-205268444277 -50 44946436;11861977018829 -50 44946\
    434;10319962838417 -51 44946432;2011862918329 -50 43513935;-2574214088441 -49 43513930;-16\
    771505073307 -50 43513928;-20912955904549 -51 43513927;-18807412512485 -51 43513926;261303\
    03146593 -50 43513925;2108874442347 -50 43513923;-28472363917173 -51 43513922;116218043228\
    93 -50 43513890;-5270226698117 -51 43511887;-6445559600455 -51 43511882;3572124083317 -49 \
    43511880;-838018229473 -51 43511879;-2949250958695 -49 43511878;-7236674116461 -51 4351187\
    7;5504381744883 -49 43511875;4045861167359 -50 43511874;2927889461051 -50 43448399;-341903\
    0641433 -51 43448394;12539862144723 -51 43448392;41509758398041 -51 43448391;-102198248343\
    59 -51 43448389;61018797738727 -52 43448386;-4575711197157 -49 43448354;7222652519291 -51 \
    42989615;670108506297 -47 42989613;-11044221471159 -51 42989609;409708605055 -48 42989607;\
    15823950007129 -51 42989606;8755527364013 -50 42989604;1017928898959 -49 42989602;-1537761\
    420533 -48 42989601;-3449051095117 -51 42973263;665182849533 -49 42973261;-6093352132269 -\
    50 42973257;9053746928231 -50 42973256;-1055957164211 -51 42973255;-8824426856071 -51 4297\
    3254;-778953577269 -50 42973251;559245307907 -50 42973250;-9174390450657 -50 42973218;-209\
    4980279921 -51 40892463;6011472456889 -50 40892459;-9048770354221 -51 40892457;-1343520518\
    5019 -51 40892455;5378375444255 -51 40892454;-853613990963 -49 40892452;11395108743211 -5\
    1 40892450;-8825846652059 -51 40892449;-15028647162075 -51 40884271;-11584218724843 -50 40\
    884268;2429575881417 -50 40884267;2973392892565 -51 40884265;4666004447199 -50 40884264;-1\
    1163407683159 -51 40884263;-21382221618819 -51 40884262;-9233330696953 -50 40884260;173765\
    07514927 -51 40884258;-3392012801085 -51 40884257;3185146322319 -49 40630319;-44536020302\
    7 -49 40630316;77472786435 -45 40630315;-2671187427167 -50 40630313;106734528429 -48 40630\
    311;835410760061 -51 40630310;-9006778135091 -51 40630308;-177908589815 -48 40630307;-2394\
    08843633 -49 40630306;15386259105659 -51 40630305;-19230756834303 -51 40622127;-3161676110\
    307 -50 40622124;-16823071590291 -51 40622123;-2798918404839 -50 40622121;-5116651261895 -\
    50 40622119;-5154222380177 -50 40622118;8406729090715 -50 40622116;-19708426832333 -51 406\
    22114;-4580288955771 -51 40622113;-5626493390051 -51 40498255;394476915743 -47 40498252;-5\
    656190935725 -51 40498251;7497384024119 -51 40498249;2125561227617 -49 40498246;1170006755\
    421 -51 40498244;-8775710383477 -51 40498243;-2441624557489 -49 40498242;1430181384385 -5\
    0 40498178;2223075408335 -51 40481871;-37418434534049 -51 40481868;-5606027307231 -51 4048\
    1867;1020877059215 -47 40481865;153739842721 -46 40481862;-684952756747 -47 40481859;13874\
    454935387 -50 40481858;-7159186310987 -50 40481794;750475011921 -48 7338060;3309309617337\
    9 -51 7338059;2961375979245 -50 7338057;-3897260513805 -51 7338056;-10256575711119 -51 733\
    8055;-4982760220685 -51 7338054;-143491943963 -51 7338052;3588998529793 -50 7338051;132298\
    85527351 -51 7338050;2253262481897 -48 7338027;-558171792307 -49 7338025;-3778496647839 -5\
    1 7338023;2896964163351 -50 7338022;-957956134495 -50 7338020;23736318218127 -50 7338018;1\
    7877331572295 -51 7338017;2597206083689 -50 7329868;-1763935515071 -51 7329867;-4789556206\
    067 -51 7329865;-1599248351969 -51 7329864;-4675458132935 -51 7329863;-1601882198973 -51 7\
    329862;-4116888469517 -51 7329860;15049727125987 -51 7329858;1862525948613 -50 7329836;608\
    2740163947 -51 7329835;-1887598909185 -51 7329833;-6734019402565 -51 7329832;-133942084238\
    01 -51 7329831;2935812108171 -51 7329830;-4752702938415 -51 7329828;34455880178889 -51 732\
    9826;-2448471806271 -51 7329825;-8096592409169 -50 7074892;-5346835271109 -51 7074891;-653\
    1655132267 -51 7074889;-743688235569 -46 7074887;-17182288939975 -51 7074886;-667160254670\
    7 -51 7074884;25942656374883 -51 7074883;3396877290639 -50 7074882;7205293486939 -51 70748\
    28;-495678117729 -47 7074827;3345313966241 -49 7074825;3517827820359 -51 7074823;-10738956\
    128717 -51 7074822;819786342817 -51 7074820;3155180092567 -50 7074819;991880168721 -51 707\
    4818;-103859094177 -49 7074816;435732802631 -49 7058508;1368529410865 -50 7058507;25311296\
    87573 -50 7058505;-2500397116715 -51 7058503;-12755249772837 -50 7058502;4270188051793 -5\
    1 7058499;-7725345202801 -51 7058498;5753852961055 -50 7058444;-14090615767755 -51 7058443\
    \x3b19546822106981 -51 7058441;3390265245695 -49 7058439;291333265121 -51 7058438;-7645433\
    134993 -51 7058435;-15187256934885 -51 7058434;-7228381579303 -51 7058432;2011862918329 -5\
    0 3143723;-29104268866249 -51 3143720;-16771505073307 -50 3143719;-20912955904549 -51 3143\
    718;18876053734743 -49 3143715;2108874442347 -50 3143714;-28472363917173 -51 3143713;-5270\
    226698117 -51 3127339;-2949250958695 -49 3127337;-6445559600455 -51 3127336;3572124083317 \
    -49 3127335;-838018229473 -51 3127334;-7236674116461 -51 3127331;5504381744883 -49 3127330\
    \x3b4045861167359 -50 3127329;2927889461051 -50 2619435;-3419030641433 -51 2619432;1253986\
    2144723 -51 2619431;41509758398041 -51 2619430;-4575711197157 -49 2619428;-10219824834359 \
    -51 2619427;61018797738727 -52 2619425;1087453425105 -49 27023242822713344;-4788704683593 \
    -50 27023242822684672;-158126514223 -48 27023242822681088;9010125364697 -51 27023242822680\
    640;2352760472373 -51 27023242822680584;-41730490879 -46 27023242818519040;-369670284131 -\
    46 27023242818490368;-4119471607809 -50 27023242818486784;934319049263 -48 270232428184863\
    36;12474319159863 -51 27023242818486280;-6636663941639 -51 27023242816421888;-78208648248\
    3 -51 27023242816393216;12429895327761 -51 27023242816389632;1387610269829 -50 27023242816\
    389184;3049526535307 -49 27023242816389128;-4538512934001 -50 27023242814324736;1120562139\
    0331 -51 27023242814296064;9113895269867 -51 27023242814292480;203444172315 -47 2702324281\
    4292032;-3694162289671 -49 27023242814291976;-542649333387 -48 27023242810130432;172379304\
    9269 -49 27023242810101760;-906482552921 -51 27023242810098176;17568562332761 -51 27023242\
    810097728;996582056465 -50 27023242810097672;-13767913916863 -51 27023242808004608;-120249\
    0742775 -48 27023242808000576;-2185823158711 -50 27023242808000520;-12505838443433 -51 270\
    23242805907456;10468597451865 -51 27023242805903872;-16649266752905 -51 27023242805903424;\
    18000940311531 -51 27023242805903368"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 10 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ)
    orbit (10 : Fin 339) 10 329 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (10 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (10 : Fin 339) 10 64 265 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (10 : Fin
      339) 74 64 201 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (10 : Fin
      339) 138 64 137 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (10 : Fin
      339) 202 64 73 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (10 : Fin
      339) 266 64 9 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq, part320_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  checked_rfl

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

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows010Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows011Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 11 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "32504060105941 -52 1324;-43473815\
    09133 -51 1325;-6669420174105 -50 1326;-5208796560711 -50 1327;5912799365437 -50 1328;-3325062\
    40621 -46 1327;-4698609654741 -51 1328;1821444677431 -51 1329;163800853397 -48 1330;3719821681\
    53 -47 1331;317866138291 -51 1332;8717573458523 -51 1333;-3214090941207 -50 1334;474144279256\
    7 -50 1333;-3101360479325 -51 1334;10282571345307 -50 1335;1763513698667 -51 1336;-23362272808\
    9 -49 689;3155955245511 -50 1017;-2245952361359 -51 689;2316297785675 -51 1017;-5135789685865 \
    -51 1337;1899886168409 -49 1338;4327233486103 -50 1339;1293066151801 -50 1340;-11424140221485 \
    -51 1341;8117797135715 -51 1342;-1932948514213 -51 1342;9008091503455 -51 1343;2032156900393 -\
    51 1344;1107175019711 -50 1345;-1188030693447 -51 1345;8720072267447 -51 1346;-2603835214457 -\
    50 1347;-2308071262637 -49 1348;2219949644777 -50 1349;-26592461124665 -51 1350;-555603221013\
    5 -51 1351;-2442468518347 -50 1352;-1528319692217 -49 1353;-15201530751321 -50 1354;3653270274\
    981 -51 1355;-30647453649613 -51 1356;-2485137830953 -49 1357;-3797590941667 -51 1358;38577267\
    41721 -49 1359;-2679595994429 -48 1360;-13033827394051 -51 1361;-9748036239855 -51 1362;-35283\
    838964445 -51 1363;-1778802388479 -50 1364;3786527261295 -50 1365;-2450168925155 -49 1366;-714\
    699436093 -51 1367;2162089373509 -49 1368;-8555368390029 -50 1369;-393003348055 -49 1370;-4420\
    23438895 -50 1371;3979550164163 -51 1372;2194146250955 -51 1373;-1111167232791 -50 1374;510794\
    153111 -47 1375;929752018547 -51 1376;234276076501 -50 1377"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (11 : Fin 339) 11 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (11 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (11 : Fin 339)) 4503599627370496 true 11 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-5148002413487 -50 1378;-3173\
    08281287 -48 1379;-2534992507247 -51 1380;-82060021515 -49 1381;819098056725 -49 1382;3083\
    299428859 -51 1383;-3395457581127 -50 1384;10009033483631 -51 1385;6446832222905 -51 1386;\
    1317336254615 -50 1387;5709075118963 -51 1388;611148530051 -49 1389;-54281538241 -51 1390;\
    14242561657587 -51 1391;217576274573 -48 1351;-40919434755 -45 1352;1650571439665 -50 1349\
    \x3b9401606986655 -51 1350;6255008283109 -51 1353;-459221874129 -51 1354;126888617959 -46 \
    1357;-706566879045 -50 1358;-7632640876925 -51 1355;10348539810745 -50 1356;4456454673059 \
    -50 1359;-430309856479 -49 1360;-1788707405961 -49 1361;2054374305695 -51 1362;36112309797\
    243 -51 1363;8873044582945 -51 1365;-5042400595269 -51 1364;-3017256260269 -51 1366;358703\
    5405151 -49 1367;-3486580668247 -51 1369;-2617493842779 -50 1368;1508434781161 -51 1370;-2\
    251913054321 -51 1371;11544426116375 -51 1372;5532591591039 -50 1374;-618665369999 -49 137\
    3;-1839249953811 -51 1375;618733587041 -46 1377;2055188110901 -51 1376;-3239061054493 -51 \
    1378;-11948330459473 -51 1379;-957223257085 -50 1380;170058193809 -48 1381;-6565515017037 \
    -50 1383;-8278705256721 -51 1382;6019868728613 -51 1384;-14349609684791 -51 1385;-20411107\
    6377 -47 1387;2535019323125 -51 1386;-4026968556799 -50 1388;-7617275680651 -50 1389;-1270\
    0577192531 -51 1390;3283282578727 -51 1391;4301568628915 -50 1392;417549614913 -48 1392;-1\
    9498750998271 -51 1393;-1156270028613 -49 1394;197911051299 -45 1394;-3529628062997 -50 13\
    95;-985083909691 -51 1396"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (11 : Fin 339) 75 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (11 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (11 : Fin 339)) 4503599627370496 true 75 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "2283893754083 -50 1397;2461966409\
    0485 -51 1397;-844001370247 -51 1398;-11323018976577 -51 1398;-1652071622563 -49 1399;-3786154\
    605 -51 1400;-2629079142553 -50 1401;-3705835938737 -50 1401;-2529300761287 -49 1402;-24987745\
    59153 -51 1403;-3229619333813 -50 1404;-682974443009 -50 1404;1265587210955 -51 1405;-12824043\
    07533 -50 1405;4828899058571 -51 1406;-2808918561633 -50 1407;-191339189591 -51 1407;413043486\
    373 -46 1408;-1407821469669 -50 1409;-2251957507895 -50 1410;-4583857573443 -51 1411;-32572457\
    95835 -51 1411;100386589803 -49 1412;111551503673 -51 1412;8508151636389 -51 1413;-10026720254\
    087 -51 1414;-1962153852717 -49 1415;14215568826221 -51 1415;-6135967097517 -50 1416;156693458\
    2899 -51 1417;-2420138342217 -50 1418;2225891197917 -49 1419;-819429523917 -48 1419;-393197826\
    5221 -51 1420;-845260337177 -49 1421;-4345953433763 -51 1420;-8855551684225 -50 1421;-7918442\
    7 -42 1422;-23114071967393 -51 1423;-17497973838493 -51 1424;-61697605249 -47 1425;36035635236\
    73 -51 1424;-3815537173477 -48 1425;-3272447848419 -51 1426;-4900049283353 -50 1427;-259079588\
    2645 -50 1428;9226235410625 -50 1429;-37736474404159 -51 1430;514114830323 -49 1431;7254704082\
    853 -51 1431;3354895597775 -51 1432;-15115573029 -51 1433;-3473091909903 -50 1434;83201198698\
    5 -49 1434;-1530548601313 -49 1435;-2215903800271 -49 1436;423329858239 -50 1437;-224346721958\
    7 -50 1438;-3283623699289 -51 1438;-3726028134673 -51 1439;-318262689211 -48 1440;251760777947\
    9 -50 1440;3737701667229 -51 1441;-2656130533777 -51 1442"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (11 : Fin 339) 139 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (11 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (11 : Fin 339)) 4503599627370496 true 139 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "406317835825 -47 1443;-5018713104\
    349 -51 1444;4349503199637 -51 1445;-19936629783 -47 1445;1293584625831 -50 1446;352358446743\
    5 -51 1447;-1024998269387 -49 1448;8809830683519 -51 1448;4208917730193 -51 1449;39809389189 -\
    49 1450;4813997808875 -50 1451;6494014396127 -51 1452;1203579760593 -49 1453;-1612561000835 -4\
    9 1454;6631475668543 -51 1455;2088342655267 -50 1456;-3987118949691 -49 1457;-921596382119 -4\
    9 1458;1773771389273 -51 1459;2376660681627 -49 1460;48526341945 -49 1461;5101280552853 -51 14\
    62;1419860193507 -50 1463;9986678305 -48 1464;1248263782445 -48 1465;-1480078034303 -51 1466;1\
    245454292975 -50 1467;826183949269 -50 1468;2964071486105 -51 1469;-7991904622735 -51 1470;902\
    4499798303 -51 1471;112664748189 -50 1472;2612461473113 -51 1473;2055237400599 -49 1474;-73937\
    87215223 -51 1475;-4457385761887 -51 1476;3537089531375 -49 1477;-4230336779183 -51 1478;20284\
    63188121 -50 1479;-1290130563305 -51 1480;10141444153017 -51 1481;-5150551624069 -50 1482;-572\
    697013925 -49 1483;-6214507066911 -51 1484;-473757985817 -51 1485;1414882860183 -51 1486;-5414\
    681274751 -51 1487;-16033272382187 -51 1488;216061457493 -46 1489;-13242158668659 -51 1490;165\
    6236759365 -51 1491;-99903798431 -49 1492;-1850932309387 -51 1454;2799530598141 -50 1453;17984\
    522608543 -51 1455;-11849555273 -42 1457;1338893484487 -50 1456;9202571910893 -51 1458;-747540\
    2671905 -51 1459;-475313986217 -50 1460;5871937522633 -50 1461;-133078444653 -45 1463;-4337548\
    141979 -50 1462;3397157922161 -50 1464"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (11 : Fin 339) 203 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (11 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (11 : Fin 339)) 4503599627370496 true 203 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "5272393928399 -51 1465;-729971549\
    6287 -50 1467;10857156460371 -51 1466;916504515139 -51 1468;827962153545 -49 1469;28416572016\
    3 -45 1470;6779388943987 -51 1471;-3511869855617 -51 1473;-7609733594843 -51 1472;-13258348452\
    7 -45 1474;4254847575341 -50 1476;465126800397 -49 1475;-6698890576205 -50 1477;-211621673208\
    5 -50 1478;-4224588783305 -51 1479;-3053388497779 -50 1480;-6653172683229 -51 1481;-1001113208\
    0823 -51 1483;1893161621811 -49 1482;2364790349599 -49 1484;4734076276245 -51 1485;11201454457\
    795 -51 1487;1471221260843 -51 1486;-1744246865169 -49 1488;-1096990367615 -51 1489;1164534162\
    0885 -51 1490;-2961961963933 -51 1491;-18703584239917 -51 1492;-530175131045 -51 1493;28787957\
    96607 -50 1493;4437101747667 -50 1494;3131868299199 -49 1495;9811580231971 -51 1495;904875489\
    1 -41 1496;-803212697793 -49 1497;-4510037547027 -51 1498;-972374286937 -50 1498;267767372077\
    7 -50 1499;4512550904519 -50 1500;-120785044381 -48 1500;-159156511341 -48 1501;-281135367695\
    9 -50 1502;-471289971115 -48 1503;-5154372543849 -50 1503;-1698235616157 -51 1504;168233455859\
    01 -51 1505;2515777510689 -50 1506;4799607320991 -51 1506;8266622530879 -51 1507;517390178883\
    1 -50 1508;-1161309019665 -51 1508;-7649367365109 -51 1509;-3163200558741 -50 1510;37746516060\
    1 -51 1510;-1917926441075 -50 1511;-5373601286367 -51 1512;-1026146194997 -49 1513;26205459005\
    29 -49 1514;130791701083 -48 1514;-13515668365133 -51 1515;-395726237633 -47 1516;-55603248864\
    71 -51 1516;1001131695379 -51 1517;-4116705859327 -50 1518"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (11 : Fin 339) 267 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (11 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (11 : Fin 339)) 4503599627370496 true 267 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "-3680555192463 -51 1519;408559425\
    0123 -51 1519;-1116077194591 -51 1520;-6774760496043 -50 1521;6743825046189 -50 1522;-11621845\
    55841 -51 1523;1461736624769 -51 1523;-3976318894273 -51 1524"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (11 : Fin 339) 331 8 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (11 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (11 : Fin 339)) 4503599627370496 true 331 8 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-3976318894273 -51 1524;46805\
    01077 -45 1523;6743825046189 -50 1522;-6774760496043 -50 1521;-1116077194591 -51 1520;10125976\
    4415 -49 1519;-4116705859327 -50 1518;1001131695379 -51 1517;-11891944688599 -51 1516;-1351566\
    8365133 -51 1515;2882129302695 -49 1514;-1026146194997 -49 1513;-5373601286367 -51 1512;-19179\
    26441075 -50 1511;-5948935956881 -51 1510;-7649367365109 -51 1509;9186494557997 -51 1508;82666\
    22530879 -51 1507;9831162342369 -51 1506;16823345585901 -51 1505;-1698235616157 -51 1504;-7039\
    532428309 -50 1503;-2811353676959 -50 1502;-159156511341 -48 1501;4029410726995 -50 1500;26776\
    73720777 -50 1499;-6454786120901 -51 1498;-803212697793 -49 1497;9048754891 -41 1496;223390534\
    28767 -51 1495;4437101747667 -50 1494;5227416462169 -51 1493;-19103199433641 -51 1492;-1632156\
    50571 -48 1491;-798408523887 -50 1490;5816976272161 -51 1489;-23010259842863 -51 1488;14466932\
    95761 -49 1487;1443052060513 -50 1486;1065079572607 -49 1485;3244654331485 -51 1484;-123019201\
    36523 -51 1483;-1364228380447 -50 1482;872067867447 -49 1481;-7396907558863 -51 1480;-16766240\
    7063 -51 1479;-8462770243353 -51 1478;375288486545 -50 1477;4052309388795 -51 1476;-5533280013\
    635 -51 1475;-66098351833 -49 1474;-112426047813 -48 1473;-7384404098465 -51 1472;790194437114\
    5 -50 1471;10194701467697 -51 1470;6275920100285 -51 1469;2568872413677 -51 1468;-37839132520\
    7 -46 1467;2344269606517 -49 1466;15258504187959 -51 1465;3437104635381 -50 1464;-283865003538\
    9 -50 1463;-3573815731105 -51 1462;5968990206523 -50 1461;4278007377037 -50 1460;-71270391032\
    9 -48 1459;5516186382417 -51 1458;-5503862024635 -49 1457;1713618069877 -49 1456;1230799913854\
    3 -50 1455;-8301176312727 -51 1454;5206690119327 -50 1453;6494014396127 -51 1452;481399780887\
    5 -50 1451;39809389189 -49 1450;4208917730193 -51 1449;4709837605971 -51 1448;3523584467435 -5\
    1 1447;1293584625831 -50 1446;4030517123109 -51 1445;-5018713104349 -51 1444;406317835825 -47 \
    1443;-2656130533777 -51 1442;3737701667229 -51 1441;1244557022635 -50 1440;-3726028134673 -51 \
    1439;-7770558138463 -51 1438;423329858239 -50 1437;-2215903800271 -49 1436;-1530548601313 -49 \
    1435;-1809067935933 -50 1434;-15115573029 -51 1433;3354895597775 -51 1432;9311163404145 -51 14\
    31;-37736474404159 -51 1430;9226235410625 -50 1429;-2590795882645 -50 1428;-4900049283353 -50 \
    1427;-3272447848419 -51 1426;-3938932383975 -48 1425;-3473602578705 -49 1424;-23114071967393 -\
    51 1423;-79184427 -42 1422;-10546072358579 -50 1421;-1034741462373 -48 1420;587032150083 -49 1\
    419;-2420138342217 -50 1418;1566934582899 -51 1417;-6135967097517 -50 1416;6366953415353 -51 1\
    415;-10026720254087 -51 1414;8508151636389 -51 1413;513097862885 -51 1412;-3920551684639 -50 1\
    411;-2251957507895 -50 1410;-1407821469669 -50 1409;413043486373 -46 1408;-5809176312857 -51 1\
    407;4828899058571 -51 1406;-1299221404111 -51 1405;-1956296888411 -49 1404;-2498774559153 -51 \
    1403;-2529300761287 -49 1402;-3167457540645 -49 1401;-3786154605 -51 1400;-1652071622563 -49 1\
    399;-1520877543353 -48 1398;29187451598651 -51 1397;-985083909691 -51 1396;-3529628062997 -50 \
    1395;2010306792171 -49 1394;-19498750998271 -51 1393;5971767088567 -50 1392;8762922118157 -50 \
    1391;-3188714682693 -49 1390;-6394978620549 -50 1389;-2344861994635 -51 1388;-315552356401 -5\
    0 1387;4490925773015 -50 1386;-542572025145 -48 1385;-771046433641 -51 1384;-10047730605215 -5\
    1 1383;-5002313029821 -51 1382;258056366103 -49 1381;-4449439021417 -51 1380;-14486796709769 -\
    51 1379;-13535065881467 -51 1378;10134013469157 -50 1377;373117516181 -48 1376;6333456495965 -\
    51 1375;552678044781 -47 1374;-280515229041 -51 1373;7761988140269 -50 1372;-3135959932111 -5\
    1 1371;-63578611059 -51 1370;-20597317448305 -51 1369;1706684904239 -50 1368;13633442184511 -5\
    1 1367;-12817931960889 -51 1366;16446099105535 -51 1365;-8600005372227 -51 1364;414235416399 -\
    50 1363;-480853870885 -47 1362;-20188657017895 -51 1361;-5789501845337 -49 1360;1217190815650\
    1 -50 1359;-5210724699757 -51 1358;-1470028887281 -49 1357;-9950374028123 -51 1356;-4974213252\
    43 -48 1355;-30862283376771 -51 1354;141729514241 -51 1353;-3751890430507 -50 1352;-3815422013\
    551 -51 1351;-8595427069005 -50 1350;1935260542221 -49 1349;-2308071262637 -49 1348;-260383521\
    4457 -50 1347;8720072267447 -51 1346;1026319345975 -51 1345;2032156900393 -51 1344;90080915034\
    55 -51 1343;3092424310751 -50 1342;-11424140221485 -51 1341;1293066151801 -50 1340;43272334861\
    03 -50 1339;1899886168409 -49 1338;-5135789685865 -51 1337;1763513698667 -51 1336;102825713453\
    07 -50 1335;-9529542361739 -51 1334;18200459043657 -51 1333;317866138291 -51 1332;37198216815\
    3 -47 1331;163800853397 -48 1330;1821444677431 -51 1329;7126989076133 -51 1328;-1052889641064\
    7 -50 1327;-6669420174105 -50 1326;-4347381509133 -51 1325;32504060105941 -52 1324;86282082766\
    97 -51 1017;-3180443273715 -51 689"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "6743825046189 -50 27039119645347840;-\
    1116077194591 -51 27039119643247104;1001131695379 -51 27039119636959232;101259764415 -49 2\
    7039119509029376;-11891944688599 -51 27039119502741504;-3976318894273 -51 2703911936852377\
    6;4680501077 -45 27039119234306048;-6774760496043 -50 27039119106376192;-4116705859327 -5\
    0 27039119100088320;-7649367365109 -51 27039115549605889;-1698235616157 -51 27039115079876\
    608;-17351521247283 -51 27039115079844352;9186494557997 -51 27039115079843841;-70395324283\
    09 -50 27039115075649600;8266622530879 -51 27039115073556480;-159156511341 -48 27039115065\
    196544;5579581253899 -51 27039114945626113;9831162342369 -51 27039114939338752;40294107269\
    95 -50 27039114930978816;-5373601286367 -51 27039114811408896;-1026146194997 -49 270391148\
    11408385;16823345585901 -51 27039114807214144;-2811353676959 -50 27039114796761088;-191031\
    99433641 -51 27036986858569728;-798408523887 -50 27036986856472576;-163215650571 -48 27036\
    986852278272;1446693295761 -49 27036986850152448;-23010259842863 -51 27036986848055296;-12\
    301920136523 -51 27036986841792512;3244654331485 -51 27036986839695360;5816976272161 -51 2\
    7036986715934720;1443052060513 -50 27036986713837568;1065079572607 -49 27036986707574784;-\
    1364228380447 -50 27036986705477632;-112426047813 -48 27036847672656384;872067867447 -49 2\
    7036847672655936;-66098351833 -49 27036847668461632;4052309388795 -51 27036847332917760;-7\
    396907558863 -51 27036847332917312;-8462770243353 -51 27036847265808896;-167662407063 -51 \
    27036847265808448;7901944371145 -50 27036847205023744;-378391325207 -46 27036847202926592;\
    2568872413677 -51 27036847198732288;375288486545 -50 27036847198700032;-7384404098465 -51 \
    27036847198699584;6275920100285 -51 27036847196635136;10194701467697 -51 27036847194537984\
    \x3b2344269606517 -49 27036847190315008;-2838650035389 -50 27036847188246528;1525850418795\
    9 -51 27036847186149376;3437104635381 -50 27036847184052224;-5533280013635 -51 27036847064\
    481856;-3573815731105 -51 27036847049834496;4813997808875 -50 27035887212724224;6494014396\
    127 -51 27035887210627072;39809389189 -49 27035887204306944;4709837605971 -51 270358872001\
    12640;4208917730193 -51 27035887198015488;3523584467435 -51 27035887195947008;403051712310\
    9 -51 27035887191752704;1293584625831 -50 27035887189655552;-1246074042051 -50 27034787896\
    131584;-6135967097517 -50 27034787894005760;8508151636389 -51 27034787885645824;1983471999\
    563 -49 27034787692679168;-4756811195601 -50 27034787684319232;-3920551684639 -50 27034513\
    288728576;-2251957507895 -50 27034513286631424;4828899058571 -51 27034513284534272;-129922\
    1404111 -51 27034513083207680;-1956296888411 -49 27034513020321792;-2498774559153 -51 2703\
    4513018224640;-2529300761287 -49 27034513016127488;413043486373 -46 27034513016098816;-316\
    7457540645 -49 27034513009836032;-1652071622563 -49 27034513007738880;-1407821469669 -50 2\
    7034512948989952;-3786154605 -51 27034512940630016;-5809176312857 -51 27034512814772224;-1\
    520877543353 -48 27034512806412288;406317835825 -47 27034373505155584;-7770558138463 -51 2\
    7034373498864128;-5018713104349 -51 27034373496766976;-3726028134673 -51 27034373490475520\
    \x3b-2656130533777 -51 27034373423366656;1244557022635 -50 27034373289148928;-221590380027\
    1 -49 27034373169643520;-1809067935933 -50 27034373163352064;423329858239 -50 270343731612\
    54912;-1530548601313 -49 27034373154963456;3737701667229 -51 27034373154931200;-1511557302\
    9 -51 27034373152866304;9311163404145 -51 27034373148672000;3354895597775 -51 270343731444\
    77696;7310636224969 -50 27030319320268808;4437101747667 -50 27030319318171712;794213365393\
    3 -50 27030318850506760;5227416462169 -51 27030318848409664;-803212697793 -49 270303187141\
    91936;2385492752771 -50 27025991803109376;-2344861994635 -51 27025991800983552;-7710464336\
    41 -51 27025991792623616;-3355265488475 -49 27025991666765824;-14388306806375 -51 27025991\
    658405888;4490925773015 -50 27025991599656960;-5002313029821 -51 27025991591297024;-550386\
    2024635 -49 27025923219914816;-8301176312727 -51 27025923217817664;5968990206523 -50 27025\
    923215720512;5516186382417 -51 27025923213623304;12307999138543 -50 27025923211526208;4278\
    007377037 -50 27025923077308480;1713618069877 -49 27025922945187848;5206690119327 -50 2702\
    5922943090752;-712703910329 -48 27025922875981888;-3529628062997 -50 27025921273757704;-19\
    498750998271 -51 27025921271660608;29187451598651 -51 27025920936116288;2010306792171 -49 \
    27025920803995656;5971767088567 -50 27025920801898560;-985083909691 -51 27025920667680832;\
    6333456495965 -51 27025715182436864;552678044781 -47 27025715115328000;258056366103 -49 27\
    025715048219136;-4449439021417 -51 27025714914001408;-280515229041 -51 27025714846892544;-\
    14486796709769 -51 27025714779783680;-63578611059 -51 27025714712707072;-13535065881467 -5\
    1 27025714712674816;-20597317448305 -51 27025714710609920;7761988140269 -50 27025714708512\
    768;-3135959932111 -51 27025714704318464;1706684904239 -50 27025714702221312;1363344218451\
    1 -51 27025714700124160;-12817931960889 -51 27025714698027008;10134013469157 -50 270257146\
    45565952;16446099105535 -51 27025714630918144;373117516181 -48 27025714511348224;-86000053\
    72227 -51 27025714496700416;-3938932383975 -48 27025437613883456;-10546072358579 -50 27025\
    437611786304;9226235410625 -50 27025437609689152;-37736474404159 -51 27025437607592000;-49\
    00049283353 -50 27025437605494792;-23114071967393 -51 27025437603397696;-5789501845337 -4\
    9 27025358498824704;-30862283376771 -51 27025358492536832;-5210724699757 -51 2702535843171\
    5840;-3751890430507 -50 27025358425427968;414235416399 -50 27025358291210240;-48085387088\
    5 -47 27025358156992512;-9950374028123 -51 27025358029062656;-8595427069005 -50 2702535802\
    2774784;-2308071262637 -49 27023792712744960;-2603835214457 -50 27023792710619136;87200722\
    67447 -51 27023792708521984;2032156900393 -51 27023792702259200;9008091503455 -51 27023792\
    700162048;1026319345975 -51 27023792574304256;3092424310751 -50 27023792565944320;-1142414\
    0221485 -51 27023243225337856;1763513698667 -51 27023243221143552;-9529542361739 -51 27023\
    243086925824;4327233486103 -50 27023243019816960;317866138291 -51 27023242956931072;163800\
    853397 -48 27023242952736768;1899886168409 -49 27023242952708096;7126989076133 -51 2702324\
    2948542464;-6669420174105 -50 27023242946445312;-4347381509133 -51 27023242944348160;86282\
    08276697 -51 27023242818490368;371982168153 -47 22518543813713920;1293066151801 -50 225185\
    43813710336;-20188657017895 -51 22518543813709832;-2590795882645 -50 22518543813709825;-51\
    35789685865 -51 22518543811613184;1821444677431 -51 22518543811609600;12171908156501 -50 2\
    2518543811609096;-3272447848419 -51 22518543811609089;32504060105941 -52 22518543805325312\
    \x3b10282571345307 -50 22518543805321728;141729514241 -51 22518543805321224;-79184427 -42 \
    22518543805321217;-3180443273715 -51 22518543677395456;-10528896410647 -50 225185436773918\
    72;-497421325243 -48 22518543677391424;-1470028887281 -49 22518543677391368;-347360257870\
    5 -49 22518543677391361;18200459043657 -51 22518543671104000;1935260542221 -49 22518543671\
    103552;-3815422013551 -51 22518543671103496;-1034741462373 -48 22518543671103489"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 11 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ)
    orbit (11 : Fin 339) 11 328 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (11 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (11 : Fin 339) 11 64 264 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (11 : Fin
      339) 75 64 200 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (11 : Fin
      339) 139 64 136 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (11 : Fin
      339) 203 64 72 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (11 : Fin
      339) 267 64 8 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq, part320_eq]

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 11 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 11 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows011Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows012Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 12 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "20789163371565 -51 1525;58940\
    44247295 -51 1526;1127170945673 -49 1527;1775166095151 -50 1528;5191336578741 -50 1527;135\
    443372785 -48 1528;14272429059617 -51 1529;5582666615481 -51 1530;-3002350142849 -49 1531;\
    -2446442868843 -48 1532;586375640277 -51 1533;-6925406757007 -50 1534;8946267543083 -51 15\
    33;6527902460935 -50 1534;-462723468593 -49 1535;-1892968222801 -49 1536;-588089046245 -5\
    1 690;-11293031524311 -51 1018;447044152551 -46 690;-10247674400917 -51 1018;647282813925\
    3 -51 1338;5038020414359 -51 1537;-6912481508093 -51 1538;4150351768753 -51 1539;-36830283\
    70269 -51 1540;3773244636295 -51 1541;4897664813487 -51 1541;-3517559109359 -50 1542;21260\
    52327895 -50 1543;11925916051593 -51 1544;605109006365 -49 1544;-3723194120423 -51 1545;29\
    87693871833 -49 1546;-49757078903 -49 1547;130572165289 -48 1548;13959265992847 -51 1549;-\
    120918266183 -49 1550;3274884416817 -50 1551;-5321036009013 -51 1552;4497285293737 -51 155\
    3;-52895686299 -49 1554;9477490811679 -50 1555;7717592368113 -51 1556;-7319410621935 -51 1\
    557;-7700103240327 -50 1558;10138844163921 -50 1559;-3033256954805 -51 1560;1012600691527 \
    -50 1561;21297387960091 -51 1562;-4995021031207 -51 1563;617892276849 -51 1564;-1671264599\
    25 -46 1565;3778762204249 -50 1566;-4812267948945 -51 1567;-975104965277 -49 1568;17053222\
    41707 -51 1569;1831412333739 -49 1570;-469102733031 -49 1571;-15875945706155 -51 1572;-105\
    89037692333 -51 1573;1917007872437 -50 1574;202342598115 -51 1575;-2394325283219 -51 1576;\
    816913102611 -47 1577"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (12 : Fin 339) 12 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (12 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (12 : Fin 339)) 4503599627370496 true 12 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-4198352643125 -50 1578;-57627667\
    5725 -50 1579;3443956038937 -51 1580;3955346183527 -51 1581;2936747394285 -51 1582;-1055795228\
    731 -48 1583;658575914031 -49 1584;277595703491 -49 1585;-2590589390075 -51 1586;-379669380588\
    1 -49 1587;18103806548053 -51 1588;-941586812739 -48 1589;2076075401695 -49 1590;-271817716522\
    1 -50 1550;1414715004813 -50 1551;-732690093103 -51 1548;-1228216756433 -47 1549;-193904942181\
    7 -50 1552;-3037114417411 -51 1553;-1736968304377 -49 1556;-257527892861 -48 1557;-43935534909\
    01 -49 1554;-5152624806087 -49 1555;11735082297705 -51 1558;-879132871511 -49 1559;34927192571\
    27 -50 1560;-14206697502889 -51 1561;-7579082188643 -49 1562;-304474030007 -48 1564;1286864568\
    0083 -51 1563;-1812748148029 -51 1565;-734335698671 -51 1566;-17357907285145 -51 1568;91053981\
    39727 -51 1567;11137989012703 -51 1569;-6233794248289 -51 1570;2341922109803 -50 1571;-2115757\
    411807 -48 1573;2557795405279 -51 1572;14255190691405 -51 1574;5433439947831 -51 1576;15684328\
    53631 -50 1575;3732681109655 -51 1577;-347572335613 -51 1578;-12993113618421 -51 1579;-5554667\
    735943 -50 1580;-7758312585333 -51 1582;1849544704663 -50 1581;18214985036107 -51 1583;3142308\
    061895 -51 1584;3750323284909 -51 1586;-8535367932255 -51 1585;-1894433645721 -49 1587;1177610\
    8081049 -51 1588;102150848673 -48 1589;-2337006462007 -51 1590;-14325307455657 -50 1591;-65626\
    8151475 -51 1591;168605747871 -47 1592;7584827885085 -51 1593;1091086983833 -49 1593;-49462254\
    049 -47 1594;773682089575 -49 1595;24785520826623 -51 1596"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (12 : Fin 339) 76 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (12 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (12 : Fin 339)) 4503599627370496 true 76 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-2326518123269 -49 1596;-8948\
    910583659 -50 1597;7276019386561 -50 1597;-1592485968457 -51 1598;2320522157057 -49 1599;9\
    4460375375 -48 1600;-6595845332253 -51 1600;-3929736854813 -51 1601;4710787608131 -51 1602\
    \x3b-3037739116471 -49 1603;-264125476203 -48 1603;-2244664598123 -50 1604;737245067725 -5\
    0 1604;-2012894377861 -49 1605;2203452319843 -50 1606;821786062603 -50 1606;7642370736727 \
    -51 1607;3120650057253 -50 1608;4676075563263 -50 1609;-1161956429501 -50 1610;54676931793\
    3 -48 1610;-459685103687 -51 1611;-439912709257 -50 1611;1781080019587 -51 1612;3346204448\
    823 -50 1613;-2377533380767 -49 1614;-6241193838883 -51 1614;4461597479895 -51 1615;-19570\
    735761125 -51 1616;-401610321263 -48 1617;-1846053827401 -51 1618;123272620839 -50 1618;-2\
    344943823491 -51 1619;-9902636973323 -51 1620;-3772347055121 -51 1619;704117199883 -49 162\
    0;149788858881 -47 1621;9359311574865 -51 1622;3896912733771 -50 1623;5138751796191 -50 16\
    24;-1442425417517 -51 1623;6691354868211 -50 1624;-192102873847 -51 1625;5888845576271 -5\
    0 1626;-4186780616003 -51 1627;-8332551985631 -51 1628;-1246815637847 -48 1629;24134338970\
    93 -49 1630;-217791163425 -46 1630;-1998364957279 -49 1631;460820227239 -47 1632;479972510\
    1867 -51 1633;1617358388707 -51 1633;15745074544813 -51 1634;-1511018284111 -49 1635;-2051\
    33325707 -48 1636;-38888367443 -47 1637;3497464000305 -50 1637;10003921098593 -51 1638;-67\
    41515580163 -50 1639;-4270823861457 -50 1639;-552855912289 -50 1640;2228982895027 -50 1641\
    \x3b33692243015 -47 1642"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (12 : Fin 339) 140 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (12 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (12 : Fin 339)) 4503599627370496 true 140 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-5263227795101 -50 1643;-10510205\
    66509 -50 1644;4985236539151 -50 1644;-2019590629701 -50 1645;-1631695449651 -48 1646;22715858\
    51705 -49 1647;8937866885391 -51 1647;-4538088896147 -50 1648;1235440105697 -48 1649;-44450199\
    64547 -51 1650;641439904759 -51 1651;-19821040984569 -51 1652;11850794973127 -51 1653;-9205429\
    947089 -51 1654;13418550198367 -51 1655;26455905176041 -51 1656;14007805451607 -51 1657;-38072\
    45530079 -49 1658;-6186059079757 -49 1659;1804954188469 -48 1660;-1824997896007 -50 1661;17583\
    142201 -47 1662;-6754869822573 -50 1663;-1034268850603 -51 1664;5792089997969 -50 1665;-124669\
    80600309 -51 1666;-9278478111955 -51 1667;-426291632897 -47 1668;-3538026101885 -51 1669;22517\
    57994159 -51 1670;5912842476217 -51 1671;-719987321239 -51 1672;-2028695366969 -49 1673;110807\
    87079075 -51 1674;-1250337411633 -50 1675;3676641688127 -51 1676;-2258371369789 -49 1677;-3513\
    591622417 -50 1678;734083772765 -50 1679;13020591971815 -51 1680;724233012297 -50 1681;-466684\
    145951 -51 1682;-10816854974221 -51 1683;-5087499967087 -51 1684;-522642453053 -50 1685;137373\
    21701811 -51 1686;6860405406657 -51 1687;-9889645262579 -51 1688;2141321014675 -50 1689;564772\
    2194929 -51 1690;-11759077358015 -51 1691;-156202791721 -48 1653;3415799091107 -51 1652;-14937\
    803550555 -51 1654;2977598133789 -50 1656;-15852362259481 -51 1655;-1983612735717 -51 1657;-91\
    75241206005 -51 1658;-2663276947641 -49 1659;148311948261 -45 1660;7487280401009 -50 1662;-792\
    4055226277 -51 1661;5851731842085 -51 1663;-1015706683491 -51 1664"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (12 : Fin 339) 204 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (12 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (12 : Fin 339)) 4503599627370496 true 204 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "4772129608139 -50 1666;-487465317\
    1781 -50 1665;2006886016795 -49 1667;-733771048921 -50 1668;-1414054671515 -49 1669;2882327059\
    965 -51 1670;-470573326673 -51 1672;40015152913 -48 1671;-893836312723 -50 1673;-172820038916\
    7 -50 1675;3399924906249 -51 1674;2751404740839 -51 1676;3108591364309 -50 1677;5552626145025 \
    -51 1678;-2372594313951 -50 1679;4688801124255 -50 1680;-1833839676979 -50 1682;2154305914325 \
    -50 1681;-5468077322123 -51 1683;1015246050437 -51 1684;11080996542051 -51 1686;3287750775073 \
    -51 1685;-1330424412111 -51 1687;738898820873 -49 1688;-15547366571687 -51 1689;-896404091001\
    3 -50 1690;-3339555684559 -50 1691;278293462331 -47 1692;-1782139951811 -48 1692;-175887189983\
    5 -48 1693;1365879114475 -51 1694;-1223396122563 -47 1694;-6392436567177 -50 1695;-62651928222\
    5 -49 1696;-12076466600543 -51 1697;1241898821119 -49 1697;3764980945661 -51 1698;-15524215336\
    293 -51 1699;-3841958012105 -50 1699;-12624000048735 -51 1700;-8308495580731 -51 1701;-4104289\
    108189 -50 1702;-255481362071 -45 1702;6596081364459 -51 1703;-2754084255249 -50 1704;52118990\
    24453 -51 1705;7602379150557 -50 1705;8414775781283 -51 1706;-1509528158069 -51 1707;240471746\
    0345 -49 1707;222149943403 -48 1708;8487570053149 -50 1709;6372698830115 -51 1709;-38599563453\
    53 -50 1710;5146235712497 -50 1711;1666908542439 -51 1712;-15959350639433 -51 1713;70581136734\
    75 -51 1713;14071596776139 -51 1714;1242816274473 -51 1715;-1532263845229 -50 1715;27566667407\
    5 -47 1716;1646933586089 -49 1717;1823338677025 -50 1718"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (12 : Fin 339) 268 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (12 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (12 : Fin 339)) 4503599627370496 true 268 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "11177214281903 -51 1718;936518997\
    9985 -51 1719;-5036074687967 -51 1720;-1728496169191 -51 1721;1493020613803 -48 1722;-57175912\
    05827 -51 1722;-5567830294593 -51 1723"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (12 : Fin 339) 332 7 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (12 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (12 : Fin 339)) 4503599627370496 true 332 7 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-5567830294593 -51 1723;62265\
    73704597 -51 1722;-1728496169191 -51 1721;-5036074687967 -51 1720;9365189979985 -51 1719;14823\
    891635953 -51 1718;1646933586089 -49 1717;275666674075 -47 1716;-1821711415985 -51 1715;140715\
    96776139 -51 1714;-4450618482979 -50 1713;1666908542439 -51 1712;5146235712497 -50 1711;-38599\
    56345353 -50 1710;23347838936413 -51 1709;222149943403 -48 1708;8109341683311 -51 1707;8414775\
    781283 -51 1706;20416657325567 -51 1705;-2754084255249 -50 1704;6596081364459 -51 1703;-122796\
    92694461 -50 1702;-8308495580731 -51 1701;-12624000048735 -51 1700;-23208131360503 -51 1699;37\
    64980945661 -51 1698;-7108871316067 -51 1697;-626519282225 -49 1696;-6392436567177 -50 1695;-1\
    8208458846533 -51 1694;-1758871899835 -48 1693;-1225553027149 -48 1692;-18438188727133 -51 169\
    1;-12280359625097 -51 1690;-11264724542337 -51 1689;-6934049979087 -51 1688;2764990497273 -50 \
    1687;12409159121931 -50 1686;2242465868967 -51 1685;-2036126958325 -50 1684;-2035616537043 -4\
    8 1683;-4134363499909 -51 1682;1439269463311 -49 1681;22398194220325 -51 1680;-819255270593 -4\
    9 1679;-1474557099809 -51 1678;-1408151375269 -50 1677;3214023214483 -50 1676;-93079306275 -4\
    5 1675;3620177996331 -49 1674;-4951227046661 -50 1673;-148820080989 -48 1672;6232963699521 -5\
    1 1671;1283521263531 -49 1670;-9194244787945 -51 1669;-4144104112097 -50 1668;-1250934044775 -\
    51 1667;-2922721384031 -51 1666;229359206547 -48 1665;-1024987767047 -50 1664;-7658007803061 -\
    51 1663;7627945538617 -50 1662;-11574051018291 -51 1661;2991449774557 -48 1660;-4424668013699 \
    -48 1659;-24404223326321 -51 1658;6012096357945 -50 1657;32411101443619 -51 1656;-121690603055\
    7 -50 1655;-6035808374411 -49 1654;10601172639359 -51 1653;-8202620946731 -50 1652;64143990475\
    9 -51 1651;-4445019964547 -51 1650;1235440105697 -48 1649;-4538088896147 -50 1648;180242102922\
    11 -51 1647;-1631695449651 -48 1646;-2019590629701 -50 1645;1967107986321 -49 1644;-5263227795\
    101 -50 1643;33692243015 -47 1642;2228982895027 -50 1641;-552855912289 -50 1640;-275308486040\
    5 -48 1639;10003921098593 -51 1638;3186357060761 -50 1637;-205133325707 -48 1636;-151101828411\
    1 -49 1635;15745074544813 -51 1634;3208541745287 -50 1633;460820227239 -47 1632;-199836495727\
    9 -49 1631;671104589693 -49 1630;-1246815637847 -48 1629;-8332551985631 -51 1628;-418678061600\
    3 -51 1627;5888845576271 -50 1626;-192102873847 -51 1625;5915053332201 -49 1624;6351400050025 \
    -51 1623;9359311574865 -51 1622;149788858881 -47 1621;-7086168173791 -51 1620;-1529322719653 -\
    49 1619;-1599508585723 -51 1618;-401610321263 -48 1617;-19570735761125 -51 1616;4461597479895 \
    -51 1615;-15751327361951 -51 1614;3346204448823 -50 1613;1781080019587 -51 1612;-133951052220\
    1 -51 1611;1025120842231 -50 1610;4676075563263 -50 1609;3120650057253 -50 1608;7642370736727 \
    -51 1607;1512619191223 -49 1606;-2012894377861 -49 1605;-753709765199 -49 1604;-3565990068877 \
    -49 1603;4710787608131 -51 1602;-3929736854813 -51 1601;-5840162329253 -51 1600;2320522157057 \
    -49 1599;-1592485968457 -51 1598;-836445598549 -49 1597;15479448333547 -51 1596;773682089575 -\
    49 1595;-49462254049 -47 1594;11949175820417 -51 1593;168605747871 -47 1592;-29306883062789 -5\
    1 1591;5967295144773 -51 1590;-419717982033 -47 1589;14939957314551 -50 1588;-2845563725801 -4\
    8 1587;579866947417 -50 1586;-7424985118291 -51 1585;5776611718019 -51 1584;9768623206259 -51 \
    1583;-602695648881 -48 1582;7654435592853 -51 1581;-7665379432949 -51 1580;-14145666969871 -5\
    1 1579;-8744277621863 -51 1578;16803290751431 -51 1577;759778666153 -49 1576;3339208305377 -5\
    1 1575;18089206436279 -51 1574;-27515096986789 -51 1573;-3329537575219 -49 1572;1403716643741 \
    -50 1571;1091855086667 -51 1570;6421655627205 -50 1569;-21258327146253 -51 1568;2146565095391 \
    -50 1567;6823188709827 -51 1566;-7160794865629 -51 1565;-1817899963207 -51 1564;1968406162219 \
    -49 1563;-9018940794481 -51 1562;-12181496119835 -51 1561;3952181559449 -51 1560;838057842089\
    9 -50 1559;-3665124182949 -51 1558;-9379633764823 -51 1557;769719150605 -51 1556;-82775880049\
    5 -50 1555;-277903073575 -45 1554;730085438163 -50 1553;-9199134852647 -51 1552;2344799710815 \
    -49 1551;-2960013697587 -50 1550;-5692202110081 -51 1549;311887229209 -51 1548;-49757078903 -4\
    9 1547;2987693871833 -49 1546;-3723194120423 -51 1545;14346352077053 -51 1544;2126052327895 -5\
    0 1543;-3517559109359 -50 1542;4335454724891 -50 1541;-3683028370269 -51 1540;4150351768753 -5\
    1 1539;-6912481508093 -51 1538;5038020414359 -51 1537;-1892968222801 -49 1536;-462723468593 -4\
    9 1535;-49688037009 -47 1534;37236887435 -43 1533;-2446442868843 -48 1532;-3002350142849 -49 1\
    531;5582666615481 -51 1530;14272429059617 -51 1529;2316939586291 -50 1528;7445678470087 -50 15\
    27;5894044247295 -51 1526;20789163371565 -51 1525;6472828139253 -51 1338;-5385176481307 -49 10\
    18;13717323835387 -51 690"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1728496169191 -51 50265391;936518997\
    9985 -51 50265389;14823891635953 -51 50265387;275666674075 -47 50265385;-1821711415985 -5\
    1 50265321;-5567830294593 -51 50265225;6226573704597 -51 50265161;-5036074687967 -51 50265\
    129;1646933586089 -49 50265097;1666908542439 -51 50264367;-3859956345353 -50 50264365;2334\
    7838936413 -51 50264363;222149943403 -48 50264361;8109341683311 -51 50264297;1407159677613\
    9 -51 50264201;-4450618482979 -50 50264137;5146235712497 -50 50264105;-2754084255249 -50 5\
    0263183;6596081364459 -51 50263181;-12279692694461 -50 50263179;8414775781283 -51 50263177\
    \x3b-12624000048735 -51 50263172;20416657325567 -51 50263113;-23208131360503 -51 50263108;\
    -8308495580731 -51 50263044;-626519282225 -49 50262159;-6392436567177 -50 50262157;-182084\
    58846533 -51 50262155;3764980945661 -51 50262153;-1758871899835 -48 50262148;-710887131606\
    7 -51 50262089;-1225553027149 -48 50262084;-11264724542337 -51 50066575;2764990497273 -50 \
    50066573;12409159121931 -50 50066572;2242465868967 -51 50066571;-18438188727133 -51 500665\
    69;-12280359625097 -51 50066567;-6934049979087 -51 50066566;-2035616537043 -48 50066564;-4\
    134363499909 -51 50066532;1439269463311 -49 50066500;-2036126958325 -50 50066436;-14745570\
    99809 -51 50065551;3214023214483 -50 50065549;-93079306275 -45 50065548;3620177996331 -49 \
    50065547;22398194220325 -51 50065545;-819255270593 -49 50065543;-1408151375269 -50 5006554\
    2;-4951227046661 -50 50065540;-148820080989 -48 50065508;6232963699521 -51 50065476;-41441\
    04112097 -50 50001039;-1250934044775 -51 50001037;-2922721384031 -51 50001036;22935920654\
    7 -48 50001035;1283521263531 -49 50001033;-9194244787945 -51 50001031;-7658007803061 -51 5\
    0001028;7627945538617 -50 50000996;-11574051018291 -51 50000964;-1024987767047 -50 5000090\
    0;-24404223326321 -51 50000015;6012096357945 -50 50000013;32411101443619 -51 50000012;-121\
    6906030557 -50 50000011;2991449774557 -48 50000009;-4424668013699 -48 50000007;-6035808374\
    411 -49 50000004;10601172639359 -51 49999972;-8202620946731 -50 49999940;-4445019964547 -5\
    1 49935503;-4538088896147 -50 49935501;18024210292211 -51 49935499;641439904759 -51 499354\
    97;1235440105697 -48 49935494;-2019590629701 -50 49935492;1967107986321 -49 49935428;-1631\
    695449651 -48 49935364;33692243015 -47 49934479;-552855912289 -50 49934477;-2753084860405 \
    -48 49934475;-5263227795101 -50 49934473;2228982895027 -50 49934470;10003921098593 -51 499\
    34468;3186357060761 -50 49934404;-1511018284111 -49 49869967;15745074544813 -51 49869965;3\
    208541745287 -50 49869963;-205133325707 -48 49869961;-1998364957279 -49 49869956;671104589\
    693 -49 49869892;460820227239 -47 49869828;-8332551985631 -51 49868943;5888845576271 -50 4\
    9868941;5915053332201 -49 49868939;-1246815637847 -48 49868937;9359311574865 -51 49868932;\
    -7086168173791 -51 49868868;-401610321263 -48 49804431;4461597479895 -51 49804429;-1575132\
    7361951 -51 49804427;-1599508585723 -51 49804423;-19570735761125 -51 49804422;178108001958\
    7 -51 49804420;-1339510522201 -51 49804356;3346204448823 -50 49804292;4676075563263 -50 49\
    803407;7642370736727 -51 49803405;1512619191223 -49 49803403;1025120842231 -50 49803399;31\
    20650057253 -50 49803398;-2012894377861 -49 49803396;-753709765199 -49 49803332;4710787608\
    131 -51 49738895;-3929736854813 -51 49738893;-5840162329253 -51 49738891;-3565990068877 -4\
    9 49738887;-1592485968457 -51 49738884;-836445598549 -49 49738820;2320522157057 -49 497387\
    56;773682089575 -49 49737871;-49462254049 -47 49737869;11949175820417 -51 49737867;1547944\
    8333547 -51 49737863;168605747871 -47 49737860;-29306883062789 -51 49737796;-172849616919\
    1 -51 49280143;9365189979985 -51 49280141;14823891635953 -51 49280139;-5567830294593 -51 4\
    9280137;6226573704597 -51 49280135;-5036074687967 -51 49280134;275666674075 -47 49280132;-\
    1821711415985 -51 49280068;1646933586089 -49 49280004;1666908542439 -51 49279119;635168408\
    5433 -51 49279113;14446601970455 -51 49279111;5146235712497 -50 49279110;222149943403 -48 \
    49279108;8109341683311 -51 49279044;-2754084255249 -50 49214607;6596081364459 -51 49214605\
    \x3b-12279692694461 -50 49214603;8414775781283 -51 49214601;20416657325567 -51 49214599;-1\
    2624000048735 -51 49214596;-23208131360503 -51 49214532;-8308495580731 -51 49214468;-62651\
    9282225 -49 49213583;-9019892188693 -51 49213577;-3164666270325 -48 49213575;-175887189983\
    5 -48 49213572;-1225553027149 -48 49213508;-419717982033 -47 45611183;5967295144773 -51 45\
    611179;-2845563725801 -48 45611178;579866947417 -50 45611176;-7424985118291 -51 45611175;1\
    4939957314551 -50 45611174;9768623206259 -51 45611173;-602695648881 -48 45611109;765443559\
    2853 -51 45611077;5776611718019 -51 45611045;-14145666969871 -51 45609135;-7665379432949 -\
    51 45609131;16803290751431 -51 45609130;759778666153 -49 45609128;3339208305377 -51 456091\
    27;-8744277621863 -51 45609126;18089206436279 -51 45609125;-27515096986789 -51 45609061;-3\
    329537575219 -49 45609029;1091855086667 -51 45545647;1403716643741 -50 45545643;6421655627\
    205 -50 45545642;-21258327146253 -51 45545640;2146565095391 -50 45545639;-7160794865629 -5\
    1 45545637;-1817899963207 -51 45545573;1968406162219 -49 45545541;6823188709827 -51 455455\
    09;-12181496119835 -51 45543599;-9018940794481 -51 45543595;8380578420899 -50 45543594;-93\
    79633764823 -51 45543592;-827758800495 -50 45543591;730085438163 -50 45543589;234479971081\
    5 -49 45543525;-5692202110081 -51 45543493;-18438188727133 -51 45086831;-11264724542337 -5\
    1 45086829;-12280359625097 -51 45086827;12409159121931 -50 45086825;2764990497273 -50 4508\
    6824;-6934049979087 -51 45086823;2242465868967 -51 45086822;-4134363499909 -51 45086820;-2\
    035616537043 -48 45086819;-2036126958325 -50 45086756;1439269463311 -49 45086755;223981942\
    20325 -51 45082735;-1474557099809 -51 45082733;-819255270593 -49 45082731;-93079306275 -4\
    5 45082729;3214023214483 -50 45082728;-1408151375269 -50 45082727;3620177996331 -49 450827\
    26;-148820080989 -48 45082724;-4951227046661 -50 45082723;6232963699521 -51 45082659;12835\
    21263531 -49 44954703;-2922721384031 -51 44954701;-1250934044775 -51 44954699;-41441041120\
    97 -50 44954697;-9194244787945 -51 44954696;229359206547 -48 44954694;7627945538617 -50 44\
    954692;-1024987767047 -50 44954691;-7658007803061 -51 44954690;-11574051018291 -51 4495462\
    6;2991449774557 -48 44946511;32411101443619 -51 44946509;6012096357945 -50 44946507;-24404\
    223326321 -51 44946505;-4424668013699 -48 44946504;-1216906030557 -50 44946502;10601172639\
    359 -51 44946500;-6035808374411 -49 44946498;-8202620946731 -50 44946434;-49757078903 -49 \
    43514031;-3723194120423 -51 43514026;14346352077053 -51 43514023;2987693871833 -49 4351402\
    2;-3517559109359 -50 43514021;4335454724891 -50 43513925;2126052327895 -50 43513893;-36830\
    28370269 -51 43511983;5038020414359 -51 43511978;-1892968222801 -49 43511973;-691248150809\
    3 -51 43511946;-5385176481307 -49 43511882;-49688037009 -47 43511877;-2446442868843 -48 43\
    448495;5582666615481 -51 43448490;2316939586291 -50 43448487;20789163371565 -51 43448485;5\
    894044247295 -51 43448357;-4445019964547 -51 42989615;641439904759 -51 42989613;1235440105\
    697 -48 42989609;18024210292211 -51 42989607;-4538088896147 -50 42989606;-1631695449651 -4\
    8 42989604;1967107986321 -49 42989602;-2019590629701 -50 42989601;33692243015 -47 42973231\
    \x3b-5263227795101 -50 42973229;2228982895027 -50 42973225;-2753084860405 -48 42973223;-55\
    2855912289 -50 42973222;3186357060761 -50 42973218;10003921098593 -51 42973217;-4812391155\
    827 -51 40892555;4461597479895 -51 40892553;-8830515780769 -49 40892550;1781080019587 -51 \
    40892548;5352898375445 -51 40892452;1025120842231 -50 40884364;4676075563263 -50 40884363;\
    7642370736727 -51 40884361;3120650057253 -50 40884360;1512619191223 -49 40884358;-20128943\
    77861 -49 40884356;-753709765199 -49 40884260;-3565990068877 -49 40630412;4710787608131 -5\
    1 40630411;-3929736854813 -51 40630409;-5840162329253 -51 40630406;-1592485968457 -51 4063\
    0404;2320522157057 -49 40630372;-836445598549 -49 40630308;15479448333547 -51 40622220;773\
    682089575 -49 40622219;-49462254049 -47 40622217;11949175820417 -51 40622214;168605747871 \
    -47 40622212;-29306883062789 -51 40622116;-1511018284111 -49 40498191;3208541745287 -50 40\
    498187;-205133325707 -48 40498185;15745074544813 -51 40498182;460820227239 -47 40498180;67\
    1104589693 -49 40498178;-1998364957279 -49 40498176;-8332551985631 -51 40481807;5915053332\
    201 -49 40481803;-1246815637847 -48 40481801;5888845576271 -50 40481798;-7086168173791 -5\
    1 40481794;9359311574865 -51 40481792;-748192567755 -51 7338123;-2845563725801 -48 7338121\
    \x3b969989016373 -46 7338119;-7424985118291 -51 7338118;9768623206259 -51 7338116;95504652\
    6971 -51 7338052;7654435592853 -51 7338020;-7665379432949 -51 7329932;-14145666969871 -51 \
    7329931;16803290751431 -51 7329929;-8744277621863 -51 7329928;759778666153 -49 7329927;333\
    9208305377 -51 7329926;18089206436279 -51 7329924;-27515096986789 -51 7329860;-33295375752\
    19 -49 7329828;6421655627205 -50 7074924;-21258327146253 -51 7074923;1403716643741 -50 707\
    4921;1091855086667 -51 7074919;2146565095391 -50 7074918;6823188709827 -51 7074916;-716079\
    4865629 -51 7074915;-1817899963207 -51 7074883;1968406162219 -49 7074819;8380578420899 -5\
    0 7058540;-9379633764823 -51 7058539;-9018940794481 -51 7058537;-12181496119835 -51 705853\
    5;-827758800495 -50 7058534;730085438163 -50 7058531;2344799710815 -49 7058499;-5692202110\
    081 -51 7058435;-49757078903 -49 3143787;2987693871833 -49 3143785;-3723194120423 -51 3143\
    784;14346352077053 -51 3143782;2126052327895 -50 3143780;-3517559109359 -50 3143779;433545\
    4724891 -50 3143715;-3683028370269 -51 3127403;-6912481508093 -51 3127401;5038020414359 -5\
    1 3127400;-1892968222801 -49 3127395;-5385176481307 -49 3127336;-49688037009 -47 3127331;-\
    2446442868843 -48 2619499;5582666615481 -51 2619496;2316939586291 -50 2619494;589404424729\
    5 -51 2619492;20789163371565 -51 2619491;-3002350142849 -49 27023242956931072;415035176875\
    3 -51 27023242956902400;3952181559449 -51 27023242956898368;-4186780616003 -51 27023242956\
    898312;14272429059617 -51 27023242952736768;6472828139253 -51 27023242952708096;-366512418\
    2949 -51 27023242952704064;-192102873847 -51 27023242952704008;7445678470087 -50 270232429\
    48542464;13717323835387 -51 27023242948513792;-277903073575 -45 27023242948510208;76971915\
    0605 -51 27023242948509760;6351400050025 -51 27023242948509704;-462723468593 -49 270232429\
    44319488;-9199134852647 -51 27023242944315456;149788858881 -47 27023242944315400;372368874\
    35 -43 27023242810101760;311887229209 -51 27023242810098176;-2960013697587 -50 27023242810\
    097728;-1529322719653 -49 27023242810097672"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 12 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ)
    orbit (12 : Fin 339) 12 327 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (12 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (12 : Fin 339) 12 64 263 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (12 : Fin
      339) 76 64 199 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (12 : Fin
      339) 140 64 135 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (12 : Fin
      339) 204 64 71 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (12 : Fin
      339) 268 64 7 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq, part320_eq]

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 12 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 12 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows012Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows013Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 13 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "6699731760665 -49 1724;9817173829\
    9 -48 1725;-6772837755229 -50 1726;151146534497 -49 1725;-169932363277 -45 1726;3552528224427 \
    -51 1727;5147072947421 -51 1728;-22648791660459 -51 1729;4191317407881 -51 1730;7723601024815 \
    -51 1731;4330935223751 -51 1732;-3175551367063 -51 1731;29149419213807 -51 1732;-1679834177712\
    5 -51 1733;4746594973705 -51 1734;-1638918205965 -51 691;-2367485371897 -49 1019;-677111821439\
    5 -51 691;266329107445 -50 1019;14817303499309 -51 1339;-131778472391 -51 1538;5407223786747 -\
    50 1735;12759591195227 -51 1736;15109560035217 -51 1737;-23097799208825 -51 1738;952321408841 \
    -51 1738;-18396725408721 -51 1739;-1429925187629 -47 1740;10750147271225 -51 1741;-7329696169\
    5 -48 1741;-14724095217815 -51 1742;-6416780790989 -51 1743;1833102009071 -49 1744;-4865528549\
    087 -51 1745;3105434327957 -51 1746;27127658154301 -51 1747;14179558217397 -51 1748;-436429671\
    5057 -51 1749;7283877538307 -51 1750;582625406327 -51 1751;10468857842801 -51 1752;39811724111\
    75 -51 1753;-1456725067367 -48 1754;-1625531950251 -49 1755;-1855670973323 -50 1756;2004376787\
    303 -49 1757;10635958236079 -51 1758;9484618909551 -51 1759;7975102836349 -51 1760;52359150006\
    09 -50 1761;17953365153525 -51 1762;2080155453523 -49 1763;-1056210650829 -50 1764;-1597649674\
    61 -48 1765;-4455003006527 -51 1766;20618700763599 -51 1767;-5729479555625 -51 1768;5532251953\
    055 -51 1769;2842564857055 -51 1770;2935959922129 -49 1771;3978709255895 -50 1772;-36519213627\
    99 -51 1773;1164648467693 -51 1774;24380651813 -43 1775"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (13 : Fin 339) 13 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (13 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (13 : Fin 339)) 4503599627370496 true 13 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-3428016221843 -49 1776;127381388\
    8775 -49 1777;-9310104042143 -50 1778;2807679921 -41 1779;326489886485 -49 1780;-2421570115457\
    7 -51 1781;-6969390534399 -51 1782;-4236617148347 -50 1783;-10879723963179 -51 1784;-147924436\
    57813 -51 1785;-23592417128335 -51 1786;-5944402670931 -51 1787;-144966354599 -48 1747;-527020\
    1628857 -50 1748;-11057105851669 -51 1745;3971589773613 -50 1746;-4901077626297 -51 1749;99469\
    90360873 -51 1750;-1970908861191 -48 1753;17749664888891 -51 1754;69093593637 -47 1751;2016506\
    026267 -51 1752;-1515484910767 -49 1755;-12439313154377 -51 1756;3654459848259 -50 1757;-23335\
    97335353 -50 1758;-10350937263317 -50 1759;10838328970761 -51 1761;4980058132769 -51 1760;5370\
    838738695 -51 1762;-4013007069187 -51 1763;-4033963991093 -50 1765;1224916036693 -51 1764;7445\
    056192889 -51 1766;-11692195274613 -51 1767;-735075919195 -47 1768;-9176583373801 -50 1770;-13\
    0980016665 -48 1769;-3317479296447 -51 1771;-144080486877 -45 1773;-422286920075 -51 1772;-335\
    911798675 -48 1774;-1146617946937 -50 1775;-2536375655933 -50 1776;-13877026427299 -51 1777;-9\
    630978927607 -50 1779;4792550010801 -50 1778;9556368819043 -51 1780;2126509205135 -51 1781;-20\
    96125487007 -49 1783;-7649947778235 -51 1782;8927715990507 -50 1784;-2168394426633 -50 1785;-8\
    574690271297 -51 1786;-3624027122457 -51 1787;-1759098221307 -51 1788;-6428406860377 -51 1788;\
    4322546424535 -50 1789;3949342272719 -50 1790;7162667887421 -50 1790;1973265939641 -49 1791;65\
    08350754841 -50 1792;5794722684411 -51 1793;2990923267735 -49 1793"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (13 : Fin 339) 77 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (13 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (13 : Fin 339)) 4503599627370496 true 77 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "3598475408181 -51 1794;-61730\
    4583895 -47 1794;5415984165887 -50 1795;-480726088537 -50 1796;-5239778219767 -49 1797;407\
    6220420267 -51 1797;-13630218571179 -51 1798;-432708489445 -50 1799;-6121325304773 -51 180\
    0;1405661591167 -51 1800;237073342635 -47 1801;306155185645 -49 1801;6878468556935 -50 180\
    2;2084747838811 -51 1803;749977031023 -51 1803;-9695995459827 -50 1804;5148017128985 -51 1\
    805;8673819689435 -51 1806;11934246148897 -51 1807;296486678993 -51 1807;-3846771450651 -5\
    1 1808;376967121305 -47 1808;-1618627301337 -51 1809;-1045650059585 -51 1810;1372855031466\
    7 -51 1811;-12312786087037 -51 1811;4254957023511 -51 1812;-1570033405041 -51 1813;1310332\
    8882985 -51 1814;-234853425845 -48 1815;77562588257 -50 1815;-77455520909 -46 1816;-191112\
    7712967 -50 1817;-3125448778195 -51 1816;-24288138883 -45 1817;5963709114343 -51 1818;4268\
    398811283 -50 1819;22750586326855 -51 1820;2938397474881 -51 1821;4254361515449 -50 1820;5\
    476300871955 -50 1821;6432865422191 -51 1822;676358069887 -50 1823;-855306253351 -51 1824;\
    -2998620469619 -49 1825;4468260395899 -49 1826;-6554262303501 -50 1827;1781470614191 -51 1\
    827;96171082421 -49 1828;7888076309585 -51 1829;-6992881153667 -51 1830;-9347163226565 -5\
    1 1830;-2660438408459 -51 1831;6574525021621 -50 1832;-4382699582965 -50 1833;121592607507\
    7 -49 1834;-2977551018607 -51 1834;911202168583 -48 1835;-8155277038081 -51 1836;684805770\
    5773 -51 1836;8631084718469 -50 1837;2873243253711 -49 1838;807806037087 -51 1839;49055034\
    88973 -51 1840"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (13 : Fin 339) 141 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (13 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (13 : Fin 339)) 4503599627370496 true 141 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "188383229791 -51 1841;11752588702\
    505 -51 1841;2334178016281 -49 1842;-20618536050997 -51 1843;17006021146963 -51 1844;-55450664\
    82341 -50 1844;-13860347742319 -51 1845;1855364111037 -48 1846;-2292829315241 -48 1847;2571894\
    62519 -49 1848;-12617249974265 -51 1849;7714172026709 -51 1850;-2357240887769 -51 1851;1855457\
    782347 -49 1852;3495235596173 -50 1853;6539978758283 -51 1854;25568173891213 -51 1855;62392848\
    61747 -49 1856;2722482048285 -49 1857;247920948875 -48 1858;-131008472085 -50 1859;-1656956867\
    145 -51 1860;-1908786922055 -51 1861;2118115503159 -51 1862;-3719323284791 -51 1863;-119559651\
    60643 -51 1864;-123499554673 -44 1865;6746420231341 -51 1866;-584463724241 -51 1867;2637317885\
    275 -50 1868;16797209797027 -51 1869;2344726245457 -50 1870;2222431765773 -50 1871;26437663308\
    3 -51 1872;-7884212302321 -50 1873;-1213118027903 -51 1874;-14588071165021 -51 1875;2122365262\
    057 -49 1876;-11753847316469 -51 1877;2876770075351 -51 1878;-9310010876535 -51 1879;-28473326\
    05451 -49 1880;-4474989129573 -51 1881;4240516709843 -51 1882;1145738928459 -50 1883;109275489\
    33841 -51 1884;-597041314463 -47 1885;12208597081867 -51 1886;-6944245299663 -51 1887;25711834\
    14371 -51 1888;-3421939603725 -50 1850;875901939643 -51 1849;-13799561469377 -51 1851;48133956\
    1415 -51 1853;-7688799119529 -51 1852;10989821901783 -51 1854;6841482441721 -50 1855;185650856\
    69727 -51 1856;-1412501025619 -49 1857;8107120812435 -50 1859;5477277616363 -50 1858;109697189\
    86497 -51 1860;-948517119925 -51 1861;10381888691969 -50 1863"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (13 : Fin 339) 205 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (13 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (13 : Fin 339)) 4503599627370496 true 205 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-17649851722803 -51 1862;17123787\
    5297 -46 1864;-105198610979 -51 1865;-5674066784617 -51 1866;2121086518697 -50 1867;-762503880\
    917 -51 1869;-6395478935101 -51 1868;924156766977 -51 1870;1381279900493 -50 1872;-38476144362\
    03 -51 1871;2521948193397 -50 1873;8168776849075 -50 1874;546264705793 -48 1875;3429220576313 \
    -51 1876;-1360475402187 -48 1877;1616795777625 -51 1879;1518561689463 -50 1878;-4690585196301 \
    -51 1880;-8603689122999 -51 1881;123739940197 -51 1883;22337394280319 -51 1882;12448519263349 \
    -51 1884;470581723941 -47 1885;6141317834647 -51 1886;-4475421999575 -51 1887;759128841965 -4\
    6 1888;9017609176499 -51 1889;-14442662088191 -50 1889;-2827455056073 -51 1890;-946182213395 -\
    48 1891;-10760202353923 -51 1891;-1621884166367 -48 1892;962216959531 -50 1893;-239234862213 -\
    49 1894;-7797876030079 -51 1894;-38113100706235 -51 1895;-10561042528253 -51 1896;-90182898839\
    57 -51 1896;11861776509015 -51 1897;-8340367185355 -50 1898;16920943586955 -51 1899;5249894130\
    857 -51 1899;5535869597747 -50 1900;-322763975633 -45 1901;-1749487516523 -50 1902;-9393901901\
    803 -51 1902;6798457662235 -51 1903;-396268821517 -49 1904;4906255368315 -51 1904;701101502966\
    9 -51 1905;1933716067755 -49 1906;1530281125745 -48 1906;1733641453009 -51 1907;8633248592699 \
    -50 1908;-5139088943353 -49 1909;-1301708087899 -50 1910;724516570107 -49 1910;742959326675 -4\
    9 1911;1930573441217 -50 1912;6549977662415 -51 1912;-1511986900135 -48 1913;17489908254301 -5\
    1 1914;1051545705693 -50 1915;-6214961208909 -51 1915"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (13 : Fin 339) 269 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (13 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (13 : Fin 339)) 4503599627370496 true 269 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "-6168039096825 -51 1916;545905635\
    3149 -50 1917;-21944618146485 -51 1918;-1177876264455 -49 1919;688578330293 -49 1919;635266000\
    8705 -51 1920"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (13 : Fin 339) 333 6 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (13 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (13 : Fin 339)) 4503599627370496 true 333 6 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "6352660008705 -51 1920;-2\
    44648967081 -48 1919;-21944618146485 -51 1918;5459056353149 -50 1917;-6168039096825 -51 19\
    16;-4111869797523 -51 1915;17489908254301 -51 1914;-1511986900135 -48 1913;10411124544849 \
    -51 1912;742959326675 -49 1911;147325052315 -50 1910;-5139088943353 -49 1909;863324859269\
    9 -50 1908;1733641453009 -51 1907;4994278319245 -49 1906;7011015029669 -51 1905;3321180082\
    247 -51 1904;6798457662235 -51 1903;-12892876934849 -51 1902;-322763975633 -45 1901;553586\
    9597747 -50 1900;5542709429453 -49 1899;-8340367185355 -50 1898;11861776509015 -51 1897;-9\
    789666206105 -50 1896;-38113100706235 -51 1895;-8754815478931 -51 1894;962216959531 -50 18\
    93;-1621884166367 -48 1892;-18329660061083 -51 1891;-2827455056073 -51 1890;-1986771499988\
    3 -51 1889;26863306357251 -51 1888;-5709833649619 -50 1887;9174957458257 -50 1886;-6322979\
    5261 -46 1885;11688034098595 -50 1884;2415217797115 -51 1883;13288955495081 -50 1882;-3269\
    669563143 -49 1881;-16079915618105 -51 1880;-3846607549455 -50 1879;5913893454277 -51 1878\
    \x3b-22637650533965 -51 1877;11918681624541 -51 1876;-10217953518677 -51 1875;151244356702\
    47 -51 1874;-1340566027231 -48 1873;3026936434069 -51 1872;597249095343 -51 1871;561360925\
    7891 -51 1870;8017352958055 -50 1869;-1120843164551 -51 1868;3657709313153 -51 1867;268088\
    361681 -49 1866;-15913141609123 -51 1865;-6476353151139 -51 1864;17044454099147 -51 1863;-\
    3882934054911 -49 1862;-714326010495 -49 1861;1164095264919 -48 1860;3988056170175 -49 185\
    9;6468961411863 -50 1858;654990511333 -48 1857;43522225116715 -51 1856;39251138774655 -51 \
    1855;8764900330033 -50 1854;7471810753761 -51 1853;-266967990141 -51 1852;-8078401178573 -\
    50 1851;870292819259 -51 1850;-5870674017311 -50 1849;257189462519 -49 1848;-229282931524\
    1 -48 1847;1855364111037 -48 1846;-13860347742319 -51 1845;5915888182281 -51 1844;-2061853\
    6050997 -51 1843;2334178016281 -49 1842;1492621491537 -48 1841;4905503488973 -51 1840;8078\
    06037087 -51 1839;2873243253711 -49 1838;8631084718469 -50 1837;-326804833077 -49 1836;911\
    202168583 -48 1835;1886153281701 -51 1834;-4382699582965 -50 1833;6574525021621 -50 1832;-\
    2660438408459 -51 1831;-2042505547529 -48 1830;7888076309585 -51 1829;96171082421 -49 1828\
    \x3b-11327053992811 -51 1827;4468260395899 -49 1826;-2998620469619 -49 1825;-855306253351 \
    -51 1824;676358069887 -50 1823;6432865422191 -51 1822;13890999218791 -51 1821;312593093577\
    53 -51 1820;4268398811283 -50 1819;5963709114343 -51 1818;-2688348157223 -50 1817;-5604025\
    447283 -51 1816;-861851115123 -50 1815;13103328882985 -51 1814;-1570033405041 -51 1813;425\
    4957023511 -51 1812;707882113815 -50 1811;-1045650059585 -51 1810;-1618627301337 -51 1809;\
    2184702490229 -51 1808;6115366413945 -50 1807;8673819689435 -51 1806;5148017128985 -51 180\
    5;-9695995459827 -50 1804;1417362434917 -50 1803;6878468556935 -50 1802;1254448556185 -49 \
    1801;-2357831856803 -50 1800;-432708489445 -50 1799;-13630218571179 -51 1798;-168828924588\
    01 -51 1797;-480726088537 -50 1796;5415984165887 -50 1795;-6278397934139 -51 1794;17758415\
    755351 -51 1793;6508350754841 -50 1792;1973265939641 -49 1791;2778002540035 -48 1790;43225\
    46424535 -50 1789;-2046876270421 -49 1788;-2392107448347 -49 1787;-2010444212477 -47 1786;\
    -19129232511079 -51 1785;6975708017835 -51 1784;-8428868122361 -50 1783;-7309669156317 -5\
    0 1782;-11044595974721 -50 1781;10862328364983 -51 1780;-8193446808055 -50 1779;-225877701\
    5671 -49 1778;-8781770872199 -51 1777;-9392408099619 -50 1776;1974105485127 -50 1775;-1522\
    645921707 -51 1774;-12873072522927 -51 1773;7535131591715 -51 1772;8426360392069 -51 1771;\
    -15510601890547 -51 1770;4484411819735 -51 1769;-17490694262745 -51 1768;4463252744493 -5\
    0 1767;1495026593181 -50 1766;-4673023860937 -50 1765;-887505264965 -51 1764;430761474490\
    5 -51 1763;5831050973055 -49 1762;21310158971979 -51 1761;6477580484559 -50 1760;-11217255\
    617083 -51 1759;5968763565373 -51 1758;7663213422865 -50 1757;-16150655101023 -51 1756;-15\
    70508430509 -48 1755;6095864349955 -51 1754;-11786098478353 -51 1753;3121340967267 -49 175\
    2;1688122904519 -51 1751;4307716974795 -49 1750;-4632687170677 -50 1749;3639154959683 -51 \
    1748;25967927317509 -51 1747;11048613875183 -51 1746;-3980658600189 -49 1745;183310200907\
    1 -49 1744;-6416780790989 -51 1743;-14724095217815 -51 1742;10163771577665 -51 1741;-14299\
    25187629 -47 1740;-18396725408721 -51 1739;-1384092362499 -47 1738;15109560035217 -51 1737\
    \x3b12759591195227 -51 1736;5407223786747 -50 1735;4746594973705 -51 1734;-16798341777125 \
    -51 1733;16740177218779 -50 1732;568506207219 -48 1731;4191317407881 -51 1730;-22648791660\
    459 -51 1729;5147072947421 -51 1728;3552528224427 -51 1727;-12210673380093 -50 1726;347490\
    011095 -49 1725;6699731760665 -49 1724;-131778472391 -51 1538;14817303499309 -51 1339;-446\
    8641636349 -50 1019;-1051254552545 -48 691"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-21944618146485 -51 50265423;-6168039\
    096825 -51 50265421;-4111869797523 -51 50265419;-1511986900135 -48 50265386;1041112454484\
    9 -51 50265322;6352660008705 -51 50265226;-244648967081 -48 50265162;5459056353149 -50 502\
    65130;17489908254301 -51 50265098;-5139088943353 -49 50264399;1733641453009 -51 50264397;4\
    994278319245 -49 50264395;7011015029669 -51 50264362;3321180082247 -51 50264298;7429593266\
    75 -49 50264202;147325052315 -50 50264138;8633248592699 -50 50264106;-322763975633 -45 502\
    63215;5535869597747 -50 50263213;5542709429453 -49 50263211;6798457662235 -51 50263178;118\
    61776509015 -51 50263173;-12892876934849 -51 50263114;-9789666206105 -50 50263109;-8340367\
    185355 -50 50263045;962216959531 -50 50262191;-1621884166367 -48 50262189;-18329660061083 \
    -51 50262187;-38113100706235 -51 50262154;-2827455056073 -51 50262149;-8754815478931 -51 5\
    0262090;-19867714999883 -51 50262085;9174957458257 -50 50066607;11688034098595 -50 5006660\
    5;2415217797115 -51 50066604;13288955495081 -50 50066603;26863306357251 -51 50066601;-5709\
    833649619 -50 50066599;-63229795261 -46 50066598;-16079915618105 -51 50066565;-38466075494\
    55 -50 50066533;5913893454277 -51 50066501;-3269669563143 -49 50066437;-10217953518677 -5\
    1 50065583;-1340566027231 -48 50065581;3026936434069 -51 50065580;597249095343 -51 5006557\
    9;-22637650533965 -51 50065577;11918681624541 -51 50065575;15124435670247 -51 50065574;561\
    3609257891 -51 50065541;8017352958055 -50 50065509;-1120843164551 -51 50065477;-1591314160\
    9123 -51 50001071;-6476353151139 -51 50001069;17044454099147 -51 50001068;-3882934054911 -\
    49 50001067;3657709313153 -51 50001065;268088361681 -49 50001063;1164095264919 -48 5000102\
    9;3988056170175 -49 50000997;6468961411863 -50 50000965;-714326010495 -49 50000901;3925113\
    8774655 -51 50000047;8764900330033 -50 50000045;7471810753761 -51 50000044;-266967990141 -\
    51 50000043;654990511333 -48 50000041;43522225116715 -51 50000039;-8078401178573 -50 50000\
    005;870292819259 -51 49999973;-5870674017311 -50 49999941;-2292829315241 -48 49935535;-138\
    60347742319 -51 49935533;5915888182281 -51 49935531;257189462519 -49 49935529;185536411103\
    7 -48 49935526;2334178016281 -49 49935493;1492621491537 -48 49935429;-20618536050997 -51 4\
    9935365;807806037087 -51 49934511;8631084718469 -50 49934509;-326804833077 -49 49934507;49\
    05503488973 -51 49934505;2873243253711 -49 49934502;911202168583 -48 49934469;188615328170\
    1 -51 49934405;6574525021621 -50 49869999;-2660438408459 -51 49869997;-2042505547529 -48 4\
    9869995;-4382699582965 -50 49869993;96171082421 -49 49869957;-11327053992811 -51 49869893;\
    7888076309585 -51 49869829;-2998620469619 -49 49868975;676358069887 -50 49868973;138909992\
    18791 -51 49868971;4468260395899 -49 49868969;4268398811283 -50 49868933;-2688348157223 -5\
    0 49868869;13103328882985 -51 49804463;4254957023511 -51 49804461;707882113815 -50 4980445\
    9;-861851115123 -50 49804455;-1570033405041 -51 49804454;-1618627301337 -51 49804421;21847\
    02490229 -51 49804357;-1045650059585 -51 49804293;8673819689435 -51 49803407;611536641394\
    5 -50 49803403;-9695995459827 -50 49803402;1417362434917 -50 49803399;5148017128985 -51 49\
    803398;6878468556935 -50 49803397;1254448556185 -49 49803332;-432708489445 -50 49738927;-1\
    3630218571179 -51 49738925;-16882892458801 -51 49738923;-2357831856803 -50 49738919;541598\
    4165887 -50 49738885;-6278397934139 -51 49738821;-480726088537 -50 49738757;6508350754841 \
    -50 49737871;17758415755351 -51 49737867;1973265939641 -49 49737866;2778002540035 -48 4973\
    7863;4322546424535 -50 49737861;-2046876270421 -49 49737796;-21944618146485 -51 49280175;-\
    6168039096825 -51 49280173;-4111869797523 -51 49280171;6352660008705 -51 49280169;-2446489\
    67081 -48 49280167;5459056353149 -50 49280166;-1511986900135 -48 49280133;10411124544849 -\
    51 49280069;17489908254301 -51 49280005;-5139088943353 -49 49279151;4705478759709 -51 4927\
    9145;10135881690805 -50 49279143;8633248592699 -50 49279142;7011015029669 -51 49279109;332\
    1180082247 -51 49279045;-322763975633 -45 49214639;5535869597747 -50 49214637;554270942945\
    3 -49 49214635;6798457662235 -51 49214633;-12892876934849 -51 49214631;11861776509015 -51 \
    49214597;-9789666206105 -50 49214533;-8340367185355 -50 49214469;962216959531 -50 49213615\
    \x3b-51088174037171 -51 49213609;-13542237770007 -50 49213607;-2827455056073 -51 49213573;\
    -19867714999883 -51 49213509;-2010444212477 -47 45611151;-2392107448347 -49 45611147;69757\
    08017835 -51 45611146;-8428868122361 -50 45611144;-7309669156317 -50 45611143;-19129232511\
    079 -51 45611142;10862328364983 -51 45611141;-8193446808055 -50 45611108;-2258777015671 -4\
    9 45611076;-11044595974721 -50 45611044;-9392408099619 -50 45609103;-8781770872199 -51 456\
    09099;-1522645921707 -51 45609098;-12873072522927 -51 45609096;7535131591715 -51 45609095;\
    1974105485127 -50 45609094;8426360392069 -51 45609093;-15510601890547 -51 45609060;4484411\
    819735 -51 45609028;4463252744493 -50 45545615;-17490694262745 -51 45545611;1495026593181 \
    -50 45545610;-4673023860937 -50 45545608;-887505264965 -51 45545607;5831050973055 -49 4554\
    5605;21310158971979 -51 45545572;6477580484559 -50 45545540;4307614744905 -51 45545508;596\
    8763565373 -51 45543567;-11217255617083 -51 45543563;-16150655101023 -51 45543562;60958643\
    49955 -51 45543560;3121340967267 -49 45543559;4307716974795 -49 45543557;3639154959683 -5\
    1 45543524;11048613875183 -51 45543492;45213221273765 -51 45086893;-5709833649619 -50 4508\
    6891;25791285994305 -51 45086888;12277278770905 -50 45086886;-23773130717015 -51 45086821;\
    -7164784798295 -51 45086757;-22637650533965 -51 45082799;-10217953518677 -51 45082797;1191\
    8681624541 -51 45082795;3026936434069 -51 45082793;-1340566027231 -48 45082792;15124435670\
    247 -51 45082791;597249095343 -51 45082790;8017352958055 -50 45082757;5613609257891 -51 45\
    082725;-1120843164551 -51 45082661;3657709313153 -51 44954799;17044454099147 -51 44954797;\
    -6476353151139 -51 44954795;-15913141609123 -51 44954793;268088361681 -49 44954792;-388293\
    4054911 -49 44954790;3988056170175 -49 44954757;-714326010495 -49 44954725;1164095264919 -\
    48 44954693;6468961411863 -50 44954629;654990511333 -48 44946607;7471810753761 -51 4494660\
    5;8764900330033 -50 44946603;39251138774655 -51 44946601;43522225116715 -51 44946600;-2669\
    67990141 -51 44946598;870292819259 -51 44946565;-8078401178573 -50 44946501;-587067401731\
    1 -50 44946437;1833102009071 -49 43513999;-14724095217815 -51 43513994;10163771577665 -51 \
    43513991;-6416780790989 -51 43513990;-18396725408721 -51 43513989;-1384092362499 -47 43513\
    924;-1429925187629 -47 43513892;15109560035217 -51 43511951;-131778472391 -51 43511946;540\
    7223786747 -50 43511942;4746594973705 -51 43511941;-4468641636349 -50 43511878;16740177218\
    779 -50 43511876;4191317407881 -51 43448367;5147072947421 -51 43448362;-12210673380093 -5\
    0 43448359;6699731760665 -49 43448356;-4328469167963 -49 42989741;3449226664129 -50 429897\
    34;659147946423 -51 42989605;807806037087 -51 42973359;4905503488973 -51 42973357;28732432\
    53711 -49 42973353;-326804833077 -49 42973351;8631084718469 -50 42973350;1886153281701 -5\
    1 42973253;911202168583 -48 42973221;11379626652739 -51 40892587;4254957023511 -51 4089258\
    5;-154269177411 -51 40892582;-1618627301337 -51 40892549;284763107661 -49 40892453;6115366\
    413945 -50 40884396;8673819689435 -51 40884395;-9695995459827 -50 40884393;5148017128985 -\
    51 40884392;1417362434917 -50 40884390;6878468556935 -50 40884357;1254448556185 -49 408842\
    61;-2357831856803 -50 40630444;-432708489445 -50 40630443;-13630218571179 -51 40630441;-16\
    882892458801 -51 40630438;5415984165887 -50 40630405;-480726088537 -50 40630373;-627839793\
    4139 -51 40630309;17758415755351 -51 40622252;6508350754841 -50 40622251;1973265939641 -4\
    9 40622249;2778002540035 -48 40622246;4322546424535 -50 40622213;-2046876270421 -49 406221\
    17;6574525021621 -50 40498351;-2042505547529 -48 40498347;-4382699582965 -50 40498345;-266\
    0438408459 -51 40498342;7888076309585 -51 40498309;-11327053992811 -51 40498245;9617108242\
    1 -49 40498181;-2998620469619 -49 40481967;13890999218791 -51 40481963;4468260395899 -49 4\
    0481961;676358069887 -50 40481958;-2688348157223 -50 40481861;4268398811283 -50 40481797;-\
    10433884298255 -49 7338155;6975708017835 -51 7338153;-35986968755801 -51 7338151;-73096691\
    56317 -50 7338150;10862328364983 -51 7338117;-2404755347847 -47 7338053;-2258777015671 -4\
    9 7338021;-8781770872199 -51 7329964;-9392408099619 -50 7329963;-1522645921707 -51 7329961\
    \x3b1974105485127 -50 7329960;-12873072522927 -51 7329959;7535131591715 -51 7329958;842636\
    0392069 -51 7329925;-15510601890547 -51 7329861;4484411819735 -51 7329829;1495026593181 -5\
    0 7074988;-4673023860937 -50 7074987;-17490694262745 -51 7074985;4463252744493 -50 7074983\
    \x3b-887505264965 -51 7074982;4307614744905 -51 7074949;5831050973055 -49 7074917;21310158\
    971979 -51 7074885;6477580484559 -50 7074821;-16150655101023 -51 7058604;6095864349955 -5\
    1 7058603;-11217255617083 -51 7058601;5968763565373 -51 7058599;3121340967267 -49 7058598;\
    4307716974795 -49 7058533;3639154959683 -51 7058501;11048613875183 -51 7058437;18331020090\
    71 -49 3143851;-5285219002201 -49 3143848;10163771577665 -51 3143846;-41275528410785 -51 3\
    143781;-1384092362499 -47 3143717;15109560035217 -51 3127467;5407223786747 -50 3127465;-13\
    1778472391 -51 3127401;4746594973705 -51 3127397;-4468641636349 -50 3127337;1674017721877\
    9 -50 3127333;4191317407881 -51 2619531;5147072947421 -51 2619528;-12210673380093 -50 2619\
    526;6699731760665 -49 2619525;-22648791660459 -51 27023243024039936;12759591195227 -51 270\
    23243024011264;7663213422865 -50 27023243024007232;-855306253351 -51 27023243024007176;355\
    2528224427 -51 27023243019845632;14817303499309 -51 27023243019816960;-1570508430509 -48 2\
    7023243019812928;6432865422191 -51 27023243019812872;347490011095 -49 27023243015651328;-1\
    051254552545 -48 27023243015622656;1688122904519 -51 27023243015619072;-11786098478353 -5\
    1 27023243015618624;31259309357753 -51 27023243015618568;-16798341777125 -51 2702324294641\
    6640;-4632687170677 -50 27023242946412608;5963709114343 -51 27023242946412552;56850620721\
    9 -48 27023242812198912;-3980658600189 -49 27023242812195328;25967927317509 -51 2702324281\
    2194880;-5604025447283 -51 27023242812194824"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 13 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ)
    orbit (13 : Fin 339) 13 326 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (13 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (13 : Fin 339) 13 64 262 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (13 : Fin
      339) 77 64 198 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (13 : Fin
      339) 141 64 134 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (13 : Fin
      339) 205 64 70 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (13 : Fin
      339) 269 64 6 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq, part320_eq]

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 13 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 13 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows013Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows014Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 14 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "10209319372257 -51 1921;-13677326\
    28205 -49 1922;5384414436597 -50 1923;1335911124069 -50 1924;11447241113007 -51 1925;122631057\
    3401 -48 1926;-475821606629 -47 1927;-3709376947223 -51 1928;-1368863059115 -49 1929;-96081470\
    8461 -49 1930;-1761443090235 -50 1931;-19124203693063 -51 1932;-2515854454043 -50 1933;1811287\
    752079 -50 1934;600199038929 -49 679;-9997301096009 -51 1009;-38479383869 -49 681;-35302023447\
    89 -51 1011;-3045930388871 -50 1333;-7945267341951 -51 1533;2220629121095 -49 1731;46963145345\
    15 -51 1935;4677035824313 -51 1936;1181413652601 -50 1937;4105406108693 -51 1938;-147574681281\
    27 -51 1939;-7105810522793 -50 1940;-4365584054491 -51 1941;2052621049043 -49 1942;-4860283728\
    23 -49 1943;-4366917036653 -50 1944;1477905895761 -51 1945;1735120844729 -51 1946;101917804968\
    33 -51 1947;250385483203 -49 1948;2369017717973 -50 1949;-1326389392537 -49 1950;1325536705740\
    7 -51 1951;2447525909193 -51 1952;909650095439 -48 1953;-2353945775775 -51 1954;534202030223 -\
    49 1955;-6310602686209 -51 1956;2530879370799 -50 1957;3714309125411 -50 1958;103582756721 -4\
    7 1959;400318944987 -50 1960;1776814153543 -50 1961;-4833762937487 -50 1962;-2557764606431 -5\
    1 1963;-109768061283 -50 1964;6231682512293 -51 1965;15612712701237 -51 1966;5978662163007 -5\
    0 1967;3784906881685 -51 1968;246707568025 -46 1969;-1306522463899 -50 1970;-9708582896253 -5\
    1 1971;-50409910211 -44 1972;-15232861348965 -51 1973;4244023195093 -51 1974;1484230715401 -4\
    8 1975;-8666263212367 -51 1976;-2899369423441 -50 1977"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (14 : Fin 339) 14 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (14 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (14 : Fin 339)) 4503599627370496 true 14 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-2539810936213 -50 1978;63659\
    88304337 -51 1979;-9401336886083 -51 1980;-70036779075 -46 1981;1340180666489 -48 1982;143\
    6506703835 -50 1983;1244167323259 -51 1984;580647473999 -51 1985;2944716644845 -51 1986;-2\
    973591135339 -50 1987;-4371321564087 -51 1988;-10495542132997 -51 1989;796104618367 -51 19\
    90;3976704807955 -51 1991;3491676867695 -51 1992;-3603391400385 -51 1993;-920457847023 -4\
    9 1994;7930805994563 -51 1995;93676637251 -46 1996;398322189533 -48 1997;-8016351608355 -5\
    1 1998;-8975448766061 -51 1999;6250521148395 -51 2000;2760910201549 -50 2001;107575707804\
    5 -50 2002;-5543875562659 -51 2003;631039771043 -49 2004;630257379061 -50 2005;64903734803\
    81 -51 2006;-4267733702279 -50 2007;-1259874991977 -50 2008;-2025528379511 -51 2009;-68660\
    7671861 -50 2010;1859493708039 -51 2011;-2052219710921 -51 2012;-676479203149 -50 2013;139\
    0450902737 -50 2014;7490529238099 -51 2015;448657019209 -49 2016;-594933580311 -49 2017;-2\
    771680832539 -51 2018;6048604915925 -51 2019;-995699107297 -51 2020;792171162085 -49 2021;\
    719724474153 -50 2022;3169798641975 -51 2023;-752712206541 -51 2024;-832293765875 -50 2025\
    \x3b-4183715729189 -51 2026;-907467805351 -50 2027;-3161226757291 -51 2028;3249343406693 -\
    50 2029;3581648495471 -51 2030;2619740574885 -50 2031;51820824389 -50 2032;614701270911 -4\
    9 2033;14435053663707 -51 2034;-79426870517 -46 2035;-7501386273901 -51 2036;345466096827 \
    -48 2037;-10345058612957 -51 2038;-10960594701055 -51 2039;-7506883907825 -51 2040;-224826\
    9906755 -50 2041"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (14 : Fin 339) 78 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (14 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (14 : Fin 339)) 4503599627370496 true 78 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "7945335250717 -51 2042;5620833195\
    251 -50 2043;-7528901382263 -51 2044;2200994671631 -49 2045;2382584733901 -49 2046;96230757564\
    55 -51 2047;6905749077003 -51 2048;8830785016365 -51 2049;1051760197039 -49 2050;-116871283171\
    9 -49 2051;788790511469 -50 2052;-983252933451 -51 2053;-6515092788979 -51 2054;358004078211 -\
    47 2055;-560597101991 -51 2056;820119765463 -50 2057;984864962913 -49 2058;-146259966837 -49 2\
    059;2563564713071 -51 2060;-2640834550201 -50 2061;-4194820602679 -51 2062;2410230377201 -51 2\
    063;216374892303 -50 2064;1299311836915 -49 2065;-63726703619 -48 2066;3175918240595 -51 2067;\
    -609551096835 -50 2068;-2706612303781 -50 2069;-633810685305 -50 2070;181127313945 -50 2071;40\
    43818547657 -50 2072;10626394187451 -51 2073;1396974238469 -48 2074;-1446552603753 -51 2075;-6\
    47745724761 -50 2076;7735785572173 -50 2077;42905942335 -47 2078;2326758764905 -51 2079;-12380\
    429006887 -51 2080;6011674485597 -50 2081;-7196888408651 -51 2082;-2416631905185 -51 2083;1682\
    632444613 -51 2084;-11639338009365 -51 2085;15150954956339 -51 2086;1305291460031 -48 2087;-82\
    0376696693 -51 2088;-2517719075563 -49 2089;1097648940285 -51 2090;130729607101 -46 2091;-1038\
    81281141 -50 2092;8146119321037 -51 2093;1513608793031 -50 2094;-2274884696559 -51 2095;867212\
    0420377 -51 2096;52862560241 -51 2097;-16924486235 -46 2098;-578335426247 -50 2099;96377161160\
    3 -50 2100;-8642570844475 -51 2101;-4636525224099 -51 2102;-7091162919641 -51 2103;36632227068\
    73 -51 2104;-9112599480569 -51 2105"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (14 : Fin 339) 142 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (14 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (14 : Fin 339)) 4503599627370496 true 142 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "2489627718269 -51 2106;2254204420\
    681 -51 2107;6416003535251 -51 2108;-3227512753495 -51 2109;-1169982545927 -48 2110;-921621221\
    167 -50 2111;-3193540325057 -51 2112;-3550084899367 -49 2113;-2304040455753 -50 2114;-16510720\
    099789 -51 2115;-256680442389 -51 2116;-7686070543589 -51 2117;-586868070919 -50 2118;76055104\
    91889 -51 2119;-3903947063567 -50 2120;-5618183070463 -51 2121;-2601900359767 -51 2122;-237143\
    6239661 -51 2123;-8266923352573 -51 2124;3690642810601 -50 2125;-154404558635 -51 2126;-645415\
    0985601 -51 2127;2904606832855 -50 2128;2510779251063 -51 2129;5812341349557 -51 2130;17561101\
    23961 -51 2131;315068454281 -46 2132;-2231205212007 -50 2133;9828848638941 -51 2134;3511925216\
    75 -48 2135;353236962067 -48 2136;8038182411805 -51 2137;792740308235 -51 2138;-984761580105 -\
    51 2139;-1510901694751 -51 2140;2676537833743 -50 2141;2075969433985 -51 2142;-3787942753459 -\
    51 2143;-1061060156461 -50 2144;2617491329313 -51 2145;288420324465 -47 2146;-361606283385 -4\
    8 2147;-1117987978331 -51 2148;1554938771209 -50 2149;-960284839947 -48 2150;1702344268669 -4\
    9 2151;1603773652591 -50 2152;6356319654813 -51 2153;5202589612533 -51 2154;4896332139729 -50 \
    2155;-4215673418055 -51 2156;-11316132196021 -51 2157;5584248102375 -49 2158;-1217773592681 -5\
    1 2159;152871614403 -47 2160;853846602349 -50 2161;14555732672151 -51 2162;1163433445859 -50 2\
    163;3798445094671 -51 2164;3260600207071 -50 2165;-9661038160547 -51 2166;-1649398754707 -50 2\
    167;-21928568439 -43 2168;11010158791 -51 2169"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (14 : Fin 339) 206 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (14 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (14 : Fin 339)) 4503599627370496 true 206 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-164810162491 -48 2170;-520778614\
    3731 -51 2171;-7056086641857 -51 2172;775489137501 -51 2173;-584547988625 -51 2174;-1842530770\
    619 -49 2175;-1090830864685 -49 2176;-6617979352747 -51 2177;-2261208491275 -51 2178;802353755\
    4301 -50 2179;-650397991529 -51 2180;-1874834396201 -50 2181;3513359277095 -49 2182;8962465572\
    63 -51 2183;5522051272251 -50 2184;-7194641297409 -51 2185;292527462719 -49 2186;-392785840428\
    3 -50 2187;-9319386397243 -51 2188;-1252492474005 -49 2189;7878980387247 -51 2190;56846125183\
    3 -48 2191;-472599488115 -48 2192;-641593645507 -49 2193;4826301239313 -49 2194;-103261145297\
    5 -49 2195;50786708799 -48 2196;-2864471313587 -49 2197;-7325594065849 -51 2198;972821449487 -\
    51 2199;695904634075 -48 2200;714827809861 -48 2201;-1118895617713 -48 2202;4336633552831 -51 \
    2203;-389577124071 -48 2204;-2837788872165 -50 2205;-2391090505263 -51 2206;-13517670862609 -5\
    1 2207;-8219518737981 -51 2208;5287172320997 -51 2209;3555986388585 -50 2210;-9051519944697 -5\
    1 2211;-14434896757941 -51 2212;-2212877031479 -51 2213;4782112005121 -51 2214;-3170403244763 \
    -51 2215;-10505981447751 -51 2216;4288188661629 -50 2217;4030167358533 -51 2218;2594084370075 \
    -51 2219;2710437185227 -50 2220;-1058752794751 -49 2221;135310963533 -49 2222;2729412680107 -5\
    1 2223;2212939246395 -51 2224;-6010873757221 -51 2225;4456687914949 -49 2226;4884053904365 -5\
    1 2227;5156309325261 -51 2228;-1144043841389 -49 2229;143467615037 -49 2230;1604059858231 -50 \
    2231;2190639214253 -50 2232;6896286022685 -51 2233"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (14 : Fin 339) 270 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (14 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (14 : Fin 339)) 4503599627370496 true 270 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "-2220384853457 -51 2234;-76902803\
    8747 -50 2235;-3702938143453 -50 2236;2734977338015 -51 2237;-3620194128325 -51 2238"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (14 : Fin 339) 334 5 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (14 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (14 : Fin 339)) 4503599627370496 true 334 5 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-769028038747 -50 27039119511126528;-\
    1144043841389 -49 27039119509029376;5156309325261 -51 27039119506932224;4884053904365 -51 \
    27039119504835072;6896286022685 -51 27039119502737920;2190639214253 -50 27039119500640768;\
    1604059858231 -50 27039119498543616;-3620194128325 -51 27039119364325888;2734977338015 -5\
    1 27039119232205312;-3702938143453 -50 27039119230108160;143467615037 -49 2703911910218547\
    2;-2220384853457 -51 27039119095890432;-9051519944697 -51 27039115079843848;-1351767086260\
    9 -51 27039115075649600;-3170403244763 -51 27039115075649544;3555986388585 -50 27039115073\
    552392;5287172320997 -51 27039115065163784;4030167358533 -51 27039114945626113;44566879149\
    49 -49 27039114939335168;-2391090505263 -51 27039114939334720;4782112005121 -51 2703911493\
    9334664;4288188661629 -50 27039114939334657;-6010873757221 -51 27039114937237505;-10587527\
    94751 -49 27039114930946560;-2837788872165 -50 27039114930946112;-2212877031479 -51 270391\
    14930946056;-10505981447751 -51 27039114930946049;2710437185227 -50 27039114928849408;2212\
    939246395 -51 27039114928848897;2594084370075 -51 27039114926751745;-8219518737981 -51 270\
    39114807218176;-14434896757941 -51 27039114796728328;135310963533 -49 27039114792534528;27\
    29412680107 -51 27039114792534017;-472599488115 -48 27036986858541056;4826301239313 -49 27\
    036986856443904;-641593645507 -49 27036986852249600;292527462719 -49 27036986850152448;552\
    2051272251 -50 27036986848055296;7878980387247 -51 27036986841763840;-9319386397243 -51 27\
    036986839666688;5202589612533 -51 27036986724323328;1603773652591 -50 27036986722226176;63\
    56319654813 -51 27036986718031872;-7194641297409 -51 27036986715963392;2617491329313 -51 2\
    7036986715934720;-3927858404283 -50 27036986713866240;288420324465 -47 27036986713837568;-\
    361606283385 -48 27036986711740416;-1061060156461 -50 27036986709643264;-950046176801 -50 \
    27036986707546112;-195911794057 -47 27036986705448960;1702344268669 -49 27036986703351808;\
    -1117987978331 -51 27036986701254656;775489137501 -51 27036847808974848;-21928568439 -43 2\
    7036847806906368;-164810162491 -48 27036847672688640;-7056086641857 -51 27036847339212800;\
    896246557263 -51 27036847339209216;3798445094671 -51 27036847337144320;-584547988625 -51 2\
    7036847337112064;-1090830864685 -49 27036847332917760;3513359277095 -49 27036847328723008;\
    -6617979352747 -51 27036847322432000;-5207786143731 -51 27036847272103936;-1649398754707 -\
    50 27036847270035456;-1874834396201 -50 27036847261614144;-650397991529 -51 27036847255323\
    136;1260894704927 -50 27036847204995072;-9661038160547 -51 27036847202926592;-223120521200\
    7 -50 27036847202897920;5812341349557 -51 27036847198703616;-6454150985601 -51 27036847196\
    606464;3690642810601 -50 27036847194509312;-1842530770619 -49 27036847194505280;-154404558\
    635 -51 27036847190315008;315068454281 -46 27036847188217856;8023537554301 -50 27036847188\
    214272;1756110123961 -51 27036847186120704;2904606832855 -50 27036847184023552;32606002070\
    71 -50 27036847068708864;351192521675 -48 27036847068676608;-3787942753459 -51 27036847068\
    676160;353236962067 -48 27036847064481856;-89628185 -37 27036847053996544;2075969433985 -5\
    1 27036847053996096;-1510901694751 -51 27036847051899392;2676537833743 -50 270368470518989\
    44;-8266923352573 -51 27036847049805824;-984761580105 -51 27036847049802240;9828848638941 \
    -51 27036847049801792;8038182411805 -51 27036847045607488;-2304040455753 -50 2703588721269\
    5552;-3550084899367 -49 27035887210598400;2489627718269 -51 27035887204306944;216755198898\
    3 -49 27035887200112640;-9112599480569 -51 27035887198015488;-1169982545927 -48 2703588719\
    5918336;-5036782767391 -51 27035887191724032;-3227512753495 -51 27035887189626880;18112731\
    3945 -50 27034787701067776;-1670211494543 -49 27034787694776320;2410230377201 -51 27034787\
    692679168;-3762070818073 -51 27034787688484864;-2640834550201 -50 27034787686387712;317591\
    8240595 -51 27034787684290560;-864457911311 -50 27034787680096256;1299311836915 -49 270347\
    87677999104;1051760197039 -49 27034513091624960;8830785016365 -51 27034513087430656;690574\
    9077003 -51 27034513085333504;9623075756455 -51 27034513083236352;2382584733901 -49 270345\
    13079042048;2200994671631 -49 27034513076944896;5620833195251 -50 27034513009836032;-75289\
    01382263 -51 27034512942727168;2563564713071 -51 27034512823160832;-146259966837 -49 27034\
    512818966528;984864962913 -49 27034512816869376;-983252933451 -51 27034512814772224;794533\
    5250717 -51 27034512810606592;788790511469 -50 27034512810577920;-2248269906755 -50 270345\
    12808509440;-1168712831719 -49 27034512808480768;-560597101991 -51 27034512806383616;82011\
    9765463 -50 27034512804286464;358004078211 -47 27034512802189312;-6515092788979 -51 270345\
    12800092160;1513608793031 -50 27034373773623296;-103881281141 -50 27034373769428992;130729\
    607101 -46 27034373767331840;-2274884696559 -51 27034373700222976;8146119321037 -51 270343\
    73498896384;1097648940285 -51 27034373431787520;-7091162919641 -51 27034373303828992;-8203\
    76696693 -51 27034373299666944;52862560241 -51 27034373299634688;1305291460031 -48 2703437\
    3297569792;8672120420377 -51 27034373297537536;3663222706873 -51 27034373295440384;-169244\
    86235 -46 27034373289148928;-4636525224099 -51 27034373287051776;963771611603 -50 27034373\
    284954624;-578335426247 -50 27034373282857472;-2517719075563 -49 27034373163352064;-864257\
    0844475 -51 27034373148639744;-2864471313587 -49 27030318850506760;-389577124071 -48 27030\
    318850506753;695904634075 -48 27030318848409601;50786708799 -48 27030318844215304;43366335\
    52831 -51 27030318844215297;972821449487 -51 27030318842118145;-1032611452975 -49 27030318\
    835826696;-1118895617713 -48 27030318835826689;-7325594065849 -51 27030318833729537;714827\
    809861 -48 27030318699511809;2619740574885 -50 27025991670960128;3581648495471 -51 2702599\
    1668862976;-752712206541 -51 27025991666765824;-832293765875 -50 27025991664668672;7197244\
    74153 -50 27025991662571520;-3161226757291 -51 27025991658377216;3249343406693 -50 2702599\
    1656280064;-4183715729189 -51 27025991654182912;-10318503834765 -51 27025991601754112;-700\
    36779075 -46 27025991599656960;3169798641975 -51 27025991595491328;1320108445829 -51 27025\
    991595462656;6365988304337 -51 27025991593365504;580647473999 -51 27025991591268352;118697\
    4178701 -50 27025991587074048;1436506703835 -50 27025991584976896;4896332139729 -50 270259\
    23421241352;5584248102375 -49 27025923419144200;1163433445859 -50 27025923352035336;-11316\
    132196021 -51 27025923219914816;152871614403 -47 27025923217817608;14555732672151 -51 2702\
    5923083599880;-4215673418055 -51 27025922951479360;-256680442389 -51 27025922951479304;798\
    467112401 -48 27025922949382152;-2371436239661 -51 27025922947285000;-7686070543589 -51 27\
    025922945187848;-3903947063567 -50 27025922943090696;-2601900359767 -51 27025922938896392;\
    -16510720099789 -51 27025922936799240;-586868070919 -50 27025922934702088;853846602349 -5\
    0 27025922882273288;-5618183070463 -51 27025922867593224;14435053663707 -51 27025920803995\
    656;345466096827 -48 27025920801898504;-7506883907825 -51 27025920799801352;614701270911 -\
    49 27025920797704200;-7501386273901 -51 27025920795607048;-10960594701055 -51 270259207914\
    12744;51820824389 -50 27025920789315592;-79426870517 -46 27025920787218440;-1034505861295\
    7 -51 27025920653000712;-686607671861 -50 27025715115360256;-1259874991977 -50 27025715113\
    263104;-2052219710921 -51 27025715046154240;1859493708039 -51 27025714911936512;5978662163\
    007 -50 27025714846924800;6793592160863 -50 27025714844827648;246707568025 -46 27025714842\
    730496;3784906881685 -51 27025714838536192;6231682512293 -51 27025714836439040;-4267733702\
    279 -50 27025714777718784;-109768061283 -50 27025714769330176;6490373480381 -51 2702571471\
    0609920;-2557764606431 -51 27025714702221312;7490529238099 -51 27025714645565952;631039771\
    043 -49 27025714643501056;-676479203149 -50 27025714643468800;792171162085 -49 27025714641\
    371648;-995699107297 -51 27025714637177344;-4833762937487 -50 27025714635112448;1390450902\
    737 -50 27025714635080192;6048604915925 -51 27025714632983040;-2771680832539 -51 270257146\
    30885888;448657019209 -49 27025714628788736;-50409910211 -44 27025714511348224;63025737906\
    1 -50 27025714509283328;-9708582896253 -51 27025714509251072;-2539810936213 -50 2702571450\
    7153920;-2899369423441 -50 27025714502959616;1776814153543 -50 27025714500894720;-13065224\
    63899 -50 27025714500862464;-8666263212367 -51 27025714498765312;1484230715401 -48 2702571\
    4496668160;1864288873849 -51 27025714494571008;-15232861348965 -51 27025714490376704;-1446\
    552603753 -51 27025437888610312;6011674485597 -50 27025437886513160;10626394187451 -51 270\
    25437882318856;2326758764905 -51 27025437880221704;-11639338009365 -51 27025437813112840;1\
    5150954956339 -51 27025437746003976;7735785572173 -50 27025437613883456;-2416631905185 -5\
    1 27025437611786248;-920457847023 -49 27025358431715840;796104618367 -51 27025358429618688\
    \x3b6250521148395 -51 27025358425424384;93676637251 -46 27025358423327232;-5543875562659 -\
    51 27025358289109504;1075757078045 -50 27025358154891776;13255367057407 -51 27025358029062\
    656;3491676867695 -51 27025358026969088;2369017717973 -50 27025358026965504;2530879370799 \
    -50 27025358022771200;-5879543487463 -51 27025358020674048;400318944987 -50 27025358016479\
    744;103582756721 -47 27025358012285440;10191780496833 -51 27025358010188288;909650095439 -\
    48 27025358008091136;1477905895761 -51 27023792578498560;-28969089173713 -51 2702379257430\
    4256;4105406108693 -51 27023792572207104;1181413652601 -50 27023792570109952;-533897378229\
    9 -50 27023792565915648;2052621049043 -49 27023792563818496;-4365584054491 -51 27023792561\
    721344;-3709376947223 -51 27023243091148800;1226310573401 -48 27023243086954496;1335911124\
    069 -50 27023243084857344;-1367732628205 -49 27023243082760192;4677035824313 -51 270232428\
    22684672;1811287752079 -50 27023242818490368;-19124203693063 -51 27023242816393216;-960814\
    708461 -49 27023242814296064;2220629121095 -49 27023242812198912;-7945267341951 -51 270232\
    42810101760;-3530202344789 -51 27023242808004608;-9997301096009 -51 27023242805907456;4696\
    314534515 -51 22518543679492608;-475821606629 -47 22518543679489024;3714309125411 -50 2251\
    8543679488576;2760910201549 -50 22518543679488520;1682632444613 -51 22518543679488513;-251\
    5854454043 -50 22518543677395456;-1326389392537 -49 22518543677391424;-3603391400385 -51 2\
    2518543677391368;-647745724761 -50 22518543677391361;-1761443090235 -50 22518543675298304;\
    250385483203 -49 22518543675294272;3976704807955 -51 22518543675294216;1396974238469 -48 2\
    2518543675294209;-1368863059115 -49 22518543673201152;1735120844729 -51 22518543673197120;\
    -10495542132997 -51 22518543673197064;4043818547657 -50 22518543673197057;-3045930388871 -\
    50 22518543671104000;11447241113007 -51 22518543671100416;-6310602686209 -51 2251854367109\
    9968;-8975448766061 -51 22518543671099912;-7196888408651 -51 22518543671099905;-3847938386\
    9 -49 22518543669006848;5384414436597 -50 22518543669003264;832631740489 -51 2251854366900\
    2760;-12380429006887 -51 22518543669002753;600199038929 -49 22518543666909696;102093193722\
    57 -51 22518543666906112;2447525909193 -51 22518543666905664;7930805994563 -51 22518543666\
    905608;42905942335 -47 22518543666905601"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 14 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ)
    orbit (14 : Fin 339) 14 325 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (14 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (14 : Fin 339) 14 64 261 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (14 : Fin
      339) 78 64 197 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (14 : Fin
      339) 142 64 133 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (14 : Fin
      339) 206 64 69 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (14 : Fin
      339) 270 64 5 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq, part320_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 14 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 14 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows014Count001
end
end

/- ENReplay.Coefficients.BlockSource346UpperRows015Count001 -/
section
section
namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows015Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 15 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "7371514254989 -49 2239;-109102791\
    71013 -51 1924;5794711010747 -49 2240;1867594214801 -50 2241;-557571659939 -51 2242;2734742400\
    739 -50 2243;5038378419479 -50 2244;1101499619151 -50 1930;658836952421 -50 2245;526147612062\
    3 -51 1932;-10773144601377 -51 2246;2734408733535 -51 2247;-253148019367 -49 2248;-25062257550\
    91 -50 680;5193365342833 -50 1010;12341058886055 -50 682;10647959716497 -50 1012;-278874066500\
    5 -50 1334;-114848387939 -50 1534;11780307631429 -51 1732;-900066420927 -50 2249;-108395851040\
    21 -51 2250;8362083565493 -51 2251;1495100535755 -51 2252;7741391181881 -50 2253;820564649339 \
    -49 2254;-1500420731979 -48 2255;-2658122991323 -49 2256;-172569276919 -48 2257;-1406489638654\
    5 -50 2258;-4251246484315 -50 2259;7455066367607 -50 2260;-590594264285 -46 2261;830162006676\
    3 -51 2262;3196585826267 -49 2263;1671925854895 -49 2264;-3069091233799 -49 2265;-426546974436\
    9 -50 2266;-12497323685909 -51 2267;-3903387936687 -51 2268;-2509532194353 -49 2269;1830333743\
    893 -51 2270;-1772099345115 -49 2271;-13063291258709 -51 2272;-22604645075195 -51 2273;-123798\
    3823711 -51 2274;2152265286391 -49 2275;10235994063005 -51 2276;8409780135409 -51 2277;-577112\
    7307369 -51 2278;5465275943439 -51 2279;-1955468467523 -48 2280;-4039854586479 -51 2281;-41222\
    56284015 -51 2282;7902731647807 -51 2283;-1491308396617 -51 2284;4081863864869 -51 2285;208936\
    1636669 -49 2286;-11279674285729 -51 2287;1230234968443 -50 2288;-6217237023639 -50 2289;-1587\
    4810850139 -51 2290;7516575955271 -51 2291;-7553261912487 -51 2292"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (15 : Fin 339) 15 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (15 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (15 : Fin 339)) 4503599627370496 true 15 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "5895454739461 -50 2293;536253\
    457857 -50 2294;-1636585057647 -50 2295;17110042323651 -51 2296;1629680630781 -51 2297;-19\
    63068953649 -48 2298;896274678917 -49 2299;9131916838661 -50 2300;16895063924429 -51 2301;\
    9728255898051 -50 2302;-11157326403497 -51 2303;-6057979538621 -51 2304;17028682024509 -5\
    1 2305;2183279313279 -51 2306;-2882190319885 -50 2307;-5278081685351 -50 2308;987959496746\
    7 -51 2309;-3802498451875 -50 2310;155667440607 -50 2311;-58875002689 -44 2312;76900875712\
    21 -51 2313;2632027454267 -50 2314;-1304912718667 -48 2315;-7284888583559 -51 2316;1692413\
    80961 -50 2317;437191267413 -51 2318;-1177853767957 -49 2319;-3877416099489 -51 2320;26223\
    5201071 -46 2321;-57363109925 -46 2322;-4373489296033 -51 2323;19599835338693 -51 2324;-85\
    0702642735 -49 2325;9043783237379 -50 2326;3826702512511 -50 2327;-381266922373 -51 2328;2\
    498662939063 -49 2329;-299301390757 -48 2330;22544313891 -42 2331;3725023813481 -51 2332;-\
    1183233078011 -48 2333;-41851608447 -44 2334;-2130025792039 -50 2335;-17543503113463 -51 2\
    336;-125572956423 -46 2337;-2845659610347 -50 2338;-2557434149729 -51 2339;-1022055301988\
    5 -50 2340;-2667332309869 -51 2341;4481047691117 -50 2342;-5497912195721 -51 2343;-4040363\
    690863 -49 2344;-2834944599277 -51 2345;-1166929330581 -48 2346;5254132579469 -50 2347;899\
    618994571 -49 2348;3989293005215 -50 2349;-4603846527525 -51 2350;-11517349276265 -51 2351\
    \x3b-4571188463909 -51 2352;4593524278493 -51 2353;8911007629751 -51 2354;228316245795 -4\
    8 2355;54227917935 -50 2356"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (15 : Fin 339) 79 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (15 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (15 : Fin 339)) 4503599627370496 true 79 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-5232136854713 -51 2357;901985544\
    639 -49 2358;6367732889203 -51 2359;-16688466936883 -50 2360;-4930636751253 -51 2361;164586831\
    4945 -51 2362;-3773357037991 -51 2363;-108829168811 -48 2364;6166403640311 -50 2365;-659674388\
    1013 -51 2366;-14065680907055 -51 2367;-1420104029333 -47 2368;-21835774892885 -51 2369;416325\
    1644577 -51 2370;4985737460319 -51 2371;-1756985919067 -51 2372;-31709354506199 -51 2373;10133\
    64306163 -51 2374;2472776221959 -49 2375;-971553318599 -48 2376;994155520537 -49 2377;31698000\
    86761 -49 2378;-4023607654835 -51 2379;4772175033789 -51 2380;-17915965685453 -51 2381;-114753\
    0069251 -51 2382;9583806889347 -50 2383;4545008268169 -51 2384;1521011898361 -51 2385;-4836218\
    10957 -48 2386;-1362063927815 -49 2387;1799305335335 -51 2388;1168037312899 -51 2389;351685377\
    8533 -51 2390;-1938061558659 -48 2391;-145022196171 -46 2392;-10524322173841 -51 2393;61322788\
    54901 -51 2394;-5700765806033 -48 2395;10006841787299 -51 2396;-154826002857 -48 2397;46872193\
    24533 -51 2398;11579831563115 -51 2399;-20510308444953 -51 2400;-3662058171557 -50 2401;-91801\
    667791 -48 2402;2099978484507 -50 2403;1996716616681 -50 2404;-3740545757381 -49 2405;16195226\
    383597 -51 2406;-4149514622171 -50 2407;-8487207187677 -50 2408;-3600414934829 -51 2409;171836\
    59632971 -51 2410;651153489851 -50 2411;-8061737444099 -51 2412;861636884965 -49 2413;-1576738\
    624715 -51 2414;1965857216611 -50 2415;-6388520146367 -50 2416;3494947814009 -51 2417;-2203937\
    1891327 -51 2418;2799107887101 -49 2419;-1275086285281 -50 2420"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (15 : Fin 339) 143 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (15 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (15 : Fin 339)) 4503599627370496 true 143 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "4536959439355 -49 2421;1395793877\
    3427 -51 2422;-10823182114169 -51 2423;5879210877399 -50 2424;-2794063039703 -51 2425;34649112\
    8019 -49 2426;9446640617437 -51 2427;-744795743291 -51 2428;20115032505 -51 2429;-175407957305\
    57 -51 2430;53652473929 -44 2431;-15610461115197 -51 2432;-8577736280875 -51 2433;89210901789\
    1 -48 2434;-673537747959 -48 2435;-902757123917 -49 2436;3991713704007 -49 2437;-741425698001 \
    -50 2438;-2802014817585 -51 2439;-5551843507335 -51 2440;11054952563731 -51 2441;-418696720434\
    3 -50 2442;1167992774943 -48 2443;3825862134041 -50 2444;6928781964507 -51 2445;-827255254740\
    9 -51 2446;22296737760123 -51 2447;-3994546918451 -51 2448;-2060645271087 -49 2449;-2318034966\
    8505 -51 2450;-5420931656883 -51 2451;11855039908457 -50 2452;134899764971 -50 2453;-970654243\
    2773 -51 2454;-1827613151289 -50 2455;6079004438769 -50 2456;-1608105631433 -51 2457;-74674179\
    27789 -51 2458;-79340517009 -51 2459;-4026765036223 -51 2460;-1128698326519 -49 2461;-94848472\
    80033 -51 2462;3014685728695 -51 2463;-6078923953289 -51 2464;2083490276225 -51 2465;-19126755\
    75663 -49 2466;-5514393091885 -51 2467;1717116070129 -49 2468;2387497256497 -51 2469;115433247\
    9597 -47 2470;13662702995801 -50 2471;-12589391423071 -51 2472;-4483671399449 -49 2473;3376941\
    137935 -49 2474;13767736498577 -51 2475;-15118811188073 -51 2476;-3066040111877 -50 2477;-2764\
    578162447 -50 2478;-3626575321147 -50 2479;-7593015282431 -50 2480;5208155304957 -49 2481;-548\
    2743427611 -51 2482;-4467796273521 -50 2483;3238426501997 -51 2484"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (15 : Fin 339) 207 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (15 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (15 : Fin 339)) 4503599627370496 true 207 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-2549790184615 -50 2485;147901182\
    64645 -51 2486;-1118452080921 -49 2487;-5353222872967 -49 2488;2461480470625 -51 2489;97211144\
    38681 -51 2490;14973661853573 -51 2491;2074029248591 -51 2492;-479403721855 -49 2493;-62085123\
    84561 -50 2494;4788690302261 -51 2495;-3264022782913 -49 2496;17900553440813 -51 2497;-1584405\
    4926487 -51 2498;1195190703975 -48 2499;401589877697 -47 2500;5142192011845 -50 2501;405933586\
    2319 -51 2502;-6198890626765 -50 2503;-2046298125887 -51 2504;-5992632819195 -50 2505;-6072632\
    75591 -51 2506;9878698156121 -50 2507;-14578403901047 -51 2508;-737434064289 -49 2509;13429281\
    12493 -50 2510;14612892331 -42 2511;-2311789448821 -50 2512;8510346980407 -51 2513;63166970619\
    55 -50 2514;-5142669575917 -51 2515;-5869631704543 -51 2516;-6066789952753 -50 2517;-388483388\
    3337 -51 2518;552051509657 -50 2519;175684206163 -51 2520;-5791647349613 -50 2521;45094819950\
    1 -48 2522;-29376640878525 -51 2523;-378626790839 -51 2524;-7667629553643 -50 2525;96726306245\
    87 -50 2526;-2621769517117 -50 2527;-12249309683651 -51 2528;-501213069175 -51 2529;1041740664\
    0949 -51 2530;3888792882695 -49 2531;-3429912429 -44 2532;-18344860832859 -51 2533;-3099216191\
    49 -48 2534;-5330615921471 -51 2535;-921631816227 -49 2536;16047839974273 -51 2537;22732192563\
    55 -51 2538;-9222572249685 -50 2539;-396618826055 -51 2540;-6352510233529 -51 2541;-3538980528\
    63 -50 2542;4953846789265 -51 2543;19031983559 -43 2544;1836859184933 -49 2545;10046859354413 \
    -51 2546;14705491418129 -51 2547;-2605411977367 -50 2548"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (15 : Fin 339) 271 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (15 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (15 : Fin 339)) 4503599627370496 true 271 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "-4060362912831 -51 2549;-69254511\
    43913 -51 2550;1442002782093 -51 2551;-2799549172285 -50 2552"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (15 : Fin 339) 335 4 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (15 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (15 : Fin 339)) 4503599627370496 true 335 4 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-4060362912831 -51 50265455;147054914\
    18129 -51 50265453;10046859354413 -51 50265452;1836859184933 -49 50265451;4953846789265 -5\
    1 50265387;-353898052863 -50 50265324;-6352510233529 -51 50265323;-2799549172285 -50 50265\
    227;1442002782093 -51 50265164;-6925451143913 -51 50265163;-2605411977367 -50 50265131;190\
    31983559 -43 50265099;16047839974273 -51 50264431;-5330615921471 -51 50264429;-30992161914\
    9 -48 50264428;-18344860832859 -51 50264427;-3429912429 -44 50264363;3888792882695 -49 502\
    64300;10417406640949 -51 50264299;-396618826055 -51 50264203;-9222572249685 -50 50264140;2\
    273219256355 -51 50264139;-921631816227 -49 50264107;9672630624587 -50 50263407;-766762955\
    3643 -50 50263405;-378626790839 -51 50263404;-29376640878525 -51 50263403;-12084507768401 \
    -51 50263179;-754601592343 -47 50263116;-517429501865 -48 50263115;450948199501 -48 502630\
    51;-5142669575917 -51 50262383;6316697061955 -50 50262381;8510346980407 -51 50262380;-2311\
    789448821 -50 50262379;3596966990135 -51 50262155;-1180965460065 -48 50262092;-88193679616\
    99 -51 50262091;-607263275591 -51 50066831;-2046298125887 -51 50066829;4059335862319 -51 5\
    0066828;-1912675575663 -49 50066799;-6078923953289 -51 50066797;-9383095524835 -51 5006679\
    6;-9484847280033 -51 50066795;-14578403901047 -51 50066732;1717116070129 -49 50066731;9878\
    698156121 -50 50066668;-5514393091885 -51 50066667;-5992632819195 -50 50066636;20834902762\
    25 -51 50066635;401589877697 -47 50066572;-4026765036223 -51 50066571;-15844054926487 -51 \
    50066540;-79340517009 -51 50066539;1195190703975 -48 50066508;-7467417927789 -51 50066507;\
    5142192011845 -50 50066444;-1128698326519 -49 50066443;4788690302261 -51 50065807;-4794037\
    21855 -49 50065805;14973661853573 -51 50065804;-1827613151289 -50 50065775;134899764971 -5\
    0 50065773;25784109065505 -51 50065772;-5420931656883 -51 50065771;17900553440813 -51 5006\
    5708;-1608105631433 -51 50065707;-3264022782913 -49 50065644;6079004438769 -50 50065643;-6\
    208512384561 -50 50065612;-9706542432773 -51 50065611;9721114438681 -51 50065548;-23180349\
    668505 -51 50065547;-5353222872967 -49 50065516;-2060645271087 -49 50065515;2461480470625 \
    -51 50065484;-3994546918451 -51 50065483;-2549790184615 -50 50001295;3238426501997 -51 500\
    01293;-5482743427611 -51 50001292;6928781964507 -51 50001263;3825862134041 -50 50001261;20\
    4174826251 -50 50001260;-4186967204343 -50 50001259;-1118452080921 -49 50001196;2229673776\
    0123 -51 50001195;14790118264645 -51 50001132;-8272552547409 -51 50001131;-7593015282431 -\
    50 50001036;-5551843507335 -51 50001035;-2764578162447 -50 50001004;-2802014817585 -51 500\
    01003;-3626575321147 -50 50000972;-741425698001 -50 50000971;5208155304957 -49 50000908;11\
    054952563731 -51 50000907;13767736498577 -51 50000271;3376941137935 -49 50000269;-12589391\
    423071 -51 50000268;-673537747959 -48 50000239;892109017891 -48 50000237;-26512421878671 -\
    51 50000236;-15610461115197 -51 50000235;-3066040111877 -50 50000172;3991713704007 -49 500\
    00171;-15118811188073 -51 50000108;-902757123917 -49 50000107;13662702995801 -50 50000012;\
    53652473929 -44 50000011;2387497256497 -51 49999980;-17540795730557 -51 49999979;115433247\
    9597 -47 49999948;20115032505 -51 49999947;9446640617437 -51 49935727;-2794063039703 -51 4\
    9935725;5879210877399 -50 49935724;-10823182114169 -51 49935723;-744795743291 -51 49935659\
    \x3b346491128019 -49 49935563;4536959439355 -49 49935499;-1275086285281 -50 49935436;27991\
    07887101 -49 49935435;13957938773427 -51 49935371;3494947814009 -51 49934703;196585721661\
    1 -50 49934701;-1576738624715 -51 49934700;861636884965 -49 49934699;-22039371891327 -51 4\
    9934635;-6388520146367 -50 49934539;-8061737444099 -51 49934475;651153489851 -50 49934412;\
    17183659632971 -51 49934411;-8487207187677 -50 49870191;-4149514622171 -50 49870189;161952\
    26383597 -51 49870188;-3740545757381 -49 49870187;-3600414934829 -51 49870123;209997848450\
    7 -50 49869963;-91801667791 -48 49869900;-3662058171557 -50 49869899;1996716616681 -50 498\
    69835;11579831563115 -51 49869167;-154826002857 -48 49869165;-5700765806033 -48 49869164;-\
    10524322173841 -51 49869163;-20510308444953 -51 49869099;-1938061558659 -48 49868939;11680\
    37312899 -51 49868876;-1362063927815 -49 49868875;9583806889347 -50 49804655;-179159656854\
    53 -51 49804653;4772175033789 -51 49804652;-4023607654835 -51 49804651;1521011898361 -51 4\
    9804524;4545008268169 -51 49804523;-1147530069251 -51 49804491;994155520537 -49 49804427;-\
    971553318599 -48 49804364;2472776221959 -49 49804363;3169800086761 -49 49804299;-175698591\
    9067 -51 49803503;1013364306163 -51 49803500;-31709354506199 -51 49803499;4163251644577 -5\
    1 49803498;-21835774892885 -51 49803496;-1420104029333 -47 49803495;4985737460319 -51 4980\
    3463;-14065680907055 -51 49803403;-6596743881013 -51 49803336;6166403640311 -50 49803335;1\
    645868314945 -51 49739119;-4930636751253 -51 49739117;-16688466936883 -50 49739116;6367732\
    889203 -51 49739115;-108829168811 -48 49738988;-3773357037991 -51 49738987;-5232136854713 \
    -51 49738891;54227917935 -50 49738828;228316245795 -48 49738827;901985544639 -49 49738763;\
    -4571188463909 -51 49737967;8911007629751 -51 49737964;4593524278493 -51 49737963;-1151734\
    9276265 -51 49737962;-4603846527525 -51 49737960;3989293005215 -50 49737959;899618994571 -\
    49 49737867;5254132579469 -50 49737800;-1166929330581 -48 49737799;-4060362912831 -51 4928\
    0367;14705491418129 -51 49280365;10046859354413 -51 49280364;1836859184933 -49 49280363;-2\
    799549172285 -50 49280299;1442002782093 -51 49280236;-6925451143913 -51 49280235;-26054119\
    77367 -50 49280203;4953846789265 -51 49280139;-353898052863 -50 49280076;-6352510233529 -5\
    1 49280075;19031983559 -43 49280011;16047839974273 -51 49279215;-396618826055 -51 49279213\
    \x3b-9222572249685 -50 49279212;2273219256355 -51 49279211;-5330615921471 -51 49279209;-30\
    9921619149 -48 49279208;-18344860832859 -51 49279207;-921631816227 -49 49279175;-342991242\
    9 -44 49279111;3888792882695 -49 49279048;10417406640949 -51 49279047;9672630624587 -50 49\
    214831;-7667629553643 -50 49214829;-378626790839 -51 49214828;-29376640878525 -51 49214827\
    \x3b-501213069175 -51 49214763;-12249309683651 -51 49214700;-2621769517117 -50 49214699;-5\
    791647349613 -50 49214603;175684206163 -51 49214540;552051509657 -50 49214539;45094819950\
    1 -48 49214475;-5142669575917 -51 49213679;-3884833883337 -51 49213677;-6066789952753 -50 \
    49213676;-5869631704543 -51 49213675;6316697061955 -50 49213673;8510346980407 -51 49213672\
    \x3b-2311789448821 -50 49213671;14612892331 -42 49213575;1342928112493 -50 49213512;-73743\
    4064289 -49 49213511;-4040363690863 -49 45611279;-2834944599277 -51 45611275;448104769111\
    7 -50 45611274;-10220553019885 -50 45611272;16895063924429 -51 45611247;9728255898051 -50 \
    45611243;896274678917 -49 45611242;-18371883939061 -51 45611240;1629680630781 -51 45611239\
    \x3b-5497912195721 -51 45611208;9131916838661 -50 45611207;-2845659610347 -50 45611176;-16\
    36585057647 -50 45611175;-17543503113463 -51 45611112;536253457857 -50 45611111;-125572956\
    423 -46 45611080;5895454739461 -50 45611079;-2557434149729 -51 45611048;17110042323651 -5\
    1 45611047;-41851608447 -44 45609231;-2130025792039 -50 45609227;3725023813481 -51 4560922\
    6;-299301390757 -48 45609224;7516575955271 -51 45609199;-7553261912487 -51 45609195;-62172\
    37023639 -50 45609194;7001579324539 -50 45609192;-11279674285729 -51 45609191;-11832330780\
    11 -48 45609160;-15874810850139 -51 45609159;2498662939063 -49 45609128;2089361636669 -49 \
    45609127;3826702512511 -50 45609064;4081863864869 -51 45609063;-381266922373 -51 45609032;\
    -1491308396617 -51 45609031;-850702642735 -49 45545743;9043783237379 -50 45545739;19599835\
    338693 -51 45545738;-57363109925 -46 45545736;-4122256284015 -51 45545711;7902731647807 -5\
    1 45545707;-4039854586479 -51 45545706;-20017237036217 -51 45545704;5465275943439 -51 4554\
    5703;-3877416099489 -51 45545640;8409780135409 -51 45545639;437191267413 -51 45545576;1023\
    5994063005 -51 45545575;-1177853767957 -49 45545544;2152265286391 -49 45545543;26223520107\
    1 -46 45545512;-5771127307369 -51 45545511;-7284888583559 -51 45543695;169241380961 -50 45\
    543691;2632027454267 -50 45543690;-3802498451875 -50 45543688;-22604645075195 -51 45543663\
    \x3b-1237983823711 -51 45543659;-1772099345115 -49 45543658;-4393532280401 -49 45543656;-1\
    2497323685909 -51 45543655;-5278081685351 -50 45543592;-3069091233799 -49 45543591;-605797\
    9538621 -51 45543528;3196585826267 -49 45543527;2183279313279 -51 45543496;-590594264285 -\
    46 45543495;-607263275591 -51 45086991;-14578403901047 -51 45086989;9878698156121 -50 4508\
    6987;-2046298125887 -51 45086985;4059335862319 -51 45086984;1717116070129 -49 45086927;-19\
    12675575663 -49 45086925;-5514393091885 -51 45086923;-9383095524835 -51 45086921;-18064189\
    591679 -51 45086920;2083490276225 -51 45086919;-9484847280033 -51 45086918;401589877697 -4\
    7 45086825;-15844054926487 -51 45086824;-79340517009 -51 45086823;-4026765036223 -51 45086\
    822;1195190703975 -48 45086761;5142192011845 -50 45086760;-1128698326519 -49 45086759;-746\
    7417927789 -51 45086758;17900553440813 -51 45082927;4788690302261 -51 45082925;-3264022782\
    913 -49 45082923;14973661853573 -51 45082921;-479403721855 -49 45082889;-6208512384561 -5\
    0 45082857;-1608105631433 -51 45082831;-1827613151289 -50 45082829;6079004438769 -50 45082\
    827;25784109065505 -51 45082825;134899764971 -50 45082824;-9706542432773 -51 45082823;-542\
    0931656883 -51 45082822;-5353222872967 -49 45082761;-2060645271087 -49 45082758;9721114438\
    681 -51 45082729;-23180349668505 -51 45082726;2461480470625 -51 45082665;-3994546918451 -5\
    1 45082662;-1118452080921 -49 44955055;-5482743427611 -51 44955053;3238426501997 -51 44954\
    989;-2549790184615 -50 44954925;14790118264645 -51 44954893;22296737760123 -51 44954831;20\
    4174826251 -50 44954829;3825862134041 -50 44954827;6928781964507 -51 44954825;-82725525474\
    09 -51 44954824;-4186967204343 -50 44954822;-2764578162447 -50 44954765;-2802014817585 -5\
    1 44954758;5208155304957 -49 44954733;11054952563731 -51 44954726;-7593015282431 -50 44954\
    701;-5551843507335 -51 44954694;-3626575321147 -50 44954637;-741425698001 -50 44954630;-30\
    66040111877 -50 44946863;-12589391423071 -51 44946861;3376941137935 -49 44946797;137677364\
    98577 -51 44946733;-15118811188073 -51 44946701;3991713704007 -49 44946639;-2651242187867\
    1 -51 44946637;892109017891 -48 44946635;-673537747959 -48 44946633;-902757123917 -49 4494\
    6632;-15610461115197 -51 44946630;2387497256497 -51 44946573;-17540795730557 -51 44946566;\
    13662702995801 -50 44946509;53652473929 -44 44946502;1154332479597 -47 44946445;2011503250\
    5 -51 44946438;-4251246484315 -50 43514095;-172569276919 -48 43514090;-2658122991323 -49 4\
    3514088;-1500420731979 -48 43514087;-14064896386545 -50 43514055;7741391181881 -50 4351402\
    3;1495100535755 -51 43513928;8362083565493 -51 43513927;820564649339 -49 43513895;-1083958\
    5104021 -51 43511887;-253148019367 -49 43511882;-10773144601377 -51 43511880;658836952421 \
    -50 43511879;-114848387939 -50 43511877;11780307631429 -51 43511876;10647959716497 -50 435\
    11875;5193365342833 -50 43511874;5038378419479 -50 43448559;-557571659939 -51 43448554;579\
    4711010747 -49 43448552;7371514254989 -49 43448551;-744795743291 -51 42989775;944664061743\
    7 -51 42989773;5879210877399 -50 42989769;-1408098527627 -51 42989767;-10823182114169 -51 \
    42989766;-1275086285281 -50 42989609;32105776530847 -51 42989607;2799107887101 -49 4298960\
    6;3494947814009 -51 42973423;-22039371891327 -51 42973421;-6388520146367 -50 42973417;-157\
    6738624715 -51 42973416;861636884965 -49 42973415;1965857216611 -50 42973383;651153489851 \
    -50 42973256;17183659632971 -51 42973255;-8061737444099 -51 42973223;1521011898361 -51 408\
    92623;23712622046863 -51 40892619;-17915965685453 -51 40892617;1812322482269 -50 40892615;\
    -4023607654835 -51 40892614;994155520537 -49 40892550;1226693449563 -49 40892455;247277622\
    1959 -49 40892454;1013364306163 -51 40884431;-31709354506199 -51 40884428;-1756985919067 -\
    51 40884427;4163251644577 -51 40884425;4985737460319 -51 40884424;-21835774892885 -51 4088\
    4423;-1420104029333 -47 40884422;-14065680907055 -51 40884358;-6596743881013 -51 40884263;\
    6166403640311 -50 40884262;-108829168811 -48 40630479;-3773357037991 -51 40630476;16458683\
    14945 -51 40630475;-4930636751253 -51 40630473;-16688466936883 -50 40630471;6367732889203 \
    -51 40630470;-5232136854713 -51 40630406;901985544639 -49 40630374;54227917935 -50 4063031\
    1;228316245795 -48 40630310;8911007629751 -51 40622287;4593524278493 -51 40622284;-4571188\
    463909 -51 40622283;-11517349276265 -51 40622281;-4603846527525 -51 40622279;398929300521\
    5 -50 40622278;899618994571 -49 40622214;5254132579469 -50 40622119;-1166929330581 -48 406\
    22118;-8487207187677 -50 40498543;16195226383597 -51 40498540;-3740545757381 -49 40498539;\
    -3600414934829 -51 40498475;-4149514622171 -50 40498379;1996716616681 -50 40498315;-918016\
    67791 -48 40498252;-3662058171557 -50 40498251;2099978484507 -50 40498187;11579831563115 -\
    51 40482159;-5700765806033 -48 40482156;-10524322173841 -51 40482155;-20510308444953 -51 4\
    0482091;-154826002857 -48 40481995;1168037312899 -51 40481868;-1362063927815 -49 40481867;\
    -1938061558659 -48 40481803;-2834944599277 -51 7338220;-4040363690863 -49 7338219;44810476\
    91117 -50 7338217;-5497912195721 -51 7338216;-10220553019885 -50 7338215;36351575720531 -5\
    1 7338187;896274678917 -49 7338185;-108050261739 -51 7338183;1629680630781 -51 7338182;-28\
    45659610347 -50 7338119;-1636585057647 -50 7338118;-2557434149729 -51 7338056;-17543503113\
    463 -51 7338055;18182549239365 -51 7338054;-125572956423 -46 7338023;5895454739461 -50 733\
    8022;-2130025792039 -50 7330028;-41851608447 -44 7330027;3725023813481 -51 7330025;-118323\
    3078011 -48 7330024;-299301390757 -48 7330023;-7553261912487 -51 7329996;7516575955271 -5\
    1 7329995;-6217237023639 -50 7329993;-15874810850139 -51 7329992;7001579324539 -50 7329991\
    \x3b-11279674285729 -51 7329990;2498662939063 -49 7329927;2089361636669 -49 7329926;382670\
    2512511 -50 7329863;4081863864869 -51 7329862;-381266922373 -51 7329831;-1491308396617 -5\
    1 7329830;19599835338693 -51 7075180;-57363109925 -46 7075179;9043783237379 -50 7075115;-8\
    50702642735 -49 7075051;-4039854586479 -51 7075020;-20017237036217 -51 7075019;79027316478\
    07 -51 7075017;-4122256284015 -51 7075015;5465275943439 -51 7075014;262235201071 -46 70749\
    55;-5771127307369 -51 7074950;-3877416099489 -51 7074923;8409780135409 -51 7074918;4371912\
    67413 -51 7074891;10235994063005 -51 7074886;-1177853767957 -49 7074827;2152265286391 -49 \
    7074822;2632027454267 -50 7058796;-3802498451875 -50 7058795;169241380961 -50 7058731;-728\
    4888583559 -51 7058667;-1772099345115 -49 7058636;-4393532280401 -49 7058635;-123798382371\
    1 -51 7058633;-22604645075195 -51 7058631;-12497323685909 -51 7058630;-5278081685351 -50 7\
    058539;-3069091233799 -49 7058534;-6057979538621 -51 7058507;3196585826267 -49 7058502;218\
    3279313279 -51 7058443;-590594264285 -46 7058438;-4251246484315 -50 3143883;-1475517349422\
    1 -50 3143880;-2658122991323 -49 3143879;-1500420731979 -48 3143878;9382520480559 -50 3143\
    782;1495100535755 -51 3143719;8362083565493 -51 3143718;-10839585104021 -51 3127339;-25314\
    8019367 -49 3127336;-10773144601377 -51 3127335;658836952421 -50 3127334;11780307631429 -5\
    1 3127333;-114848387939 -50 3127331;10647959716497 -50 3127330;5193365342833 -50 3127329;5\
    038378419479 -50 2619595;-557571659939 -51 2619592;5794711010747 -49 2619591;737151425498\
    9 -49 2619590;2734742400739 -50 27023243091148800;-900066420927 -50 27023243091120128;-130\
    63291258709 -51 27023243091116544;-1304912718667 -48 27023243091116096;4687219324533 -51 2\
    7023243091116040;1867594214801 -50 27023243086954496;-2788740665005 -50 27023243086925824;\
    1830333743893 -51 27023243086922240;7690087571221 -51 27023243086921792;10006841787299 -5\
    1 27023243086921736;-10910279171013 -51 27023243084857344;12341058886055 -50 2702324308482\
    8672;-3592053055473 -51 27023243084824640;6132278854901 -51 27023243084824584;-25062257550\
    91 -50 27023243082731520;-4265469744369 -50 27023243082727936;9879594967467 -51 2702324308\
    2727488;-145022196171 -46 27023243082727432;2734408733535 -51 27023242948513792;1671925854\
    895 -49 27023242948510208;-2882190319885 -50 27023242948509760;3516853778533 -51 270232429\
    48509704;5261476120623 -51 27023242816393216;17028682024509 -51 27023242816389632;83016200\
    66763 -51 27023242816389184;1799305335335 -51 27023242816389128;1101499619151 -50 27023242\
    814296064;7455066367607 -50 27023242814292480;-11157326403497 -51 27023242814292032;-48362\
    1810957 -48 27023242814291976"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 15 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ)
    orbit (15 : Fin 339) 15 324 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (15 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (15 : Fin 339) 15 64 260 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (15 : Fin
      339) 79 64 196 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (15 : Fin
      339) 143 64 132 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (15 : Fin
      339) 207 64 68 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (15 : Fin
      339) 271 64 4 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq, part320_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 15 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 15 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows015Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows016Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 16 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "39692507770885 -52 1921;-56290060\
    33873 -51 1922;1554674294333 -49 1925;1365337598313 -47 1926;-2160248457533 -50 1927;-50904558\
    21595 -51 1928;275432382711 -48 1931;-1597132358979 -48 1932;4067576213815 -51 1929;-145099698\
    0107 -49 1930;-2665236188427 -48 1933;-704677572397 -50 1934;-137074802505 -45 681;-1382560926\
    4805 -51 1011;-1176589503601 -49 679;-7190079563983 -51 1009;-1377258392459 -51 1333;-16110557\
    41259 -50 1533;1581175354535 -50 1731;-4412963230935 -51 1935;3307682706615 -51 1936;255692504\
    0845 -51 1938;9281468954729 -51 1937;-2688928975197 -51 1939;-1557404793465 -51 1940;-30677405\
    50641 -51 1942;-292595827145 -46 1941;2044496844833 -50 1943;507963107235 -50 1944;-6145819266\
    93 -50 1945;9456936152253 -51 1991;-5578557899995 -51 1992;-781639940687 -49 1989;-16770956886\
    23 -48 1990;-10103052769635 -51 1993;-1014669896163 -50 1994;1084983720835 -50 1997;-476908618\
    2203 -50 1998;4354601109989 -51 1995;3798262471299 -50 1996;-19942807909245 -51 1999;-21904888\
    12575 -48 2000;1804993115479 -48 2001;11458065304983 -51 2002;-32704349553223 -51 2003;-476689\
    121375 -46 2005;-3960440086323 -49 2004;-7223837230803 -51 2006;-3600352270745 -51 2007;702661\
    6623569 -50 2009;15787636160803 -51 2008;4293383176159 -51 2010;-2180570063383 -51 2011;-10568\
    115814691 -51 2012;-6989160395419 -51 2014;-5908150025667 -50 2013;3360244060315 -51 2015;-326\
    2103265209 -51 2017;5015510951015 -51 2016;10017036670601 -51 2018;-6979712109229 -51 2019;202\
    6214682293 -50 2020;512953852191 -47 2021;-7341795892213 -51 2023"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (16 : Fin 339) 16 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (16 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (16 : Fin 339)) 4503599627370496 true 16 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-1895723600017 -50 2022;267614287\
    2973 -50 2024;9180249094525 -51 2025;8695398370243 -51 2027;-489069550497 -51 2026;-3552430124\
    389 -50 2028;-3620365258415 -50 2029;-970599230729 -48 2030;-14884893031985 -51 2031;-31374999\
    7689 -50 1948;10327722612947 -51 1949;-427951812663 -48 1946;-418439415713 -50 1947;-152851118\
    7 -43 1950;4900022962057 -49 1951;-50151756001 -49 1954;3192983480921 -51 1955;-405201242731 -\
    49 1952;15072655099349 -51 1953;170464653169 -49 1956;16075215325727 -51 1957;7641717580127 -5\
    1 1958;-14368336244803 -51 1959;14201720038269 -50 1960;-1093133414065 -51 1962;5460835004619 \
    -51 1961;6799905880407 -50 1963;-12967664031525 -51 1964;-4923456647277 -50 1966;1121843526819\
    7 -51 1965;-1987544067645 -51 1967;-4037815793071 -51 1968;1088526800447 -47 1969;-65139108841\
    17 -51 1971;9186177989299 -51 1970;-12989855013451 -51 1972;3549816787363 -51 1974;14960699596\
    21 -49 1973;9132734247465 -51 1975;670805688653 -48 1976;-9274705232693 -51 1977;480175062183 \
    -51 1978;1882001818685 -50 1980;-11206873601055 -51 1979;-15388524870367 -51 1981;-34160636444\
    9 -49 1982;979410831161 -49 1984;-8640693543373 -51 1983;-2395051643911 -51 1985;693515986041 \
    -50 1986;1752539556995 -50 1987;-2200085523951 -49 1988;-9130837823679 -51 2033;892776765971 -\
    50 2032;5651526532921 -50 2034;-6502176399135 -50 2036;-3614682146035 -51 2035;1119973515151 -\
    49 2037;3660692388949 -51 2038;-2299573498079 -48 2040;12201995220297 -50 2039;-981828320335 -\
    48 2042;6371868312333 -51 2041;5921734619939 -50 2043"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (16 : Fin 339) 80 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (16 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (16 : Fin 339)) 4503599627370496 true 80 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-1582614957315 -50 2044;273260054\
    829 -47 2046;743937656781 -50 2045;2337110538709 -49 2047;1512385160969 -51 2048;305264160771\
    9 -50 2050;-4827004316385 -51 2049;2241526264769 -50 2052;2355579877855 -50 2051;-959770614214\
    3 -51 2053;13759759554159 -51 2055;8520263127869 -50 2054;1015128920389 -49 2056;-335141344559\
    7 -50 2057;-8355984913369 -51 2058;-835837515151 -50 2060;9163459152685 -50 2059;10851641293 -\
    51 2062;-5529145139917 -51 2061;-514805127319 -48 2063;3056894560359 -50 2064;12706074616065 -\
    51 2066;1455474618505 -50 2065;13098434008779 -51 2067;3285936380425 -50 2068;-82925068039 -4\
    5 2069;23785287405 -48 2071;-1217681780119 -51 2070;7572131984195 -51 2074;-5377597550015 -51 \
    2075;9989666588385 -51 2072;-4362573145619 -51 2073;-17541561989421 -51 2076;3004200764879 -4\
    8 2077;409952206233 -50 2080;6346275056895 -50 2081;-3549144182017 -49 2078;2709964273525 -49 \
    2079;-1770746588513 -49 2082;-1944937952953 -50 2083;-1869986627523 -50 2084;-8662399130417 -5\
    1 2085;3695359758541 -50 2086;15213200948449 -51 2088;-9403285577249 -51 2087;-4712132787057 -\
    50 2089;-1993752080731 -51 2090;9408812816169 -51 2092;-1706965425521 -50 2091;2724227291165 -\
    50 2093;-1090577107731 -51 2094;-6254232977695 -50 2095;8562609250041 -51 2097;2887209236365 -\
    51 2096;7700690420319 -51 2098;-5596723361955 -51 2100;-2036147986119 -50 2099;-2050117819984\
    9 -51 2101;-883050473113 -50 2102;8945343190715 -51 2103;3260937777841 -51 2104;-375309020759\
    3 -50 2106;1624318502705 -49 2105;1298501536007 -51 2107"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (16 : Fin 339) 144 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (16 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (16 : Fin 339)) 4503599627370496 true 144 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "1285209234753 -51 2108;-108615266\
    5233 -50 2110;-696936955507 -48 2109;-1857986854659 -48 2111;-17340277620833 -51 2112;27595712\
    50359 -51 2113;-2694988780961 -50 2114;-1946453011763 -48 2156;-14501837063441 -51 2155;187221\
    4520971 -50 2157;1653972706367 -48 2159;200372221767 -50 2158;7081365568521 -51 2160;774447719\
    239 -51 2161;4127418059353 -51 2162;3270828039719 -50 2163;-2891628939853 -50 2165;-2902333428\
    387 -51 2164;-11624327600013 -51 2166;-1425279681313 -49 2167;-3500160536921 -51 2169;-4652913\
    55675 -48 2168;-12117020589903 -51 2170;-3821950173 -41 2171;2078134114435 -51 2172;-381771635\
    7695 -50 2173;210663683029 -50 2175;60153023453 -50 2174;2000554000463 -51 2176;5834473797687 \
    -51 2178;7008952811107 -51 2177;-8047569593753 -51 2179;-214219123573 -51 2180;-4504286728219 \
    -51 2181;1962111688603 -49 2182;8565774708863 -51 2183;-2554737433545 -50 2185;-8575671990421 \
    -51 2184;-2681042963625 -51 2186;-1150122230313 -50 2187;-12790163404305 -51 2189;128817759805\
    99 -51 2188;1747884335681 -51 2190;1000220161679 -50 2191;-1488925505535 -51 2192;267856836240\
    1 -51 2193;-679500328197 -48 2194;10394845432179 -51 2116;-12303655766065 -51 2115;-1105717894\
    8647 -50 2117;2355591891477 -48 2119;-3952872123849 -50 2118;-8000606935609 -51 2120;172287029\
    0651 -51 2121;5122118129439 -50 2122;584060054977 -50 2123;1321987673337 -49 2125;-29269182057\
    97 -49 2124;-1052442241393 -50 2126;-976060435175 -48 2127;14498555246835 -51 2129;-3350438383\
    411 -51 2128;-703626392685 -51 2130;-7325985560731 -51 2131"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (16 : Fin 339) 208 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (16 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (16 : Fin 339)) 4503599627370496 true 208 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-2297936974361 -50 2132;286542864\
    109 -49 2133;-2406522510137 -51 2135;-11032561744595 -51 2134;817953222691 -48 2136;8847428340\
    7 -47 2138;1283169795109 -48 2137;641907565197 -46 2139;-8672623118595 -51 2140;-379010285085\
    5 -51 2141;8739134228267 -51 2142;1380455913815 -51 2143;426650906559 -46 2145;-23679746047 -4\
    6 2144;-5521606245649 -51 2146;5853930476493 -51 2147;2358778556231 -50 2149;-161057660267 -5\
    1 2148;8532424715591 -51 2150;-1170326641169 -49 2151;-14267154993111 -51 2152;-121569270031 -\
    44 2153;-3313523764857 -51 2154;1061538987359 -50 2196;-100793378005 -45 2195;-7255526327709 -\
    50 2197;5566484117947 -51 2199;-2526180201033 -49 2198;-313578547079 -48 2200;-278425115669 -5\
    1 2201;-2676817947629 -50 2203;-567354193561 -51 2202;12738805569835 -51 2204;-1031805443603 -\
    48 2206;-3954948034775 -51 2205;-2745358351717 -51 2207;3894849457209 -51 2208;-2484474308941 \
    -50 2210;-4723449982599 -51 2209;935198279137 -50 2211;-7343471912993 -50 2212;10897656950115 \
    -51 2214;4076121355727 -49 2213;1161653652979 -49 2215;-6658535355689 -51 2217;-1898975060517 \
    -50 2216;5563556233639 -50 2218;16906917374147 -51 2220;-148454673089 -48 2219;3152131937187 -\
    51 2221;280521484101 -50 2222;1775047991091 -51 2223;59918455801 -46 2225;4037644607381 -51 22\
    24;18946706986201 -51 2226;5422840177473 -50 2228;6667419680245 -50 2227;10293492837915 -51 22\
    29;697480293919 -50 2230;5575588432291 -50 2232;333380391285 -45 2231;4137841683021 -50 2233;-\
    3176852743007 -50 2234;-663285337119 -48 2235"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (16 : Fin 339) 272 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (16 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (16 : Fin 339)) 4503599627370496 true 272 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "-7653680252497 -51 2237;-17283709\
    8503 -47 2236;-2655622850149 -51 2238"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (16 : Fin 339) 336 3 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (16 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (16 : Fin 339)) 4503599627370496 true 336 3 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-663285337119 -48 27039119511126528;1\
    0293492837915 -51 27039119509029376;5422840177473 -50 27039119506932224;6667419680245 -50 \
    27039119504835072;4137841683021 -50 27039119502737920;5575588432291 -50 27039119500640768;\
    333380391285 -45 27039119498543616;-2655622850149 -51 27039119364325888;-7653680252497 -5\
    1 27039119232205312;-172837098503 -47 27039119230108160;697480293919 -50 27039119102185472\
    \x3b-3176852743007 -50 27039119095890432;935198279137 -50 27039115079843848;-274535835171\
    7 -51 27039115075649600;1161653652979 -49 27039115075649544;-2484474308941 -50 27039115073\
    552392;-4723449982599 -51 27039115065163784;5563556233639 -50 27039114945626113;1894670698\
    6201 -51 27039114939335168;-1031805443603 -48 27039114939334720;10897656950115 -51 2703911\
    4939334664;-6658535355689 -51 27039114939334657;59918455801 -46 27039114937237505;31521319\
    37187 -51 27039114930946560;-3954948034775 -51 27039114930946112;4076121355727 -49 2703911\
    4930946056;-1898975060517 -50 27039114930946049;16906917374147 -51 27039114928849408;40376\
    44607381 -51 27039114928848897;-148454673089 -48 27039114926751745;3894849457209 -51 27039\
    114807218176;-7343471912993 -50 27039114796728328;280521484101 -50 27039114792534528;17750\
    47991091 -51 27039114792534017;-1488925505535 -51 27036986858541056;-679500328197 -48 2703\
    6986856443904;2678568362401 -51 27036986852249600;-2681042963625 -51 27036986850152448;-85\
    75671990421 -51 27036986848055296;1747884335681 -51 27036986841763840;12881775980599 -51 2\
    7036986839666688;-3313523764857 -51 27036986724323328;-14267154993111 -51 2703698672222617\
    6;-121569270031 -44 27036986718031872;-2554737433545 -50 27036986715963392;426650906559 -4\
    6 27036986715934720;-1150122230313 -50 27036986713866240;-5521606245649 -51 27036986713837\
    568;5853930476493 -51 27036986711740416;-23679746047 -46 27036986709643264;-8072606291843 \
    -51 27036986707546112;10532865038949 -51 27036986705448960;-1170326641169 -49 270369867033\
    51808;-161057660267 -51 27036986701254656;-3817716357695 -50 27036847808974848;-4652913556\
    75 -48 27036847806906368;-12117020589903 -51 27036847672688640;2078134114435 -51 270368473\
    39212800;8565774708863 -51 27036847339209216;-2902333428387 -51 27036847337144320;60153023\
    453 -50 27036847337112064;2000554000463 -51 27036847332917760;1962111688603 -49 2703684732\
    8723008;7008952811107 -51 27036847322432000;-3821950173 -41 27036847272103936;-14252796813\
    13 -49 27036847270035456;-4504286728219 -51 27036847261614144;-214219123573 -51 2703684725\
    5323136;5499197354957 -50 27036847204995072;-11624327600013 -51 27036847202926592;28654286\
    4109 -49 27036847202897920;-703626392685 -51 27036847198703616;-976060435175 -48 270368471\
    96606464;1321987673337 -49 27036847194509312;210663683029 -50 27036847194505280;-105244224\
    1393 -50 27036847190315008;-2297936974361 -50 27036847188217856;-8047569593753 -51 2703684\
    7188214272;-7325985560731 -51 27036847186120704;-3350438383411 -51 27036847184023552;-2891\
    628939853 -50 27036847068708864;-2406522510137 -51 27036847068676608;1380455913815 -51 270\
    36847068676160;817953222691 -48 27036847064481856;7250062332199 -51 27036847053996544;8739\
    134228267 -51 27036847053996096;-8672623118595 -51 27036847051899392;-3790102850855 -51 27\
    036847051898944;-2926918205797 -49 27036847049805824;641907565197 -46 27036847049802240;-1\
    1032561744595 -51 27036847049801792;1283169795109 -48 27036847045607488;-2694988780961 -5\
    0 27035887212695552;2759571250359 -51 27035887210598400;-3753090207593 -50 270358872043069\
    44;322963846345 -48 27035887200112640;1624318502705 -49 27035887198015488;-1086152665233 -\
    50 27035887195918336;-32204172458105 -51 27035887191724032;-696936955507 -48 2703588718962\
    6880;23785287405 -48 27034787701067776;-6524886134615 -51 27034787694776320;-514805127319 \
    -48 27034787692679168;6124640762011 -51 27034787688484864;-5529145139917 -51 2703478768638\
    7712;13098434008779 -51 27034787684290560;19277947376915 -51 27034787680096256;14554746185\
    05 -50 27034787677999104;3052641607719 -50 27034513091624960;-4827004316385 -51 2703451308\
    7430656;1512385160969 -51 27034513085333504;2337110538709 -49 27034513083236352;2732600548\
    29 -47 27034513079042048;743937656781 -50 27034513076944896;5921734619939 -50 270345130098\
    36032;-1582614957315 -50 27034512942727168;-835837515151 -50 27034512823160832;91634591526\
    85 -50 27034512818966528;-8355984913369 -51 27034512816869376;-9597706142143 -51 270345128\
    14772224;-981828320335 -48 27034512810606592;2241526264769 -50 27034512810577920;637186831\
    2333 -51 27034512808509440;2355579877855 -50 27034512808480768;1015128920389 -49 270345128\
    06383616;-3351413445597 -50 27034512804286464;13759759554159 -51 27034512802189312;8520263\
    127869 -50 27034512800092160;-1090577107731 -51 27034373773623296;9408812816169 -51 270343\
    73769428992;-1706965425521 -50 27034373767331840;-6254232977695 -50 27034373700222976;2724\
    227291165 -50 27034373498896384;-1993752080731 -51 27034373431787520;8945343190715 -51 270\
    34373303828992;15213200948449 -51 27034373299666944;8562609250041 -51 27034373299634688;-9\
    403285577249 -51 27034373297569792;2887209236365 -51 27034373297537536;3260937777841 -51 2\
    7034373295440384;7700690420319 -51 27034373289148928;-883050473113 -50 27034373287051776;-\
    5596723361955 -51 27034373284954624;-2036147986119 -50 27034373282857472;-4712132787057 -5\
    0 27034373163352064;-20501178199849 -51 27034373148639744;-7255526327709 -50 2703031885050\
    6760;12738805569835 -51 27030318850506753;-313578547079 -48 27030318848409601;106153898735\
    9 -50 27030318844215304;-2676817947629 -50 27030318844215297;5566484117947 -51 27030318842\
    118145;-100793378005 -45 27030318835826696;-567354193561 -51 27030318835826689;-2526180201\
    033 -49 27030318833729537;-278425115669 -51 27030318699511809;-14884893031985 -51 27025991\
    670960128;-970599230729 -48 27025991668862976;2676142872973 -50 27025991666765824;91802490\
    94525 -51 27025991664668672;-1895723600017 -50 27025991662571520;-3552430124389 -50 270259\
    91658377216;-3620365258415 -50 27025991656280064;-489069550497 -51 27025991654182912;-2647\
    631490907 -50 27025991601754112;-15388524870367 -51 27025991599656960;-7341795892213 -51 2\
    7025991595491328;1198789089787 -50 27025991595462656;-11206873601055 -51 27025991593365504\
    \x3b-2395051643911 -51 27025991591268352;14000073666969 -51 27025991587074048;-86406935433\
    73 -51 27025991584976896;-14501837063441 -51 27025923421241352;200372221767 -50 2702592341\
    9144200;3270828039719 -50 27025923352035336;1872214520971 -50 27025923219914816;7081365568\
    521 -51 27025923217817608;4127418059353 -51 27025923083599880;-1946453011763 -48 270259229\
    51479360;10394845432179 -51 27025922951479304;1002391149461 -46 27025922949382152;58406005\
    4977 -50 27025922947285000;-11057178948647 -50 27025922945187848;-8000606935609 -51 270259\
    22943090696;5122118129439 -50 27025922938896392;-12303655766065 -51 27025922936799240;-395\
    2872123849 -50 27025922934702088;774447719239 -51 27025922882273288;1722870290651 -51 2702\
    5922867593224;5651526532921 -50 27025920803995656;1119973515151 -49 27025920801898504;-229\
    9573498079 -48 27025920799801352;-9130837823679 -51 27025920797704200;-6502176399135 -50 2\
    7025920795607048;12201995220297 -50 27025920791412744;892776765971 -50 27025920789315592;-\
    3614682146035 -51 27025920787218440;3660692388949 -51 27025920653000712;4293383176159 -51 \
    27025715115360256;15787636160803 -51 27025715113263104;-10568115814691 -51 270257150461542\
    40;-2180570063383 -51 27025714911936512;-1987544067645 -51 27025714846924800;525789994073 \
    -48 27025714844827648;1088526800447 -47 27025714842730496;-4037815793071 -51 2702571483853\
    6192;11218435268197 -51 27025714836439040;-3600352270745 -51 27025714777718784;-1296766403\
    1525 -51 27025714769330176;-7223837230803 -51 27025714710609920;6799905880407 -50 27025714\
    702221312;3360244060315 -51 27025714645565952;-3960440086323 -49 27025714643501056;-590815\
    0025667 -50 27025714643468800;512953852191 -47 27025714641371648;2026214682293 -50 2702571\
    4637177344;-1093133414065 -51 27025714635112448;-6989160395419 -51 27025714635080192;-6979\
    712109229 -51 27025714632983040;10017036670601 -51 27025714630885888;5015510951015 -51 270\
    25714628788736;-12989855013451 -51 27025714511348224;-476689121375 -46 27025714509283328;-\
    6513910884117 -51 27025714509251072;480175062183 -51 27025714507153920;-9274705232693 -51 \
    27025714502959616;5460835004619 -51 27025714500894720;9186177989299 -51 27025714500862464;\
    670805688653 -48 27025714498765312;9132734247465 -51 27025714496668160;143856761077 -50 27\
    025714494571008;1496069959621 -49 27025714490376704;-5377597550015 -51 27025437888610312;6\
    346275056895 -50 27025437886513160;-4362573145619 -51 27025437882318856;2709964273525 -49 \
    27025437880221704;-8662399130417 -51 27025437813112840;3695359758541 -50 27025437746003976\
    \x3b3004200764879 -48 27025437613883456;-1944937952953 -50 27025437611786248;-101466989616\
    3 -50 27025358431715840;-1677095688623 -48 27025358429618688;-2190488812575 -48 2702535842\
    5424384;3798262471299 -50 27025358423327232;-32704349553223 -51 27025358289109504;11458065\
    304983 -51 27025358154891776;4900022962057 -49 27025358029062656;-5578557899995 -51 270253\
    58026969088;10327722612947 -51 27025358026965504;16075215325727 -51 27025358022771200;-634\
    5188883485 -51 27025358020674048;14201720038269 -50 27025358016479744;-14368336244803 -51 \
    27025358012285440;-418439415713 -50 27025358010188288;15072655099349 -51 27025358008091136\
    \x3b-614581926693 -50 27023792578498560;-2123166884331 -50 27023792574304256;255692504084\
    5 -51 27023792572207104;9281468954729 -51 27023792570109952;638114988017 -48 2702379256591\
    5648;-3067740550641 -51 27023792563818496;-292595827145 -46 27023792561721344;-50904558215\
    95 -51 27023243091148800;1365337598313 -47 27023243086954496;-5629006033873 -51 2702324308\
    2760192;3307682706615 -51 27023242822684672;-704677572397 -50 27023242818490368;-159713235\
    8979 -48 27023242816393216;-1450996980107 -49 27023242814296064;1581175354535 -50 27023242\
    812198912;-1611055741259 -50 27023242810101760;-13825609264805 -51 27023242808004608;-7190\
    079563983 -51 27023242805907456;-4412963230935 -51 22518543679492608;-2160248457533 -50 22\
    518543679489024;7641717580127 -51 22518543679488576;1804993115479 -48 22518543679488520;-1\
    869986627523 -50 22518543679488513;-2665236188427 -48 22518543677395456;-1528511187 -43 22\
    518543677391424;-10103052769635 -51 22518543677391368;-17541561989421 -51 2251854367739136\
    1;275432382711 -48 22518543675298304;-313749997689 -50 22518543675294272;9456936152253 -5\
    1 22518543675294216;7572131984195 -51 22518543675294209;4067576213815 -51 2251854367320115\
    2;-427951812663 -48 22518543673197120;-781639940687 -49 22518543673197064;9989666588385 -5\
    1 22518543673197057;-1377258392459 -51 22518543671104000;1554674294333 -49 225185436711004\
    16;170464653169 -49 22518543671099968;-19942807909245 -51 22518543671099912;-177074658851\
    3 -49 22518543671099905;-137074802505 -45 22518543669006848;984680208833 -50 2251854366900\
    2760;409952206233 -50 22518543669002753;-1176589503601 -49 22518543666909696;3969250777088\
    5 -52 22518543666906112;-405201242731 -49 22518543666905664;4354601109989 -51 225185436669\
    05608;-3549144182017 -49 22518543666905601"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 16 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ)
    orbit (16 : Fin 339) 16 323 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (16 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (16 : Fin 339) 16 64 259 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (16 : Fin
      339) 80 64 195 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (16 : Fin
      339) 144 64 131 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (16 : Fin
      339) 208 64 67 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (16 : Fin
      339) 272 64 3 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq, part320_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 16 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 16 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows016Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows017Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 17 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "21834143288659 -50 2239;156421830\
    29 -43 2241;1970674695343 -49 2242;8237467292477 -51 2243;7279679431251 -50 2244;-107029832254\
    07 -51 1932;4943219862811 -50 2246;3366925610063 -51 1930;3038103219807 -49 2245;1281991865466\
    9 -51 2247;4325069421469 -50 2248;-15966062561725 -51 682;-15489126875 -49 1012;2111811152992\
    5 -51 680;5454296065897 -51 1010;1158896193105 -50 1334;19833938526477 -51 1534;1568393920932\
    9 -51 1732;-25901533621901 -51 2249;-13702250567539 -51 2250;-7510435953791 -51 2252;-27923943\
    97129 -47 2251;25731411358231 -51 2253;3205603524427 -51 2254;-39846115064685 -51 2256;-180997\
    63760295 -50 2255;-8023721490603 -49 2257;-47900845207653 -51 2258;1291214007155 -50 2259;5902\
    127784413 -50 2305;-12180511089993 -50 2306;-5106899783191 -51 2303;7022820110843 -50 2304;112\
    01136572573 -51 2307;-1120902422379 -47 2308;1355719876277 -51 2311;-36025629240835 -51 2312;5\
    572245417697 -51 2309;-11791925347763 -50 2310;-7232194758453 -50 2313;-15044056500609 -51 231\
    4;6795286134115 -51 2315;-26608978921115 -51 2316;-33891401945175 -51 2317;11736558631349 -50 \
    2319;8343670646387 -50 2318;2546084658301 -48 2320;-12906134240119 -51 2321;-11038452253689 -5\
    0 2323;-8493681894149 -51 2322;660070455307 -49 2324;-11364258042525 -51 2325;11255229601765 -\
    51 2326;-5743236100037 -51 2328;24584232342585 -51 2327;-1046543670529 -50 2329;-21084653855 -\
    45 2331;-1719979447957 -48 2330;-2008935871327 -51 2332;-14889370388539 -51 2333;1873784804861\
    1 -51 2334;108808493285 -48 2335;1695742459003 -49 2337;154970447277 -50 2336"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (17 : Fin 339) 17 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (17 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (17 : Fin 339)) 4503599627370496 true 17 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "1916798413099 -51 2338;9786056439\
    785 -50 2339;-20226343139381 -51 2341;-7378599467651 -49 2340;3032358524649 -50 2342;779459246\
    8895 -51 2343;18847512409165 -50 2344;12175513270537 -51 2345;-2559364396149 -49 2262;-1559936\
    0281 -49 2263;818212926707 -46 2260;74569323979 -45 2261;-6682578569287 -50 2264;1077448885633\
    7 -49 2265;-5359914064839 -50 2268;-5330198141025 -51 2269;1728239081067 -49 2266;-99568903802\
    7 -50 2267;-147955824775 -49 2270;412977875647 -45 2271;2842361925221 -51 2272;1582555730035 -\
    49 2273;55208718529531 -51 2274;-5443292649985 -50 2276;-1559354623829 -50 2275;1050841287669 \
    -47 2277;6246901051153 -51 2278;-16749269983751 -51 2280;-15779207983951 -51 2279;105290192939\
    77 -50 2281;1350393805639 -50 2282;-753662759127 -51 2283;14393823138811 -51 2285;151784742106\
    9 -51 2284;4570574776875 -50 2286;-1370819630405 -50 2288;8375184512721 -50 2287;952441567979 \
    -51 2289;1506981353875 -49 2290;1148480175003 -49 2291;1562491839033 -50 2292;2473472888291 -5\
    1 2294;8338871742963 -50 2293;9080065313501 -51 2295;-854336381135 -50 2296;-9594785679527 -5\
    0 2298;208899823411 -51 2297;2359997303075 -49 2299;-6625490477355 -51 2300;17350926494825 -5\
    1 2301;3673448773691 -50 2302;-33212346589235 -51 2347;-1132158988493 -51 2346;921160377313 -4\
    6 2348;-2183995597193 -49 2350;4428933009025 -51 2349;-47017242515 -49 2351;-4165680539693 -5\
    0 2352;-46930340043233 -51 2354;24258733592051 -51 2353;-3789572882651 -49 2356;5835759389159 \
    -50 2355;2634982155177 -50 2357;5537268111325 -50 2358"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (17 : Fin 339) 81 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (17 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (17 : Fin 339)) 4503599627370496 true 81 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "1041150693297 -48 2360;365238\
    193447 -51 2359;-6243824188695 -50 2361;-142300565235 -51 2362;1835832399027 -50 2364;1798\
    8550849479 -51 2363;6107668871587 -50 2366;-18842013712937 -51 2365;-23153953589615 -51 23\
    67;-25413707414289 -51 2369;-17851015189369 -51 2368;15106674577963 -51 2370;959365945902\
    3 -51 2371;4279936369365 -49 2372;-12889025698771 -50 2374;-2890221473907 -48 2373;2013383\
    875143 -48 2376;4208419845277 -51 2375;-4297254678787 -50 2377;2352234769719 -51 2378;-248\
    18149817865 -51 2380;2189834080195 -50 2379;-3846604201991 -51 2381;-5072776992249 -50 238\
    2;10456572577093 -51 2383;-3478502505071 -50 2385;-17233619323215 -51 2384;-1365907772619 \
    -50 2388;5114074278989 -50 2389;17605334163707 -51 2386;15874271654815 -50 2387;1258584807\
    2111 -51 2390;-1351700825451 -50 2391;4609150876943 -49 2394;-28233412259323 -50 2395;-529\
    317936263 -50 2392;-13050850036951 -50 2393;-206717327305 -51 2396;-2492942721355 -51 2397\
    \x3b-1083776126515 -49 2398;1759279323617 -51 2399;7654434666381 -49 2400;517786466323 -5\
    1 2402;3973633204557 -49 2401;-595271365817 -49 2403;11317304941993 -51 2404;293620937931 \
    -47 2406;-5961682921851 -51 2405;-1809611676109 -50 2407;1776298351021 -50 2408;-376167266\
    7229 -50 2409;9160058778751 -51 2411;19907178894517 -51 2410;-506359364053 -50 2412;130308\
    57305599 -51 2414;-8710833041281 -51 2413;-12292122257335 -50 2415;-16954970864327 -51 241\
    6;-69978428565 -50 2417;-98842390427 -49 2418;34713013144087 -51 2420;4700553092675 -51 24\
    19;641950391611 -49 2421;-3832893835205 -50 2422"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (17 : Fin 339) 145 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (17 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (17 : Fin 339)) 4503599627370496 true 145 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-2178209237315 -49 2424;11486\
    223343617 -51 2423;1167787024417 -51 2425;-10783566059111 -50 2426;-8289380577299 -51 2427\
    \x3b10707085818283 -51 2428;-6918637320135 -50 2470;-19936392970681 -51 2469;2886657224316\
    7 -51 2471;4462073087407 -50 2473;-7747285582503 -50 2472;13085097108243 -50 2474;-9435686\
    480425 -51 2475;3151714786995 -51 2476;-3246794333369 -50 2477;-3620019177255 -51 2479;-16\
    997406086061 -51 2478;-3254026396511 -51 2480;2001960451107 -49 2481;-1633637702523 -51 24\
    83;3115453530841 -51 2482;3395416106735 -51 2484;2613425353101 -49 2485;648291280813 -50 2\
    486;17069592532141 -51 2487;-1075757603825 -47 2489;-6552574194967 -51 2488;-573944635589\
    9 -50 2490;11120819558951 -51 2492;1136484173149 -49 2491;5638238696545 -51 2493;-34395905\
    23709 -51 2494;-7070595472681 -51 2495;-2230521306973 -48 2496;16223848282329 -51 2497;-37\
    03309813331 -49 2499;-1354542125901 -51 2498;-964666118281 -49 2500;1986656222903 -50 2501\
    \x3b-37810065429509 -51 2503;25258159528135 -51 2502;4944206394461 -51 2504;153409039869 -\
    45 2505;-1078968338939 -48 2506;-12344599412741 -51 2507;12589666498627 -50 2508;285642539\
    43 -47 2430;-156193718793 -50 2429;26806223632013 -51 2431;-1956933441327 -49 2433;-214805\
    07316343 -50 2432;1549325330141 -51 2434;111713253597 -43 2435;-11940037099433 -51 2436;-1\
    1362681847955 -50 2437;-7105372972039 -51 2439;20766041278877 -51 2438;-3634912140283 -50 \
    2440;-267564917749 -47 2441;239371058983 -47 2443;-38679311205 -45 2442;3738570055119 -50 \
    2444;-40492820425 -48 2445;144148072183 -51 2446"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (17 : Fin 339) 209 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (17 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (17 : Fin 339)) 4503599627370496 true 209 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-3747504581577 -50 2447;311701993\
    9577 -50 2449;8699527924559 -50 2448;5375648957193 -51 2450;8620343587007 -51 2452;-2058164282\
    7787 -51 2451;-5966973599555 -51 2453;-202387829427 -51 2454;2013849259335 -50 2455;1067517118\
    951 -51 2456;-9587838895415 -50 2457;-51707842607 -48 2459;2052054652049 -50 2458;-29410037349\
    7 -46 2460;-87048801827 -46 2461;4974552214793 -50 2463;-29621336853411 -51 2462;161548068609\
    7 -50 2464;4863128667953 -51 2465;-29683811257897 -51 2466;8282808549 -41 2467;-821016084971 -\
    51 2468;4528055944099 -51 2510;-1428271369831 -51 2509;1089795416081 -50 2511;7161493681621 -5\
    1 2513;-13866289949537 -51 2512;-6731660501653 -50 2514;7216637513593 -51 2515;-6965096454737 \
    -49 2517;-2524057321181 -48 2516;-16891148006439 -51 2518;-8329785238155 -51 2520;-27757913544\
    7 -51 2519;-6040705128191 -51 2521;16573389756073 -51 2522;-4451305671517 -51 2524;93805399119\
    03 -50 2523;-3537714743903 -51 2525;4978966907837 -51 2526;-22178200102979 -51 2528;-934300933\
    5493 -50 2527;-11269759282923 -51 2529;-4495284856787 -51 2531;23156296217015 -51 2530;6950741\
    03437 -50 2532;-613377298955 -48 2534;-5496442317073 -51 2533;12505042983625 -51 2535;-3482583\
    7360061 -51 2536;10802832623541 -50 2537;-11589148860833 -51 2539;3626843499829 -49 2538;72387\
    69318881 -50 2540;12534063974879 -51 2542;-3524964255993 -50 2541;450871611673 -47 2543;237512\
    65366149 -51 2544;1388626479859 -51 2546;-246338392575 -48 2545;20259000998209 -51 2547;705399\
    7229045 -51 2548;-9584245872949 -51 2549;-1978579573771 -50 2551"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (17 : Fin 339) 273 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (17 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (17 : Fin 339)) 4503599627370496 true 273 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "4161666444765 -50 2550;-207973669\
    1125 -50 2552"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (17 : Fin 339) 337 2 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (17 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (17 : Fin 339)) 4503599627370496 true 337 2 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-9584245872949 -51 50265455;202590009\
    98209 -51 50265453;1388626479859 -51 50265452;-246338392575 -48 50265451;450871611673 -47 \
    50265387;12534063974879 -51 50265324;-3524964255993 -50 50265323;-2079736691125 -50 502652\
    27;-1978579573771 -50 50265164;4161666444765 -50 50265163;7053997229045 -51 50265131;23751\
    265366149 -51 50265099;10802832623541 -50 50264431;12505042983625 -51 50264429;-6133772989\
    55 -48 50264428;-5496442317073 -51 50264427;695074103437 -50 50264363;-4495284856787 -51 5\
    0264300;23156296217015 -51 50264299;7238769318881 -50 50264203;-11589148860833 -51 5026414\
    0;3626843499829 -49 50264139;-34825837360061 -51 50264107;4978966907837 -51 50263407;-3537\
    714743903 -51 50263405;-4451305671517 -51 50263404;9380539911903 -50 50263403;-86552322055\
    57 -50 50263179;-15253992670567 -50 50263116;-18963597806433 -51 50263115;16573389756073 -\
    51 50263051;7216637513593 -51 50262383;-6731660501653 -50 50262381;7161493681621 -51 50262\
    380;-13866289949537 -51 50262379;-14711557174277 -51 50262155;-23332329874849 -51 50262092\
    \x3b-21620729939279 -51 50262091;-1078968338939 -48 50066831;4944206394461 -51 50066829;25\
    258159528135 -51 50066828;-29683811257897 -51 50066799;1615480686097 -50 50066797;-2786096\
    0999923 -51 50066796;-29621336853411 -51 50066795;12589666498627 -50 50066732;-82101608497\
    1 -51 50066731;-12344599412741 -51 50066668;8282808549 -41 50066667;153409039869 -45 50066\
    636;4863128667953 -51 50066635;-964666118281 -49 50066572;-294100373497 -46 50066571;-1354\
    542125901 -51 50066540;-51707842607 -48 50066539;-3703309813331 -49 50066508;205205465204\
    9 -50 50066507;1986656222903 -50 50066444;-87048801827 -46 50066443;-7070595472681 -51 500\
    65807;5638238696545 -51 50065805;1136484173149 -49 50065804;2013849259335 -50 50065775;-59\
    66973599555 -51 50065773;9870581572979 -50 50065772;-20581642827787 -51 50065771;162238482\
    82329 -51 50065708;-9587838895415 -50 50065707;-2230521306973 -48 50065644;1067517118951 -\
    51 50065643;-3439590523709 -51 50065612;-202387829427 -51 50065611;-5739446355899 -50 5006\
    5548;5375648957193 -51 50065547;-6552574194967 -51 50065516;3117019939577 -50 50065515;-10\
    75757603825 -47 50065484;8699527924559 -50 50065483;2613425353101 -49 50001295;33954161067\
    35 -51 50001293;3115453530841 -51 50001292;-40492820425 -48 50001263;3738570055119 -50 500\
    01261;2196299241205 -51 50001260;-38679311205 -45 50001259;17069592532141 -51 50001196;-37\
    47504581577 -50 50001195;648291280813 -50 50001132;144148072183 -51 50001131;-325402639651\
    1 -51 50001036;-3634912140283 -50 50001035;-16997406086061 -51 50001004;-7105372972039 -5\
    1 50001003;-3620019177255 -51 50000972;20766041278877 -51 50000971;2001960451107 -49 50000\
    908;-267564917749 -47 50000907;-9435686480425 -51 50000271;13085097108243 -50 50000269;-77\
    47285582503 -50 50000268;111713253597 -43 50000239;1549325330141 -51 50000237;54820620475\
    3 -50 50000236;-21480507316343 -50 50000235;-3246794333369 -50 50000172;-11362681847955 -5\
    0 50000171;3151714786995 -51 50000108;-11940037099433 -51 50000107;28866572243167 -51 5000\
    0012;26806223632013 -51 50000011;-19936392970681 -51 49999980;28564253943 -47 49999979;-69\
    18637320135 -50 49999948;-156193718793 -50 49999947;-8289380577299 -51 49935727;1167787024\
    417 -51 49935725;-2178209237315 -49 49935724;11486223343617 -51 49935723;10707085818283 -5\
    1 49935659;-10783566059111 -50 49935563;641950391611 -49 49935499;34713013144087 -51 49935\
    436;4700553092675 -51 49935435;-3832893835205 -50 49935371;-69978428565 -50 49934703;-1229\
    2122257335 -50 49934701;13030857305599 -51 49934700;-8710833041281 -51 49934699;-988423904\
    27 -49 49934635;-16954970864327 -51 49934539;-506359364053 -50 49934475;9160058778751 -51 \
    49934412;19907178894517 -51 49934411;1776298351021 -50 49870191;-1809611676109 -50 4987018\
    9;293620937931 -47 49870188;-5961682921851 -51 49870187;-3761672667229 -50 49870123;-59527\
    1365817 -49 49869963;517786466323 -51 49869900;3973633204557 -49 49869899;11317304941993 -\
    51 49869835;1759279323617 -51 49869167;-2492942721355 -51 49869165;-28233412259323 -50 498\
    69164;-13050850036951 -50 49869163;7654434666381 -49 49869099;-1351700825451 -50 49868939;\
    5114074278989 -50 49868876;15874271654815 -50 49868875;10456572577093 -51 49804655;-384660\
    4201991 -51 49804653;-24818149817865 -51 49804652;2189834080195 -50 49804651;-347850250507\
    1 -50 49804524;-17233619323215 -51 49804523;-5072776992249 -50 49804491;-4297254678787 -5\
    0 49804427;2013383875143 -48 49804364;4208419845277 -51 49804363;2352234769719 -51 4980429\
    9;4279936369365 -49 49803503;-12889025698771 -50 49803500;-2890221473907 -48 49803499;1510\
    6674577963 -51 49803498;-25413707414289 -51 49803496;-17851015189369 -51 49803495;95936594\
    59023 -51 49803463;-23153953589615 -51 49803403;6107668871587 -50 49803336;-1884201371293\
    7 -51 49803335;-142300565235 -51 49739119;-6243824188695 -50 49739117;1041150693297 -48 49\
    739116;365238193447 -51 49739115;1835832399027 -50 49738988;17988550849479 -51 49738987;26\
    34982155177 -50 49738891;-3789572882651 -49 49738828;5835759389159 -50 49738827;5537268111\
    325 -50 49738763;-4165680539693 -50 49737967;-46930340043233 -51 49737964;24258733592051 -\
    51 49737963;-47017242515 -49 49737962;-2183995597193 -49 49737960;4428933009025 -51 497379\
    59;921160377313 -46 49737867;-33212346589235 -51 49737800;-1132158988493 -51 49737799;-958\
    4245872949 -51 49280367;20259000998209 -51 49280365;1388626479859 -51 49280364;-2463383925\
    75 -48 49280363;-2079736691125 -50 49280299;-1978579573771 -50 49280236;4161666444765 -50 \
    49280235;7053997229045 -51 49280203;450871611673 -47 49280139;12534063974879 -51 49280076;\
    -3524964255993 -50 49280075;23751265366149 -51 49280011;10802832623541 -50 49279215;723876\
    9318881 -50 49279213;-11589148860833 -51 49279212;3626843499829 -49 49279211;1250504298362\
    5 -51 49279209;-613377298955 -48 49279208;-5496442317073 -51 49279207;-34825837360061 -51 \
    49279175;695074103437 -50 49279111;-4495284856787 -51 49279048;23156296217015 -51 49279047\
    \x3b4978966907837 -51 49214831;-3537714743903 -51 49214829;-4451305671517 -51 49214828;938\
    0539911903 -50 49214827;-11269759282923 -51 49214763;-22178200102979 -51 49214700;-9343009\
    335493 -50 49214699;-6040705128191 -51 49214603;-8329785238155 -51 49214540;-277579135447 \
    -51 49214539;16573389756073 -51 49214475;7216637513593 -51 49213679;-16891148006439 -51 49\
    213677;-6965096454737 -49 49213676;-2524057321181 -48 49213675;-6731660501653 -50 49213673\
    \x3b7161493681621 -51 49213672;-13866289949537 -51 49213671;1089795416081 -50 49213575;452\
    8055944099 -51 49213512;-1428271369831 -51 49213511;18847512409165 -50 45611279;1217551327\
    0537 -51 45611275;3032358524649 -50 45611274;-7378599467651 -49 45611272;17350926494825 -5\
    1 45611247;3673448773691 -50 45611243;2359997303075 -49 45611242;-39415914498435 -51 45611\
    240;208899823411 -51 45611239;7794592468895 -51 45611208;-6625490477355 -51 45611207;19167\
    98413099 -51 45611176;9080065313501 -51 45611175;154970447277 -50 45611112;2473472888291 -\
    51 45611111;1695742459003 -49 45611080;8338871742963 -50 45611079;9786056439785 -50 456110\
    48;-854336381135 -50 45611047;18737848048611 -51 45609231;108808493285 -48 45609227;-20089\
    35871327 -51 45609226;-1719979447957 -48 45609224;1148480175003 -49 45609199;156249183903\
    3 -50 45609195;952441567979 -51 45609194;-2045528553765 -50 45609192;8375184512721 -50 456\
    09191;-14889370388539 -51 45609160;1506981353875 -49 45609159;-1046543670529 -50 45609128;\
    4570574776875 -50 45609127;24584232342585 -51 45609064;14393823138811 -51 45609063;-574323\
    6100037 -51 45609032;1517847421069 -51 45609031;-11364258042525 -51 45545743;1125522960176\
    5 -51 45545739;660070455307 -49 45545738;-8493681894149 -51 45545736;1350393805639 -50 455\
    45711;-753662759127 -51 45545707;10529019293977 -50 45545706;-38826174491129 -51 45545704;\
    -15779207983951 -51 45545703;2546084658301 -48 45545640;1050841287669 -47 45545639;8343670\
    646387 -50 45545576;-5443292649985 -50 45545575;11736558631349 -50 45545544;-155935462382\
    9 -50 45545543;-12906134240119 -51 45545512;6246901051153 -51 45545511;-26608978921115 -5\
    1 45543695;-33891401945175 -51 45543691;-15044056500609 -51 45543690;-11791925347763 -50 4\
    5543688;1582555730035 -49 45543663;55208718529531 -51 45543659;412977875647 -45 45543658;-\
    10338956845465 -49 45543656;-995689038027 -50 45543655;-1120902422379 -47 45543592;1077448\
    8856337 -49 45543591;7022820110843 -50 45543528;-15599360281 -49 45543527;-12180511089993 \
    -50 45543496;74569323979 -45 45543495;-1078968338939 -48 45086991;12589666498627 -50 45086\
    989;-12344599412741 -51 45086987;4944206394461 -51 45086985;25258159528135 -51 45086984;-8\
    21016084971 -51 45086927;-29683811257897 -51 45086925;8282808549 -41 45086923;-27860960999\
    923 -51 45086921;6524569961905 -50 45086920;4863128667953 -51 45086919;-29621336853411 -5\
    1 45086918;-964666118281 -49 45086825;-1354542125901 -51 45086824;-51707842607 -48 4508682\
    3;-294100373497 -46 45086822;-3703309813331 -49 45086761;1986656222903 -50 45086760;-87048\
    801827 -46 45086759;2052054652049 -50 45086758;16223848282329 -51 45082927;-7070595472681 \
    -51 45082925;-2230521306973 -48 45082923;1136484173149 -49 45082921;5638238696545 -51 4508\
    2889;-3439590523709 -51 45082857;-9587838895415 -50 45082831;2013849259335 -50 45082829;10\
    67517118951 -51 45082827;9870581572979 -50 45082825;-5966973599555 -51 45082824;-202387829\
    427 -51 45082823;-20581642827787 -51 45082822;-6552574194967 -51 45082761;3117019939577 -5\
    0 45082758;-5739446355899 -50 45082729;5375648957193 -51 45082726;-1075757603825 -47 45082\
    665;8699527924559 -50 45082662;17069592532141 -51 44955055;3115453530841 -51 44955053;3395\
    416106735 -51 44954989;2613425353101 -49 44954925;648291280813 -50 44954893;-374750458157\
    7 -50 44954831;2196299241205 -51 44954829;3738570055119 -50 44954827;-40492820425 -48 4495\
    4825;144148072183 -51 44954824;-38679311205 -45 44954822;-16997406086061 -51 44954765;-710\
    5372972039 -51 44954758;2001960451107 -49 44954733;-267564917749 -47 44954726;-32540263965\
    11 -51 44954701;-3634912140283 -50 44954694;-3620019177255 -51 44954637;20766041278877 -5\
    1 44954630;-3246794333369 -50 44946863;-7747285582503 -50 44946861;13085097108243 -50 4494\
    6797;-9435686480425 -51 44946733;3151714786995 -51 44946701;-11362681847955 -50 44946639;5\
    48206204753 -50 44946637;1549325330141 -51 44946635;111713253597 -43 44946633;-11940037099\
    433 -51 44946632;-21480507316343 -50 44946630;-19936392970681 -51 44946573;28564253943 -4\
    7 44946566;28866572243167 -51 44946509;26806223632013 -51 44946502;-6918637320135 -50 4494\
    6445;-156193718793 -50 44946438;1291214007155 -50 43514095;-8023721490603 -49 43514090;-39\
    846115064685 -51 43514088;-18099763760295 -50 43514087;-47900845207653 -51 43514055;257314\
    11358231 -51 43514023;-7510435953791 -51 43513928;-2792394397129 -47 43513927;320560352442\
    7 -51 43513895;-13702250567539 -51 43511887;4325069421469 -50 43511882;4943219862811 -50 4\
    3511880;3038103219807 -49 43511879;19833938526477 -51 43511877;15683939209329 -51 43511876\
    \x3b-15489126875 -49 43511875;5454296065897 -51 43511874;7279679431251 -50 43448559;197067\
    4695343 -49 43448554;21834143288659 -50 43448551;10707085818283 -51 42989775;-828938057729\
    9 -51 42989773;-2178209237315 -49 42989769;-20399345093805 -51 42989767;11486223343617 -5\
    1 42989766;34713013144087 -51 42989609;-2548993051983 -50 42989607;4700553092675 -51 42989\
    606;-69978428565 -50 42973423;-98842390427 -49 42973421;-16954970864327 -51 42973417;13030\
    857305599 -51 42973416;-8710833041281 -51 42973415;-12292122257335 -50 42973383;9160058778\
    751 -51 42973256;19907178894517 -51 42973255;-506359364053 -50 42973223;-3478502505071 -5\
    0 40892623;-3388523373061 -50 40892619;-3846604201991 -51 40892617;-34963703802363 -51 408\
    92615;2189834080195 -50 40892614;-4297254678787 -50 40892550;18459305770863 -51 40892455;4\
    208419845277 -51 40892454;-12889025698771 -50 40884431;-2890221473907 -48 40884428;4279936\
    369365 -49 40884427;15106674577963 -51 40884425;9593659459023 -51 40884424;-2541370741428\
    9 -51 40884423;-17851015189369 -51 40884422;-23153953589615 -51 40884358;6107668871587 -5\
    0 40884263;-18842013712937 -51 40884262;1835832399027 -50 40630479;17988550849479 -51 4063\
    0476;-142300565235 -51 40630475;-6243824188695 -50 40630473;1041150693297 -48 40630471;365\
    238193447 -51 40630470;2634982155177 -50 40630406;5537268111325 -50 40630374;-378957288265\
    1 -49 40630311;5835759389159 -50 40630310;-46930340043233 -51 40622287;24258733592051 -51 \
    40622284;-4165680539693 -50 40622283;-47017242515 -49 40622281;-2183995597193 -49 40622279\
    \x3b4428933009025 -51 40622278;921160377313 -46 40622214;-33212346589235 -51 40622119;-113\
    2158988493 -51 40622118;1776298351021 -50 40498543;293620937931 -47 40498540;-596168292185\
    1 -51 40498539;-3761672667229 -50 40498475;-1809611676109 -50 40498379;11317304941993 -51 \
    40498315;517786466323 -51 40498252;3973633204557 -49 40498251;-595271365817 -49 40498187;1\
    759279323617 -51 40482159;-28233412259323 -50 40482156;-13050850036951 -50 40482155;765443\
    4666381 -49 40482091;-2492942721355 -51 40481995;5114074278989 -50 40481868;1587427165481\
    5 -50 40481867;-1351700825451 -50 40481803;12175513270537 -51 7338220;18847512409165 -50 7\
    338219;3032358524649 -50 7338217;7794592468895 -51 7338216;-7378599467651 -49 7338215;2469\
    7824042207 -51 7338187;2359997303075 -49 7338185;-23020702487895 -50 7338183;208899823411 \
    -51 7338182;1916798413099 -51 7338119;9080065313501 -51 7338118;9786056439785 -50 7338056;\
    154970447277 -50 7338055;764800126021 -51 7338054;1695742459003 -49 7338023;8338871742963 \
    -50 7338022;108808493285 -48 7330028;18737848048611 -51 7330027;-2008935871327 -51 7330025\
    \x3b-14889370388539 -51 7330024;-1719979447957 -48 7330023;1562491839033 -50 7329996;11484\
    80175003 -49 7329995;952441567979 -51 7329993;1506981353875 -49 7329992;-2045528553765 -5\
    0 7329991;8375184512721 -50 7329990;-1046543670529 -50 7329927;4570574776875 -50 7329926;2\
    4584232342585 -51 7329863;14393823138811 -51 7329862;-5743236100037 -51 7329831;1517847421\
    069 -51 7329830;660070455307 -49 7075180;-8493681894149 -51 7075179;11255229601765 -51 707\
    5115;-11364258042525 -51 7075051;10529019293977 -50 7075020;-38826174491129 -51 7075019;-7\
    53662759127 -51 7075017;1350393805639 -50 7075015;-15779207983951 -51 7075014;-12906134240\
    119 -51 7074955;6246901051153 -51 7074950;2546084658301 -48 7074923;1050841287669 -47 7074\
    918;8343670646387 -50 7074891;-5443292649985 -50 7074886;11736558631349 -50 7074827;-15593\
    54623829 -50 7074822;-15044056500609 -51 7058796;-11791925347763 -50 7058795;-338914019451\
    75 -51 7058731;-26608978921115 -51 7058667;412977875647 -45 7058636;-10338956845465 -49 70\
    58635;55208718529531 -51 7058633;1582555730035 -49 7058631;-995689038027 -50 7058630;-1120\
    902422379 -47 7058539;10774488856337 -49 7058534;7022820110843 -50 7058507;-15599360281 -4\
    9 7058502;-12180511089993 -50 7058443;74569323979 -45 7058438;1291214007155 -50 3143883;-7\
    9995731170065 -51 3143880;-39846115064685 -51 3143879;-18099763760295 -50 3143878;14468507\
    441329 -50 3143782;-7510435953791 -51 3143719;-2792394397129 -47 3143718;-13702250567539 -\
    51 3127339;4325069421469 -50 3127336;4943219862811 -50 3127335;3038103219807 -49 3127334;1\
    5683939209329 -51 3127333;19833938526477 -51 3127331;-15489126875 -49 3127330;545429606589\
    7 -51 3127329;7279679431251 -50 2619595;1970674695343 -49 2619592;21834143288659 -50 26195\
    90;8237467292477 -51 27023243091148800;-25901533621901 -51 27023243091120128;284236192522\
    1 -51 27023243091116544;6795286134115 -51 27023243091116096;-1083776126515 -49 27023243091\
    116040;15642183029 -43 27023243086954496;1158896193105 -50 27023243086925824;-14795582477\
    5 -49 27023243086922240;-7232194758453 -50 27023243086921792;-206717327305 -51 27023243086\
    921736;-15966062561725 -51 27023243084828672;-9364108253401 -51 27023243084824640;46091508\
    76943 -49 27023243084824584;21118111529925 -51 27023243082731520;1728239081067 -49 2702324\
    3082727936;5572245417697 -51 27023243082727488;-529317936263 -50 27023243082727432;1281991\
    8654669 -51 27023242948513792;-6682578569287 -50 27023242948510208;11201136572573 -51 2702\
    3242948509760;12585848072111 -51 27023242948509704;-10702983225407 -51 27023242816393216;5\
    902127784413 -50 27023242816389632;-2559364396149 -49 27023242816389184;-1365907772619 -5\
    0 27023242816389128;3366925610063 -51 27023242814296064;818212926707 -46 27023242814292480\
    \x3b-5106899783191 -51 27023242814292032;17605334163707 -51 27023242814291976"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 17 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ)
    orbit (17 : Fin 339) 17 322 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (17 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (17 : Fin 339) 17 64 258 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (17 : Fin
      339) 81 64 194 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (17 : Fin
      339) 145 64 130 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (17 : Fin
      339) 209 64 66 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (17 : Fin
      339) 273 64 2 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq, part320_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  checked_rfl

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

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows017Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows018Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 18 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "35239293144867 -52 2553;10038\
    783689933 -51 2554;-9641617271763 -50 2555;-1385297566173 -49 2556;11577138421095 -51 1933\
    \x3b1224720841855 -51 2247;820514455091 -49 1933;2285493725211 -51 2247;4536231345783 -51 \
    2557;3578245221259 -51 2558;5384726681965 -51 683;-11251201475971 -51 1013;-4877644892009 \
    -51 683;1006734524603 -49 1013;-16652169738107 -51 1335;-3240636205273 -50 1535;1438029486\
    521 -47 1733;7495778856953 -51 2559;2149547722517 -51 2560;7768344953061 -51 2561;-3675370\
    092383 -50 2561;-10531095592719 -51 2562;-20941683239663 -51 2563;3316211660779 -51 2564;-\
    750511903479 -51 2564;-268581179869 -47 2565;-2860412340335 -48 2566;11389857825411 -51 25\
    67;1828634426221 -50 2568;-2039133508597 -51 2569;-6332136328207 -51 2570;7332325931 -44 2\
    571;-799327850845 -51 2572;-4329156413275 -51 2573;3802724038677 -51 2574;2091862653597 -5\
    1 2575;-13687867488499 -51 2576;3614043352757 -50 2577;7454438090385 -51 2578;-57305221297\
    01 -51 2579;-25195349649 -45 2580;3262947519735 -51 2581;4730724224937 -51 2582;1476370877\
    13 -51 2583;456020133201 -48 2584;6374995061829 -51 2585;108753350737 -46 2586;-1326487609\
    241 -49 2587;911052269 -46 2588;2784172334779 -49 2589;2502678221133 -51 2590;65990946347 \
    -48 2591;-4301871837957 -49 2592;341295449315 -51 2593;1852333028195 -50 2594;-41496234508\
    41 -49 2595;6261798672391 -51 2596;6132883434707 -51 2597;-7968315197701 -50 2598;-1812341\
    6074819 -51 2599;1470721158609 -51 2600;571845933631 -47 2601;629491205621 -51 2602;-15608\
    393216517 -51 2603"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (18 : Fin 339) 18 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (18 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (18 : Fin 339)) 4503599627370496 true 18 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "2373142211375 -51 2604;476225\
    8514469 -50 2605;-26642571827 -44 2606;-4663817124877 -51 2607;-701142444287 -51 2608;-685\
    1653342829 -51 2609;5583104814631 -50 2610;-3691893861521 -50 2570;2271054114231 -50 2571;\
    1492943752875 -49 2568;11860086110687 -51 2569;-3872432289669 -50 2572;-12220264871341 -5\
    0 2573;6054249793829 -50 2576;962805071381 -51 2577;-5455247855877 -49 2574;3613262860913 \
    -51 2575;-63125501033 -51 2578;2058073972045 -50 2579;1222517143251 -50 2580;-58420500368\
    1 -48 2581;-4471854768185 -50 2582;6578048656175 -50 2584;4401485265855 -50 2583;-28204854\
    845 -51 2585;-581683363163 -49 2586;-8051851500599 -50 2588;73620141527 -48 2587;302888023\
    329 -50 2589;2188113801283 -49 2590;5163558341099 -49 2591;-389539179933 -48 2593;13663571\
    39355 -49 2592;4360574219629 -51 2594;2815794611339 -50 2596;3467818844925 -51 2595;777780\
    5169261 -51 2597;-3691859854931 -51 2598;-3442676722777 -49 2599;-579564724173 -47 2600;-1\
    7822424978577 -51 2602;9971437439823 -51 2601;16319056828833 -51 2603;-4359675169433 -50 2\
    604;-542678549205 -48 2606;3592560011879 -50 2605;2557365422065 -50 2607;1488903526305 -5\
    0 2608;-6692490957751 -51 2609;-252970433597 -49 2610;3639794740529 -51 2611;322555645627\
    1 -50 2611;7916009903 -44 2612;2145872284263 -49 2613;695502561783 -49 2613;-722476703576\
    9 -51 2614;-72619362895 -46 2615;2321525188267 -49 2616;-10084982489 -45 2616;-10017434651\
    581 -51 2617;1019612386389 -51 2617;1752448452815 -49 2618;-1724365296225 -51 2619;-250472\
    66309 -48 2620"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (18 : Fin 339) 82 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (18 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (18 : Fin 339)) 4503599627370496 true 82 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "229123431001 -50 2620;23680208920\
    71 -49 2621;2818526404431 -49 2622;-1149753658161 -48 2623;-170034996643 -46 2623;466156277654\
    1 -51 2624;1392631382185 -50 2624;3109988194409 -50 2625;3328315521567 -51 2626;-735289594772\
    9 -51 2626;4764435311985 -51 2627;1708181146471 -49 2628;1124723339713 -49 2629;6132117959157 \
    -51 2630;-1029323867537 -51 2630;-12247520585633 -51 2631;1341814861337 -51 2631;876691081747\
    5 -50 2632;1477060978147 -51 2633;-9213561951319 -51 2634;-329719974465 -50 2634;-506558298487\
    7 -51 2635;-488654504055 -48 2636;-13514190447513 -51 2637;299681643147 -49 2638;-795519949794\
    5 -51 2638;6607999585547 -50 2639;-13031476949213 -51 2640;10145370658691 -51 2639;-6519773202\
    951 -51 2640;5500221609363 -51 2641;2507079053983 -50 2642;2880372193411 -51 2643;543604722536\
    7 -51 2644;-2020894003113 -49 2643;-2594269456797 -51 2644;-363444411323 -50 2645;-21641252219\
    75 -51 2646;-155146621393 -51 2647;-3691993369229 -50 2648;-11370532916633 -51 2649;-136152692\
    9123 -51 2650;-1284180549161 -49 2650;-2224628549677 -49 2651;4282144796403 -51 2652;-37375478\
    39485 -51 2653;-631445348919 -50 2653;1713980699507 -48 2654;-4236239959759 -51 2655;-16973404\
    20185 -48 2656;7609298792857 -51 2657;-4865130905775 -51 2657;-1879866912831 -49 2658;29002483\
    9499 -51 2659;5548556966421 -51 2659;-4871545838197 -51 2660;-4279715406367 -51 2661;-56494903\
    1817 -48 2662;-893272407741 -50 2663;-2283323567425 -51 2664;6440384335677 -51 2664;1051889440\
    085 -51 2665;-420901639967 -51 2666;11592840070435 -51 2667"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (18 : Fin 339) 146 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (18 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (18 : Fin 339)) 4503599627370496 true 146 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-498193996443 -50 2667;-217315002\
    7353 -51 2668;8864477058427 -51 2669;-7875527459913 -50 2670;3500941247093 -49 2671;-224258221\
    30783 -51 2672;7479012885807 -51 2673;-1494306808645 -51 2674;6068556181151 -51 2675;181616584\
    5067 -47 2676;2710154920653 -51 2677;-6201562303267 -50 2678;4264467203055 -49 2679;7327205200\
    717 -50 2680;-7187120688763 -51 2681;973834752473 -50 2682;-3694256226941 -50 2683;29929033249\
    97 -51 2684;1349837182549 -50 2685;-501714843785 -49 2686;1831287894021 -51 2687;301976816653 \
    -47 2688;1019221561447 -49 2689;12896313977 -44 2690;5523619166189 -51 2691;1105234640937 -50 \
    2692;-2133080403405 -51 2693;15359534902285 -51 2694;-461266187021 -51 2695;-3915530937521 -5\
    1 2696;896461983611 -51 2697;8534315087339 -51 2698;-1947241039585 -50 2699;4118914492241 -50 \
    2700;-8933607974005 -51 2701;-1353798529247 -51 2702;3240154050693 -51 2703;-12400119692023 -5\
    1 2704;5592448511961 -51 2705;4995342895735 -51 2706;-5970305376649 -50 2707;-4348178144699 -5\
    0 2708;-5339225045981 -51 2709;1078796062091 -48 2710;4232143961831 -51 2711;1896712516681 -4\
    9 2673;-892773040961 -51 2672;-13603049959165 -50 2674;13823177578463 -51 2676;-1261545833729\
    9 -51 2675;1623872149569 -51 2677;3544147581427 -51 2678;1300663006367 -48 2679;-291288967474\
    5 -51 2680;1023045926939 -49 2682;2674442810063 -50 2681;-30899644311 -46 2683;-2557436283701 \
    -51 2684;-4764252745535 -51 2686;2502869772125 -49 2685;874034451171 -51 2687;-1286674408591 -\
    49 2688;-171146156167 -47 2689;-381803651223 -50 2690"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (18 : Fin 339) 210 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (18 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (18 : Fin 339)) 4503599627370496 true 210 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "710608779741 -49 2692;-829343\
    168503 -48 2691;195616005531 -48 2693;596055766395 -48 2695;-2903692765153 -49 2694;611601\
    8937001 -51 2696;4727440412845 -51 2697;1793843585257 -51 2698;562567503323 -47 2699;-4410\
    698432905 -51 2700;3897828681481 -50 2702;1092795290211 -50 2701;1002279347421 -50 2703;42\
    7101366105 -51 2704;-120335044739 -50 2706;-1288106155177 -49 2705;197209458693 -47 2707;3\
    633206559159 -51 2708;-8981269231179 -51 2709;-5937992219179 -50 2710;1702268000795 -49 27\
    11;1784783059085 -51 2712;-8281540921267 -51 2712;-9751283515763 -51 2713;453667071713 -5\
    0 2714;-1779257543785 -51 2714;4741373159 -42 2715;5056550902733 -51 2716;-3547606281007 -\
    49 2717;-4996523277551 -50 2717;-14917457347623 -51 2718;-8069372018127 -51 2719;497522690\
    8931 -51 2719;-7852290770037 -51 2720;-1605442571059 -51 2721;1288512496437 -50 2722;-7548\
    076697053 -51 2722;2462604834567 -51 2723;-15122721337629 -51 2724;-2712724838887 -51 2725\
    \x3b7236835746913 -51 2725;233879725281 -47 2726;-4469820268429 -51 2727;5609760013461 -5\
    1 2727;2788407769273 -50 2728;-152415056359 -48 2729;2301379800649 -49 2729;-146254442927 \
    -45 2730;-368655574457 -50 2731;59697934225 -51 2732;-4938756289871 -51 2733;-102685149829\
    99 -51 2733;21213325951183 -51 2734;-1189650504567 -49 2735;-11425168339211 -51 2735;-7107\
    382743141 -51 2736;-1386270051837 -51 2737;7541577426947 -50 2738;2580553561913 -51 2738;1\
    8849058729549 -51 2739;-12550163897065 -51 2740;-168705297543 -46 2741;-3687434857617 -50 \
    2742;-663996752681 -48 2742"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (18 : Fin 339) 274 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (18 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (18 : Fin 339)) 4503599627370496 true 274 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "-2230248623359 -49 2743"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (18 : Fin 339) 338 1 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (18 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (18 : Fin 339)) 4503599627370496 true 338 1 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-2230248623359 -49 2743;-\
    6343421868341 -50 2742;-168705297543 -46 2741;-12550163897065 -51 2740;18849058729549 -51 \
    2739;17663708415807 -51 2738;-1386270051837 -51 2737;-7107382743141 -51 2736;-161837703574\
    79 -51 2735;21213325951183 -51 2734;-7603635636435 -50 2733;59697934225 -51 2732;-36865557\
    4457 -50 2731;-146254442927 -45 2730;1996549687931 -49 2729;2788407769273 -50 2728;1424924\
    68129 -48 2727;233879725281 -47 2726;2262055454013 -50 2725;-15122721337629 -51 2724;24626\
    04834567 -51 2723;-4971051704179 -51 2722;-1605442571059 -51 2721;-7852290770037 -51 2720;\
    -773536277299 -49 2719;-14917457347623 -51 2718;-12091735839565 -50 2717;5056550902733 -5\
    1 2716;4741373159 -42 2715;-871923400359 -51 2714;-9751283515763 -51 2713;-3248378931091 -\
    50 2712;11041215965011 -51 2711;-1622807970815 -50 2710;-1790061784645 -48 2709;-506314973\
    0239 -51 2708;-4392629707105 -50 2707;4754672806257 -51 2706;440023891253 -51 2705;-598650\
    9162959 -50 2704;5244712745535 -51 2703;6441858833715 -51 2702;-6748017393583 -51 2701;382\
    7130551577 -51 2700;2553298986999 -50 2699;2582039668149 -49 2698;702987799557 -48 2697;27\
    5060999935 -48 2696;4307179944139 -51 2695;3744763841673 -51 2694;-568152359157 -51 2693;2\
    526452200419 -50 2692;-1111126181835 -51 2691;443560443305 -50 2690;334636936779 -49 2689;\
    -78767141979 -49 2688;338165293149 -48 2687;-6771112120675 -51 2686;6355576726799 -50 2685\
    \x3b27216690081 -47 2684;-4188650535917 -50 2683;3019926606351 -50 2682;-1838235068637 -5\
    1 2681;11741520726689 -51 2680;6865793215789 -49 2679;-8858977025107 -51 2678;216701353511\
    1 -50 2677;42881831099535 -51 2676;-1636725539037 -49 2675;-28700406726975 -51 2674;150658\
    62952531 -51 2673;-728706099117 -46 2672;3500941247093 -49 2671;-7875527459913 -50 2670;88\
    64477058427 -51 2669;-2173150027353 -51 2668;10596452077549 -51 2667;-420901639967 -51 266\
    6;1051889440085 -51 2665;1039265192063 -49 2664;-893272407741 -50 2663;-564949031817 -48 2\
    662;-4279715406367 -51 2661;-4871545838197 -51 2660;182455681435 -46 2659;-1879866912831 -\
    49 2658;1372083943541 -50 2657;-1697340420185 -48 2656;-4236239959759 -51 2655;17139806995\
    07 -48 2654;-5000438537323 -51 2653;4282144796403 -51 2652;-2224628549677 -49 2651;-649824\
    9125767 -51 2650;-11370532916633 -51 2649;-3691993369229 -50 2648;-155146621393 -51 2647;-\
    2164125221975 -51 2646;-363444411323 -50 2645;1420888884285 -50 2644;-5203203819041 -51 26\
    43;2507079053983 -50 2642;5500221609363 -51 2641;-4887812538041 -49 2640;23361369829785 -5\
    1 2639;-6756472925357 -51 2638;-13514190447513 -51 2637;-488654504055 -48 2636;-5065582984\
    877 -51 2635;-9873001900249 -51 2634;1477060978147 -51 2633;8766910817475 -50 2632;-136321\
    3215537 -48 2631;1275698522905 -49 2630;1124723339713 -49 2629;1708181146471 -49 2628;4764\
    435311985 -51 2627;-2012290213081 -50 2626;3109988194409 -50 2625;7446825540911 -51 2624;-\
    1829893644733 -48 2623;2818526404431 -49 2622;2368020892071 -49 2621;128934365765 -50 2620\
    \x3b-1724365296225 -51 2619;1752448452815 -49 2618;-1124727783149 -48 2617;2160165468443 -\
    49 2616;-72619362895 -46 2615;-7224767035769 -51 2614;1420687423023 -48 2613;7916009903 -4\
    4 2612;10090907653071 -51 2611;5077163947437 -50 2610;-3386036075145 -49 2609;227666460832\
    3 -51 2608;450913719253 -51 2607;-968959698437 -48 2606;2088704631587 -48 2605;-6346208127\
    491 -51 2604;177665903079 -49 2603;-4298233443239 -49 2602;19120972377919 -51 2601;-780231\
    4428159 -51 2600;-31894122965927 -51 2599;-19628490250333 -51 2598;217354509437 -45 2597;1\
    1893387895069 -51 2596;-13130674958439 -51 2595;8065240276019 -51 2594;-2775017990149 -51 \
    2593;-1467757349301 -48 2592;5295540233793 -49 2591;11255133426265 -51 2590;5871232692887 \
    -50 2589;-8037274664295 -50 2588;-1179247326187 -49 2587;288343442733 -49 2586;79334877587\
    3 -48 2585;8402129188979 -50 2584;8950607619423 -51 2583;-4212985311433 -51 2582;-14106925\
    09713 -51 2581;416265954483 -50 2580;-1614374185611 -51 2579;923914073669 -48 2578;8190891\
    776895 -51 2577;-1579367900841 -51 2576;2852562757255 -50 2575;-18018267384831 -51 2574;-2\
    8769686155957 -51 2573;-8544192430183 -51 2572;2740322973815 -50 2571;-13715924051249 -51 \
    2570;4910476301045 -50 2569;4814521931971 -50 2568;11389857825411 -51 2567;-2860412340335 \
    -48 2566;-268581179869 -47 2565;641424939325 -49 2564;-20941683239663 -51 2563;-1053109559\
    2719 -51 2562;417604768295 -51 2561;2149547722517 -51 2560;7495778856953 -51 2559;35782452\
    21259 -51 2558;4536231345783 -51 2557;-1385297566173 -49 2556;-9641617271763 -50 2555;1003\
    8783689933 -51 2554;35239293144867 -52 2553;1755107283533 -50 2247;14859196241459 -51 1933\
    \x3b1438029486521 -47 1733;-3240636205273 -50 1535;-16652169738107 -51 1335;-722426337755\
    9 -51 1013;126770447489 -49 683"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-168705297543 -46 27039119645344256;-\
    7107382743141 -51 27039119643247104;18849058729549 -51 27039119636955648;-16183770357479 -\
    51 27039119509032960;17663708415807 -51 27039119502737920;-2230248623359 -49 2703911936852\
    0192;-6343421868341 -50 27039119234302464;-1386270051837 -51 27039119106379776;-1255016389\
    7065 -51 27039119100084736;2462604834567 -51 27039115549605896;-7852290770037 -51 27039115\
    079876608;233879725281 -47 27039115079847936;2788407769273 -50 27039115079844352;-49710517\
    04179 -51 27039115079843848;142492468129 -48 27039115075649537;21213325951183 -51 27039115\
    073552896;-146254442927 -45 27039115065164288;-773536277299 -49 27039114945626176;22620554\
    54013 -50 27039114945626120;-7603635636435 -50 27039114939335168;1996549687931 -49 2703911\
    4930946560;-1605442571059 -51 27039114811412480;-15122721337629 -51 27039114811408392;5969\
    7934225 -51 27039114807214081;-368655574457 -50 27039114796728832;11041215965011 -51 27036\
    986858541056;-1790061784645 -48 27036986856443904;-1622807970815 -50 27036986852249600;644\
    1858833715 -51 27036986850152448;5244712745535 -51 27036986848055296;4754672806257 -51 270\
    36986841763840;-4392629707105 -50 27036986839666688;-5986509162959 -50 27036986715963392;-\
    6748017393583 -51 27036986713866240;-5063149730239 -51 27036986707546112;440023891253 -51 \
    27036986705448960;-6771112120675 -51 27036847672688640;443560443305 -50 27036847672659968;\
    338165293149 -48 27036847668465664;3019926606351 -50 27036847332950016;334636936779 -49 27\
    036847332921344;27216690081 -47 27036847265841152;-78767141979 -49 27036847265812480;38271\
    30551577 -51 27036847204991488;2526452200419 -50 27036847202894336;-4188650535917 -50 2703\
    6847198732288;6355576726799 -50 27036847198703616;-568152359157 -51 27036847198700032;2582\
    039668149 -49 27036847196602880;2553298986999 -50 27036847194505728;-1111126181835 -51 270\
    36847190310976;4307179944139 -51 27036847188214272;702987799557 -48 27036847186117120;2750\
    60999935 -48 27036847184019968;-1838235068637 -51 27036847064485888;3744763841673 -51 2703\
    6847049802240;-7875527459913 -50 27035887212695552;3500941247093 -49 27035887210598400;-42\
    0901639967 -51 27035887204306944;1039265192063 -49 27035887200112640;1051889440085 -51 270\
    35887198015488;8864477058427 -51 27035887195918336;10596452077549 -51 27035887191724032;-2\
    173150027353 -51 27035887189626880;-10135331686435 -50 27034787896102912;8766910817475 -5\
    0 27034787894005760;-5065582984877 -51 27034787885617152;-9428644746149 -51 27034787692707\
    840;-13782237932689 -51 27034787684290560;-1829893644733 -48 27034513288757248;28185264044\
    31 -49 27034513286660096;2368020892071 -49 27034513284562944;128934365765 -50 270345130832\
    36352;1275698522905 -49 27034513020293120;1124723339713 -49 27034513018195968;175244845281\
    5 -49 27034513016127488;3109988194409 -50 27034513016098816;7446825540911 -51 270345130098\
    07360;4764435311985 -51 27034513007710208;-1724365296225 -51 27034512949018624;17081811464\
    71 -49 27034512940601344;-1124727783149 -48 27034512814800896;-2012290213081 -50 270345128\
    06383616;-4236239959759 -51 27034373505187840;-5000438537323 -51 27034373498896384;-169734\
    0420185 -48 27034373496799232;1713980699507 -48 27034373490507776;4282144796403 -51 270343\
    73423398912;-6498249125767 -51 27034373289181184;-564949031817 -48 27034373169611264;13720\
    83943541 -50 27034373163319808;-893272407741 -50 27034373161222656;-2224628549677 -49 2703\
    4373154963456;-1879866912831 -49 27034373154931200;-4279715406367 -51 27034373152834048;18\
    2455681435 -46 27034373148639744;-4871545838197 -51 27034373144445440;-9751283515763 -51 2\
    7030319320268808;-14917457347623 -51 27030319320268801;4741373159 -42 27030319318171649;-3\
    248378931091 -50 27030318850506816;-12091735839565 -50 27030318850506753;-871923400359 -5\
    1 27030318848409601;5056550902733 -51 27030318714191873;-1694908202853 -50 270259918030807\
    04;177665903079 -49 27025991800983552;450913719253 -51 27025991792594944;-23539141900447 -\
    51 27025991666794496;-5475012979173 -51 27025991658377216;19120972377919 -51 2702599159968\
    5632;2088704631587 -48 27025991591268352;15065862952531 -51 27025923219914760;428818310995\
    35 -51 27025923217817608;11741520726689 -51 27025923215720456;-28700406726975 -51 27025923\
    213623304;2167013535111 -50 27025923211526152;6865793215789 -49 27025923077308424;-7287060\
    99117 -46 27025922945187904;-1636725539037 -49 27025922943090696;-8858977025107 -51 270259\
    22875981832;7916009903 -44 27025921273757704;-7224767035769 -51 27025921271660552;21601654\
    68443 -49 27025920936116232;10090907653071 -51 27025920803995712;1420687423023 -48 2702592\
    0801898504;-72619362895 -46 27025920667680776;5871232692887 -50 27025715182469120;-8037274\
    664295 -50 27025715115360256;5295540233793 -49 27025715048251392;11255133426265 -51 270257\
    14914033664;-1179247326187 -49 27025714846924800;288343442733 -49 27025714779815936;793348\
    775873 -48 27025714712707072;8065240276019 -51 27025714712674816;-2775017990149 -51 270257\
    14710577664;-7802314428159 -51 27025714708480512;-31894122965927 -51 27025714704286208;-14\
    67757349301 -48 27025714702189056;-19628490250333 -51 27025714700091904;217354509437 -45 2\
    7025714697994752;8402129188979 -50 27025714645598208;11893387895069 -51 27025714630885888;\
    8950607619423 -51 27025714511380480;-13130674958439 -51 27025714496668160;-4887812538041 -\
    49 27025437613883400;1420888884285 -50 27025437611786248;-3691993369229 -50 27025437609689\
    096;-11370532916633 -51 27025437607591944;2507079053983 -50 27025437605494792;-21641252219\
    75 -51 27025437603397640;-28769686155957 -51 27025358498824704;-1614374185611 -51 27025358\
    492533248;2740322973815 -50 27025358431719424;8190891776895 -51 27025358425424384;-4212985\
    311433 -51 27025358291206656;-1410692509713 -51 27025358156988928;4910476301045 -50 270253\
    58029066240;2852562757255 -50 27025358022771200;11389857825411 -51 27023792712716288;-2094\
    1683239663 -51 27023792710619136;-10531095592719 -51 27023792708521984;-2860412340335 -48 \
    27023792702230528;-268581179869 -47 27023792700133376;417604768295 -51 27023792574332928;6\
    41424939325 -49 27023792565915648;-1385297566173 -49 27023243225366528;10038783689933 -51 \
    27023243221172224;2149547722517 -51 27023242956902400;3578245221259 -51 27023242952708096;\
    1755107283533 -50 27023242948513792;1438029486521 -47 27023242946416640;-3240636205273 -5\
    0 27023242944319488;-7224263377559 -51 27023242810101760;7495778856953 -51 225185438137103\
    36;-9641617271763 -50 22518543813706752;416265954483 -50 22518543813706248;-155146621393 -\
    51 22518543813706241;4536231345783 -51 22518543811613184;-8544192430183 -51 22518543811609\
    096;5500221609363 -51 22518543811609089;-16652169738107 -51 22518543805321728;352392931448\
    67 -52 22518543805318144;923914073669 -48 22518543805317640;-363444411323 -50 225185438053\
    17633;14859196241459 -51 22518543677395456;4814521931971 -50 22518543677395008;-1371592405\
    1249 -51 22518543677394952;23361369829785 -51 22518543677394945;126770447489 -49 225185436\
    71104000;-18018267384831 -51 22518543671099968;-1579367900841 -51 22518543671099912;-52032\
    03819041 -51 22518543671099905"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 18 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ)
    orbit (18 : Fin 339) 18 321 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (18 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (18 : Fin 339) 18 64 257 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (18 : Fin
      339) 82 64 193 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (18 : Fin
      339) 146 64 129 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (18 : Fin
      339) 210 64 65 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (18 : Fin
      339) 274 64 1 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq, part320_eq]

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 18 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 18 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows018Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows019Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 19 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "34073466759335 -52 2744;-24873362\
    84085 -49 2745;-61486649007 -45 2746;1795734303355 -50 1934;-11964625285999 -51 2248;977984727\
    221 -50 1934;-12081112496019 -51 2248;-14281739768289 -51 2558;-2026138716855 -51 2747;-709300\
    3728331 -51 684;-4501450508621 -51 1014;1876184541227 -50 684;687788218949 -51 1014;-334458283\
    1107 -51 1336;3776712676141 -51 1536;13120222000211 -51 1734;-2265082267801 -51 2748;223780944\
    5767 -51 2749;-9415124011677 -51 2750;-105959447523 -46 2750;-2890360787735 -51 2751;-93950460\
    7977 -47 2752;-9815038174753 -51 2753;-22391123819959 -51 2753;-2146491449647 -51 2754;-280479\
    1913721 -50 2755;794579353983 -50 2756;7123012184911 -51 2757;-12883427721191 -51 2758;4454906\
    81141 -48 2759;-3797428034855 -51 2760;-8920678488297 -51 2761;-14808713168001 -51 2762;628777\
    263327 -49 2763;-15604658643781 -50 2764;3599985011111 -51 2765;-8166498767011 -51 2766;-19761\
    74485069 -49 2767;-12240344721081 -50 2768;2561368203271 -49 2769;-1228388685575 -50 2770;-185\
    97249393397 -50 2771;-374609745535 -46 2772;-1352519837349 -51 2773;5018664972189 -51 2774;201\
    306679899 -48 2775;860695302091 -47 2776;-2030289910083 -51 2777;11066229824319 -51 2778;38186\
    52065315 -51 2779;-3802113048019 -50 2780;967379984981 -51 2781;-1299100760153 -49 2782;190671\
    7516125 -51 2783;-9120486301957 -51 2784;1232478876671 -49 2785;7727452271643 -51 2786;-465335\
    84875 -46 2787;3218721393501 -51 2788;7644310847859 -51 2789;-338549183847 -47 2790;-333450118\
    0665 -51 2791;-2511092712893 -50 2792;17848941243653 -51 2793"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (19 : Fin 339) 19 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (19 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (19 : Fin 339)) 4503599627370496 true 19 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-779578601963 -50 2794;-564200384\
    4595 -51 2795;-113832735121 -48 2796;-9924925298909 -51 2797;545180471033 -49 2798;-5385364254\
    667 -51 2799;-10932687404271 -51 2759;-636806821605 -51 2760;5176638787359 -51 2757;1119742755\
    059 -49 2758;2846964577705 -50 2761;17601250546781 -51 2762;322372208751 -47 2765;81008440445\
    9 -47 2766;2544486699705 -51 2763;16714111488821 -51 2764;2843858392663 -50 2767;682111533315\
    1 -50 2768;3176236738831 -51 2769;-5485211605355 -51 2770;42823703556237 -51 2771;153479782140\
    3 -50 2773;893020881491 -51 2772;17402208574707 -51 2774;-14883512168759 -51 2775;-17864640634\
    613 -51 2777;4247328336119 -50 2776;1978921785865 -49 2778;-715854416597 -48 2779;101851388868\
    11 -51 2780;1502939000585 -50 2782;-189901744201 -51 2781;-4619310606491 -50 2783;114969691887\
    49 -51 2785;3249970877653 -50 2784;3653671340791 -51 2786;-1578461039543 -50 2787;-4985151188\
    1 -45 2788;439505530145 -49 2789;-4141725867585 -50 2791;-288630134161 -50 2790;1966997377737 \
    -51 2792;1161459410183 -49 2793;-2261525190437 -51 2795;3020626642773 -51 2794;-1538999751725 \
    -51 2796;324578460645 -50 2797;-99296811485 -45 2798;357411000215 -47 2799;-12424621319451 -5\
    1 2800;2142922983961 -50 2800;8657413092427 -51 2801;-21018233568159 -51 2802;10804641634825 -\
    51 2802;1827191847913 -51 2803;-4545949021259 -51 2804;-5751311776231 -49 2805;16487929031449 \
    -50 2805;-9862208082741 -51 2806;-3490664773445 -50 2806;3915948171857 -50 2807;-464920002220\
    3 -50 2808;625019523503 -51 2809;4626741509043 -51 2809"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (19 : Fin 339) 83 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (19 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (19 : Fin 339)) 4503599627370496 true 83 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-6898907062935 -51 2810;735858498\
    2143 -51 2811;11635965688311 -51 2812;-1089123687999 -49 2812;14308775393157 -51 2813;17752201\
    4139 -47 2813;-2242998857341 -49 2814;-2969074859851 -51 2815;2696035898229 -49 2815;461777328\
    7485 -51 2816;3711747644085 -51 2817;-1572807105905 -50 2818;-2765709884351 -51 2819;159420406\
    78437 -51 2819;2112341564827 -51 2820;-8864273494147 -51 2820;-265033814237 -49 2821;-58357692\
    61753 -51 2822;6420740397251 -51 2823;864939329929 -47 2823;-239449586721 -48 2824;-2096024793\
    395 -51 2825;983920706567 -50 2826;2419014321221 -51 2827;-447480692965 -47 2827;-323457006516\
    7 -50 2828;-983754660127 -50 2829;2873026023265 -49 2828;-3513880375637 -50 2829;-30524397095\
    5 -47 2830;9339940210697 -51 2831;-551053761673 -49 2832;123523942823 -49 2833;-6668114447675 \
    -51 2832;-1257358604237 -50 2833;-1402271512859 -50 2834;-11019037203873 -50 2835;-41877884595\
    09 -51 2836;-3640037548543 -51 2837;3145271009051 -50 2838;7489270630081 -51 2839;-11226353486\
    61 -50 2839;-744660594665 -49 2840;-3075571986913 -51 2841;-267275671711 -48 2842;-40434757954\
    41 -50 2842;438229912763 -51 2843;3978988606391 -51 2844;-932765447645 -47 2845;5431175707613 \
    -50 2846;7936640410287 -51 2846;1564453730033 -51 2847;-862743267717 -51 2848;4201155295785 -5\
    1 2848;-7836729674621 -50 2849;-550937694497 -48 2850;126775958443 -50 2851;2570168359271 -51 \
    2852;-151193832543 -47 2853;-1015737551547 -51 2853;2086717773371 -49 2854;1006025223727 -51 2\
    855;-276842267477 -49 2856;-9826105316411 -51 2856"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (19 : Fin 339) 147 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (19 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (19 : Fin 339)) 4503599627370496 true 147 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-8866607091 -46 2857;-93780405386\
    65 -50 2858;-5165772821603 -50 2859;-17644006121 -46 2860;-15841837755575 -50 2861;-1853872140\
    6117 -51 2862;9938977908009 -51 2863;5175882764239 -51 2864;-981772808563 -48 2865;37314049313\
    63 -51 2866;16633293144243 -51 2867;10614161744331 -50 2868;2194783274039 -50 2869;-1295053457\
    6615 -51 2870;-8756275319563 -51 2871;-62694447231 -50 2872;-10308978071307 -51 2873;765980003\
    0017 -51 2874;-473224881603 -51 2875;-3663585704495 -50 2876;-3953354109997 -51 2877;315526113\
    4729 -50 2878;8284613429807 -50 2879;7065982525577 -51 2880;3205730740873 -50 2881;77900033819\
    11 -51 2882;-3853072702917 -50 2883;-1895539139857 -51 2884;-2527626118767 -50 2885;3236850072\
    743 -51 2886;-457324426795 -50 2887;2862447278923 -51 2888;4188313007383 -50 2889;-10673544209\
    797 -51 2890;-14432171867033 -51 2891;-11849034077717 -51 2892;7908225688499 -51 2893;-1660355\
    7960887 -51 2894;4260565940663 -49 2895;4884096962579 -51 2896;7425920205135 -51 2897;-4604673\
    458595 -50 2898;2839445966067 -49 2899;-2506344098473 -51 2900;2744314282937 -50 2862;-2439248\
    65465 -49 2861;1000807221455 -50 2863;966142557757 -50 2865;-11659864655635 -50 2864;204516592\
    3667 -49 2866;8918558973097 -51 2867;20108783927743 -51 2868;-4214787764915 -51 2869;-12837942\
    0261 -49 2871;929101997031 -50 2870;-2269696040677 -51 2872;-99174472161 -50 2873;48617861656\
    9 -49 2875;-9473847055961 -51 2874;2184355293265 -50 2876;2076152687339 -51 2877;181724750647\
    3 -51 2878;450005741817 -49 2879;8653782388355 -51 2881"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (19 : Fin 339) 211 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (19 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (19 : Fin 339)) 4503599627370496 true 211 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-5167301937093 -50 2880;516534293\
    845 -47 2882;1400146038769 -50 2884;1730440436761 -51 2883;9198687893351 -51 2885;-20532515854\
    11 -50 2886;-118826312919 -50 2887;2917418486987 -50 2888;-2692652986413 -49 2889;417939587256\
    1 -51 2891;2748998639009 -50 2890;-868614487513 -49 2892;4110615070343 -51 2893;1195687893959 \
    -48 2895;-2111506263775 -49 2894;2310400593287 -50 2896;-123308600953 -51 2897;-5136420329897 \
    -51 2898;-5090008247369 -50 2899;4673261586939 -51 2900;397495904659 -51 2901;-8636464072487 -\
    51 2901;-7452038038687 -50 2902;493126297501 -48 2903;-546161507377 -48 2903;2629155609041 -5\
    0 2904;2916872975861 -51 2905;-10090786684605 -51 2906;-563019482905 -49 2906;835038426531 -5\
    1 2907;-6099636369515 -50 2908;-1752237046013 -49 2908;-8301975938935 -51 2909;-1553644054255 \
    -50 2910;350905963911 -49 2911;1109693461915 -50 2911;1654371961223 -51 2912;-656749190111 -4\
    7 2913;104566666217 -45 2914;7997917709783 -51 2914;329924414129 -46 2915;-2590863251879 -50 2\
    916;252620891865 -46 2916;405564501861 -47 2917;1121335605427 -47 2918;40553941167 -44 2918;46\
    30894231107 -51 2919;62193995229 -47 2920;104837922383 -50 2921;-3345191774679 -51 2922;542714\
    4477095 -51 2922;9196336924111 -50 2923;983901974905 -49 2924;4820979788437 -51 2924;910023876\
    55 -51 2925;395136320925 -48 2926;1737563389855 -49 2927;23346946736727 -51 2927;654888672627\
    7 -50 2928;-6922077174769 -51 2929;-3298916596435 -50 2930;-1823155449877 -48 2931;20126451063\
    9 -48 2931;-4592777575605 -50 2932"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (19 : Fin 339) 275 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (19 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (19 : Fin 339)) 4503599627370496 true 275 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-4592777575605 -50 2932;-\
    810945469619 -47 2931;-3298916596435 -50 2930;-6922077174769 -51 2929;6548886726277 -50 29\
    28;30297200296147 -51 2927;395136320925 -48 2926;91002387655 -51 2925;8756587688057 -51 29\
    24;9196336924111 -50 2923;130122043901 -47 2922;104837922383 -50 2921;62193995229 -47 2920\
    \x3b4630894231107 -51 2919;1445767134763 -47 2918;405564501861 -47 2917;1451071017961 -50 \
    2916;329924414129 -46 2915;14690184347671 -51 2914;-656749190111 -47 2913;1654371961223 -5\
    1 2912;1811505389737 -50 2911;-1553644054255 -50 2910;-8301975938935 -51 2909;-96041104615\
    41 -50 2908;835038426531 -51 2907;-12342864616225 -51 2906;2916872975861 -51 2905;26291556\
    09041 -50 2904;-13258802469 -46 2903;-7452038038687 -50 2902;-2059742041957 -49 2901;10834\
    58744233 -50 2900;588883684765 -50 2899;-14345767247087 -51 2898;3651305802091 -50 2897;95\
    04898149153 -51 2896;6651941728581 -49 2895;-25049583015987 -51 2894;6009420379421 -50 289\
    3;-15323492027769 -51 2892;-1281596999309 -48 2891;-5175546931779 -51 2890;-1196992965443 \
    -50 2889;8697284252897 -51 2888;-288075369857 -49 2887;-869653098079 -51 2886;414343565581\
    7 -51 2885;904752937681 -51 2884;-5975704969073 -51 2883;16054552083431 -51 2882;150652438\
    70101 -51 2881;-3268621348609 -51 2880;9184624913441 -50 2879;8127769775931 -51 2878;-9386\
    00711329 -50 2877;-739615205615 -49 2876;1471489584673 -51 2875;-226755878243 -48 2874;-10\
    507327015629 -51 2873;-2395084935139 -51 2872;-9269793000607 -51 2871;-11092330582553 -51 \
    2870;174778783163 -51 2869;41337107416405 -51 2868;6387963029335 -49 2867;11912068626031 -\
    51 2866;-2960948676495 -50 2865;-18143846547031 -51 2864;11940592350919 -51 2863;-13050092\
    840243 -51 2862;-16329687486505 -50 2861;-17644006121 -46 2860;-5165772821603 -50 2859;-93\
    78040538665 -50 2858;-8866607091 -46 2857;-10933474386319 -51 2856;1006025223727 -51 2855;\
    2086717773371 -49 2854;-3434838872235 -51 2853;2570168359271 -51 2852;126775958443 -50 285\
    1;-550937694497 -48 2850;-7836729674621 -50 2849;834603007017 -49 2848;1564453730033 -51 2\
    847;18798991825513 -51 2846;-932765447645 -47 2845;3978988606391 -51 2844;438229912763 -5\
    1 2843;-5112578482285 -50 2842;-3075571986913 -51 2841;-744660594665 -49 2840;524399993275\
    9 -51 2839;3145271009051 -50 2838;-3640037548543 -51 2837;-4187788459509 -51 2836;-1101903\
    7203873 -50 2835;-1402271512859 -50 2834;-1010310718591 -50 2833;-8872329494367 -51 2832;9\
    339940210697 -51 2831;-305243970955 -47 2830;-1124408758941 -48 2829;2511481981363 -50 282\
    8;-4740676766219 -51 2827;983920706567 -50 2826;-2096024793395 -51 2825;-239449586721 -48 \
    2824;20259769676115 -51 2823;-5835769261753 -51 2822;-265033814237 -49 2821;-843991491165 \
    -48 2820;6588165397043 -50 2819;-1572807105905 -50 2818;3711747644085 -51 2817;46177732874\
    85 -51 2816;7815068733065 -51 2815;-2242998857341 -49 2814;17149127619381 -51 2813;7279470\
    936315 -51 2812;7358584982143 -51 2811;-6898907062935 -51 2810;2625880516273 -50 2809;-464\
    9200022203 -50 2808;3915948171857 -50 2807;-16843537629631 -51 2806;4985305478987 -50 2805\
    \x3b-4545949021259 -51 2804;1827191847913 -51 2803;-5106795966667 -50 2802;8657413092427 -\
    51 2801;-8138775351529 -51 2800;333211748773 -51 2799;-1043568512727 -49 2798;-92757683776\
    19 -51 2797;-2449661632693 -51 2796;-987941129379 -48 2795;1461469438847 -51 2794;22494778\
    884385 -51 2793;-3055188048049 -51 2792;-11617952915835 -51 2791;-2997023604937 -50 2790;9\
    402332968439 -51 2789;28224633117 -51 2788;-2322998397543 -50 2787;5690561806217 -50 2786;\
    16426884695433 -51 2785;-2620544546651 -51 2784;-7331903696857 -51 2783;-1095262519721 -5\
    0 2782;194369560195 -49 2781;2580912790773 -51 2780;-1908183267461 -51 2779;1898191696777\
    9 -51 2778;-2486866318087 -48 2777;11132890752847 -50 2776;-13273058729567 -51 2775;140130\
    4596681 -47 2774;1717075805457 -51 2773;-11094490975629 -51 2772;5629204769443 -51 2771;-7\
    941988976505 -51 2770;13421709551915 -51 2769;-2709614693965 -49 2768;-1108490577475 -50 2\
    767;4794851704333 -51 2766;8757940351127 -51 2765;-14495205798741 -51 2764;5059595753013 -\
    51 2763;698134344695 -49 2762;-3226749332887 -51 2761;-1108558714115 -49 2760;-73687619551\
    43 -51 2759;-8404456700955 -51 2758;6149825486135 -50 2757;794579353983 -50 2756;-28047919\
    13721 -50 2755;-2146491449647 -51 2754;-4025770249339 -48 2753;-939504607977 -47 2752;-289\
    0360787735 -51 2751;-12805826332413 -51 2750;2237809445767 -51 2749;-2265082267801 -51 274\
    8;-2026138716855 -51 2747;-61486649007 -45 2746;-2487336284085 -49 2745;34073466759335 -5\
    2 2744;-14281739768289 -51 2558;-12022868891009 -50 2248;173357439411 -46 1934;13120222000\
    211 -51 1734;3776712676141 -51 1536;-3344582831107 -51 1336;-476707786209 -48 1014;-334063\
    4645877 -51 684"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-3298916596435 -50 50265519;654888672\
    6277 -50 50265517;30297200296147 -51 50265453;91002387655 -51 50265389;8756587688057 -51 5\
    0265325;-4592777575605 -50 50265229;-810945469619 -47 50265165;-6922077174769 -51 50265133\
    \x3b395136320925 -48 50265101;104837922383 -50 50264495;4630894231107 -51 50264493;1445767\
    134763 -47 50264429;405564501861 -47 50264365;1451071017961 -50 50264301;9196336924111 -5\
    0 50264205;130122043901 -47 50264141;62193995229 -47 50264109;-656749190111 -47 50263471;1\
    654371961223 -51 50263469;1811505389737 -50 50263405;2255605313193 -51 50263181;-451803657\
    5411 -51 50263117;-1553644054255 -50 50263053;2916872975861 -51 50262447;2629155609041 -5\
    0 50262445;-13258802469 -46 50262381;-14069037650843 -51 50262157;-20581832784053 -51 5026\
    2093;-14345767247087 -51 50066863;9504898149153 -51 50066861;6651941728581 -49 50066829;-2\
    5049583015987 -51 50066797;1083458744233 -50 50066733;588883684765 -50 50066669;3651305802\
    091 -50 50066637;-15323492027769 -51 50066573;-1281596999309 -48 50066541;-5175546931779 -\
    51 50066509;6009420379421 -50 50066445;-288075369857 -49 50065839;4143435655817 -51 500658\
    37;904752937681 -51 50065805;-5975704969073 -51 50065773;-1196992965443 -50 50065709;86972\
    84252897 -51 50065645;-869653098079 -51 50065613;16054552083431 -51 50065549;1506524387010\
    1 -51 50065517;-3268621348609 -51 50065485;-938600711329 -50 50001327;-739615205615 -49 50\
    001325;1471489584673 -51 50001293;-226755878243 -48 50001261;9184624913441 -50 50001197;81\
    27769775931 -51 50001133;-2395084935139 -51 50001037;-9269793000607 -51 50001005;-11092330\
    582553 -51 50000973;-10507327015629 -51 50000909;6387963029335 -49 50000303;1191206862603\
    1 -51 50000301;-2960948676495 -50 50000269;-18143846547031 -51 50000237;174778783163 -51 5\
    0000173;41337107416405 -51 50000109;11940592350919 -51 50000013;-13050092840243 -51 499999\
    81;-16329687486505 -50 49999949;-5165772821603 -50 49935791;-8866607091 -46 49935789;-1093\
    3474386319 -51 49935725;-17644006121 -46 49935661;-9378040538665 -50 49935565;208671777337\
    1 -49 49935501;-3434838872235 -51 49935437;1006025223727 -51 49935373;126775958443 -50 499\
    34767;-7836729674621 -50 49934765;834603007017 -49 49934701;2570168359271 -51 49934637;-55\
    0937694497 -48 49934541;1564453730033 -51 49934477;18798991825513 -51 49934413;39789886063\
    91 -51 49870255;438229912763 -51 49870253;-5112578482285 -50 49870189;-932765447645 -47 49\
    870125;-744660594665 -49 49869965;5243999932759 -51 49869901;-3075571986913 -51 49869837;-\
    3640037548543 -51 49869231;-11019037203873 -50 49869229;-1010310718591 -50 49869165;314527\
    1009051 -50 49869101;9339940210697 -51 49868941;-1124408758941 -48 49868877;983920706567 -\
    50 49804719;-239449586721 -48 49804717;20259769676115 -51 49804653;-4740676766219 -51 4980\
    4525;-2096024793395 -51 49804493;-265033814237 -49 49804429;-843991491165 -48 49804365;-58\
    35769261753 -51 49804301;-1572807105905 -50 49803599;4617773287485 -51 49803594;6588165397\
    043 -50 49803501;7815068733065 -51 49803498;3711747644085 -51 49803466;-2242998857341 -49 \
    49803405;17149127619381 -51 49803338;7358584982143 -51 49739183;-6898907062935 -51 4973918\
    1;2625880516273 -50 49739117;7279470936315 -51 49738989;3915948171857 -50 49738893;-168435\
    37629631 -51 49738829;-4649200022203 -50 49738765;-4545949021259 -51 49738063;182719184791\
    3 -51 49738058;4985305478987 -50 49737965;-5106795966667 -50 49737962;8657413092427 -51 49\
    737869;-8138775351529 -51 49737802;-3298916596435 -50 49280431;6548886726277 -50 49280429;\
    30297200296147 -51 49280365;-4592777575605 -50 49280301;-810945469619 -47 49280237;-692207\
    7174769 -51 49280205;91002387655 -51 49280141;8756587688057 -51 49280077;395136320925 -48 \
    49280013;104837922383 -50 49279279;9196336924111 -50 49279277;4630894231107 -51 49279273;1\
    30122043901 -47 49279213;1445767134763 -47 49279209;62193995229 -47 49279177;405564501861 \
    -47 49279113;1451071017961 -50 49279049;-656749190111 -47 49214895;1654371961223 -51 49214\
    893;1811505389737 -50 49214829;329924414129 -46 49214765;14690184347671 -51 49214701;-8301\
    975938935 -51 49214605;-9604110461541 -50 49214541;-1553644054255 -50 49214477;29168729758\
    61 -51 49213743;835038426531 -51 49213741;2629155609041 -50 49213737;-12342864616225 -51 4\
    9213677;-13258802469 -46 49213673;-7452038038687 -50 49213577;-2059742041957 -49 49213513;\
    -1043568512727 -49 45611343;333211748773 -51 45611339;-2449661632693 -51 45611338;-9879411\
    29379 -48 45611274;1461469438847 -51 45611242;-9275768377619 -51 45611210;-3055188048049 -\
    51 45611178;-11617952915835 -51 45611114;-2997023604937 -50 45611082;22494778884385 -51 45\
    611050;28224633117 -51 45609295;9402332968439 -51 45609291;5690561806217 -50 45609290;1642\
    6884695433 -51 45609226;-2620544546651 -51 45609194;-2322998397543 -50 45609162;-733190369\
    6857 -51 45609130;-1095262519721 -50 45609066;194369560195 -49 45609034;-1908183267461 -5\
    1 45545807;2580912790773 -51 45545803;18981916967779 -51 45545802;-2486866318087 -48 45545\
    738;11132890752847 -50 45545706;1401304596681 -47 45545642;1717075805457 -51 45545578;-110\
    94490975629 -51 45545546;-13273058729567 -51 45545514;-7941988976505 -51 45543759;56292047\
    69443 -51 45543755;-2709614693965 -49 45543754;4794851704333 -51 45543690;-14495205798741 \
    -51 45543658;698134344695 -49 45543594;-1108558714115 -49 45543530;-8404456700955 -51 4554\
    3498;1083458744233 -50 45086991;-14345767247087 -51 45086989;588883684765 -50 45086987;665\
    1941728581 -49 45086985;9504898149153 -51 45086984;3651305802091 -50 45086921;-25049583015\
    987 -51 45086920;-1281596999309 -48 45086825;-15323492027769 -51 45086824;6009420379421 -5\
    0 45086761;-5175546931779 -51 45086760;-1196992965443 -50 45082895;-288075369857 -49 45082\
    893;8697284252897 -51 45082891;904752937681 -51 45082889;4143435655817 -51 45082888;-86965\
    3098079 -51 45082856;-5975704969073 -51 45082824;15065243870101 -51 45082760;1605455208343\
    1 -51 45082728;-3268621348609 -51 45082664;9184624913441 -50 44954991;1471489584673 -51 44\
    954989;-739615205615 -49 44954987;-938600711329 -50 44954923;8127769775931 -51 44954891;-2\
    26755878243 -48 44954827;-9269793000607 -51 44954763;-10507327015629 -51 44954731;-2395084\
    935139 -51 44954699;-11092330582553 -51 44954635;174778783163 -51 44946799;-2960948676495 \
    -50 44946797;11912068626031 -51 44946795;6387963029335 -49 44946731;41337107416405 -51 449\
    46699;-18143846547031 -51 44946635;-13050092840243 -51 44946571;11940592350919 -51 4494650\
    7;-16329687486505 -50 44946443;794579353983 -50 43514191;-2146491449647 -51 43514186;-4025\
    770249339 -48 43514090;-2804791913721 -50 43514058;-2890360787735 -51 43514026;-1280582633\
    2413 -51 43513930;-939504607977 -47 43513898;2237809445767 -51 43511983;-2026138716855 -5\
    1 43511978;3776712676141 -51 43511973;13120222000211 -51 43511941;-12022868891009 -50 4351\
    1882;-476707786209 -48 43511877;-61486649007 -45 43448655;34073466759335 -52 43448650;-516\
    5772821603 -50 42989775;-17644006121 -46 42989773;-9378040538665 -50 42989769;-10933474386\
    319 -51 42989767;-8866607091 -46 42989766;1006025223727 -51 42989609;-3434838872235 -51 42\
    989607;2086717773371 -49 42989606;126775958443 -50 42973391;2570168359271 -51 42973389;-55\
    0937694497 -48 42973385;834603007017 -49 42973383;-7836729674621 -50 42973382;187989918255\
    13 -51 42973254;1564453730033 -51 42973222;-2772835353085 -51 40892715;-239449586721 -48 4\
    0892713;567617027585 -46 40892617;-265033814237 -49 40892553;-12587701191073 -51 40892457;\
    6588165397043 -50 40884524;-1572807105905 -50 40884523;4617773287485 -51 40884521;37117476\
    44085 -51 40884489;7815068733065 -51 40884425;-2242998857341 -49 40884361;17149127619381 -\
    51 40884265;7279470936315 -51 40630572;7358584982143 -51 40630571;-6898907062935 -51 40630\
    569;2625880516273 -50 40630473;3915948171857 -50 40630409;-4649200022203 -50 40630377;-168\
    43537629631 -51 40630313;4985305478987 -50 40622380;-4545949021259 -51 40622379;1827191847\
    913 -51 40622377;-5106795966667 -50 40622281;8657413092427 -51 40622217;-8138775351529 -5\
    1 40622121;3978988606391 -51 40498383;-5112578482285 -50 40498379;-932765447645 -47 404983\
    77;438229912763 -51 40498374;-3075571986913 -51 40498310;5243999932759 -51 40498246;-74466\
    0594665 -49 40498182;-3640037548543 -51 40481999;-1010310718591 -50 40481995;314527100905\
    1 -50 40481993;-11019037203873 -50 40481990;-1124408758941 -48 40481862;9339940210697 -51 \
    40481798;-3841062302135 -51 7338283;-2449661632693 -51 7338281;-17179297412651 -51 7338217\
    \x3b1461469438847 -51 7338185;-3055188048049 -51 7338121;5438412984275 -50 7338057;-299702\
    3604937 -50 7338025;9402332968439 -51 7330092;28224633117 -51 7330091;5690561806217 -50 73\
    30089;-2322998397543 -50 7330057;16426884695433 -51 7330025;-2620544546651 -51 7329993;-73\
    31903696857 -51 7329929;-1095262519721 -50 7329865;194369560195 -49 7329833;1898191696777\
    9 -51 7075212;-2486866318087 -48 7075180;2580912790773 -51 7075116;-1908183267461 -51 7075\
    052;11132890752847 -50 7075020;-13273058729567 -51 7074956;1401304596681 -47 7074924;17170\
    75805457 -51 7074892;-11094490975629 -51 7074828;-2709614693965 -49 7058828;4794851704333 \
    -51 7058796;5629204769443 -51 7058732;-7941988976505 -51 7058668;-14495205798741 -51 70586\
    36;698134344695 -49 7058540;-1108558714115 -49 7058508;-8404456700955 -51 7058444;79457935\
    3983 -50 3143947;-2804791913721 -50 3143945;-2146491449647 -51 3143944;-4025770249339 -48 \
    3143880;-939504607977 -47 3143785;-2890360787735 -51 3143784;-12805826332413 -51 3143720;2\
    237809445767 -51 3127403;-2026138716855 -51 3127400;13120222000211 -51 3127397;37767126761\
    41 -51 3127395;-12022868891009 -50 3127336;-476707786209 -48 3127331;-61486649007 -45 2619\
    659;34073466759335 -52 2619656;-2487336284085 -49 27023243225366528;-2265082267801 -51 270\
    23243225337856;13421709551915 -51 27023243225333824;-4187788459509 -51 27023243225333768;-\
    3344582831107 -51 27023243221143552;-1108490577475 -50 27023243221139520;-1402271512859 -5\
    0 27023243221139464;-3340634645877 -51 27023243086925824;5059595753013 -51 270232430869222\
    40;8757940351127 -51 27023243086921792;-8872329494367 -51 27023243086921736;-1428173976828\
    9 -51 27023242952708096;-3226749332887 -51 27023242952704064;-305243970955 -47 27023242952\
    704008;173357439411 -46 27023242818490368;6149825486135 -50 27023242818486784;-73687619551\
    43 -51 27023242818486336;2511481981363 -50 27023242818486280"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 19 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ)
    orbit (19 : Fin 339) 19 320 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (19 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (19 : Fin 339) 19 64 256 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (19 : Fin
      339) 83 64 192 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (19 : Fin
      339) 147 64 128 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (19 : Fin
      339) 211 64 64 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 19 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 19 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows019Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows020Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 20 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "16596620297463 -51 2933;827665139\
    3143 -51 2934;-6166771405055 -51 1935;-4939917518685 -51 2249;-630359151463 -49 1935;-45843887\
    40701 -51 2249;444061319481 -49 2559;8247639593 -48 2748;-3275236037535 -51 692;241232743055 -\
    51 1020;5351913666131 -51 692;350613546537 -48 1020;758042569779 -48 1340;8949028979407 -51 15\
    39;-1971916543571 -49 1736;-20311013276207 -51 2935;-246174866909 -46 2936;-2388907542387 -51 \
    2937;-467916361815 -49 2937;2811274826533 -49 2938;20834339172081 -51 2939;-266086002165 -47 2\
    940;-6605570630601 -50 2940;4567892694615 -51 2941;2666592244351 -49 2942;-428803444315 -47 29\
    43;5205812411585 -51 2944;-2787584141557 -49 2945;-12609598772987 -51 2946;-5725175012913 -51 \
    2947;-851663251057 -50 2948;-6012793645285 -50 2949;3736547374891 -51 2950;-1893280030069 -48 \
    2951;3416874989553 -50 2952;567763255607 -50 2953;-2513546508065 -51 2954;-2813998947913 -49 2\
    955;-6433542969841 -51 2956;-3063484234861 -51 2957;-5232547348175 -49 2958;6711396115823 -51 \
    2959;683703282457 -49 2960;-7601188869537 -51 2961;-4180580352087 -51 2962;2001043267077 -51 2\
    963;1782608753997 -50 2964;-5141205743 -49 2965;-7115456289625 -50 2966;995473645909 -48 2967;\
    6196056172161 -51 2968;414464457695 -48 2969;195371227453 -49 2970;9027184708307 -51 2971;-118\
    1679520619 -50 2972;-13320293134933 -51 2973;-810901307599 -51 2974;9479645807835 -50 2975;-86\
    5608102419 -50 2976;2760703706595 -51 2977;-6934725421425 -51 2978;6261159782575 -51 2979;5132\
    94107175 -48 2980;2744256904057 -51 2981"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (20 : Fin 339) 20 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (20 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (20 : Fin 339)) 4503599627370496 true 20 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-12253024119735 -51 2982;-4204295\
    8461 -47 2983;5706085284267 -51 2984;9465268214049 -50 2985;-1619507061487 -51 2986;2393414456\
    869 -49 2946;4405084986399 -51 2947;1561360101035 -49 2944;1397238320099 -50 2945;75683751275 \
    -46 2948;3297464495935 -48 2949;-1802749523621 -51 2952;-109439287515 -47 2953;459721732301 -4\
    7 2950;-1908149744893 -50 2951;1998077261583 -50 2954;12244467581365 -51 2955;-4371302180467 -\
    50 2956;2118527223507 -51 2957;29036224340115 -51 2958;-2219005259345 -49 2960;-933891037117 -\
    51 2959;-13915163823879 -51 2961;328194889973 -46 2962;4789794343499 -50 2964;-64796580457 -4\
    4 2963;-2048207371857 -50 2965;-2367213941727 -51 2966;-11147965491413 -51 2967;1044054642116\
    7 -51 2969;2115115775573 -50 2968;-1270114435407 -51 2970;-17261088711 -44 2972;1354103440755 \
    -50 2971;-242269278637 -50 2973;348260988081 -49 2974;2382240654121 -49 2975;8649875094643 -5\
    1 2976;22564529891095 -51 2978;-4272348644623 -51 2977;-4106167547145 -49 2979;-2294347580229 \
    -50 2980;97825034759 -51 2982;-264004889197 -50 2981;-10433897627131 -51 2983;-3720830905391 -\
    51 2984;733396687785 -47 2985;-6122521890325 -51 2986;-3013538137829 -51 2987;5579117379937 -5\
    1 2987;-10226312021729 -51 2988;-1419946516643 -51 2989;-4262274696407 -51 2989;-472012849317\
    1 -51 2990;-88415198227 -46 2991;-15991878543585 -51 2992;12522445577519 -51 2992;135397048427\
    55 -51 2993;608411553455 -50 2993;1523400991109 -50 2994;3838283514451 -49 2995;1815861264367\
    1 -51 2996;-2596017117019 -50 2996;3258102750233 -51 2997"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (20 : Fin 339) 84 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (20 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (20 : Fin 339)) 4503599627370496 true 84 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-2590558670633 -51 2998;638502760\
    6523 -51 2999;5926035181417 -51 2999;-5299150468025 -50 3000;-5466370488135 -51 3000;-66903973\
    0927 -47 3001;-1017695626809 -51 3002;10040881621175 -51 3002;14096057566391 -51 3003;-1388751\
    650429 -51 3004;-131392590589 -46 3005;-1082070761851 -47 3006;672324635583 -51 3006;394134224\
    8169 -50 3007;2991107895687 -51 3007;-10787057609307 -51 3008;4375373861351 -51 3009;-13659551\
    39277 -49 3010;9225342260953 -51 3010;-899645713679 -50 3011;2064986606455 -51 3012;-938119411\
    169 -50 3013;2741556441215 -51 3014;3173783334775 -51 3014;-610842593 -43 3015;22518936150763 \
    -51 3016;-3574403898211 -51 3015;827160540063 -47 3016;-1975783041983 -50 3017;-2760844240881 \
    -50 3018;-1704422264685 -49 3019;-1753598874623 -51 3020;580058467297 -48 3019;-4709285622271 \
    -51 3020;-2323341361047 -51 3021;389937209643 -50 3022;2949783133779 -51 3023;412566463737 -5\
    0 3024;1116653557563 -50 3025;7379287002125 -51 3026;8217688554035 -51 3026;316385451691 -50 3\
    027;-359909998733 -47 3028;12314963684079 -51 3029;4456600373713 -51 3029;-13134274414855 -51 \
    3030;-3183840722295 -51 3031;5160589787741 -50 3032;-10332633164331 -51 3033;378214054175 -51 \
    3033;488632806847 -48 3034;4464216254025 -50 3035;-6068313251723 -51 3035;-2848810024437 -50 3\
    036;-1748323894113 -51 3037;1686127936103 -49 3038;-1225758242033 -50 3039;5051886918657 -51 3\
    040;-744690226597 -51 3040;-2566797876947 -51 3041;11106012790891 -51 3042;-1055377896585 -50 \
    3043;8695841947539 -51 3043;-1150771672445 -51 3044"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (20 : Fin 339) 148 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (20 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (20 : Fin 339)) 4503599627370496 true 148 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-5933810696511 -50 3045;719775624\
    1651 -50 3046;225042147623 -48 3047;2936314158289 -48 3048;-5143621842747 -51 3049;49442505359\
    59 -51 3050;91406554953 -47 3051;-9197005527271 -50 3052;9370661094371 -51 3053;-749839899823 \
    -51 3054;-3096439237943 -49 3055;5629256509447 -51 3056;7248826479057 -51 3057;8263065504761 -\
    51 3058;1905623294977 -51 3059;9031366551241 -51 3060;-9428414478669 -51 3061;1345310472575 -5\
    0 3062;1033175153829 -49 3063;7875661542897 -51 3064;-10283399220443 -51 3065;-8010553224381 -\
    51 3066;-11837538728857 -51 3067;-2736799273073 -51 3068;957574649491 -51 3069;-59511087195 -4\
    5 3070;-1073873233763 -51 3071;2466147234293 -49 3072;-976796568139 -51 3073;-5655587601953 -5\
    1 3074;-10591947999119 -51 3075;-1488201195349 -51 3076;1470214107257 -51 3077;-568455561573 -\
    51 3078;6032375736711 -51 3079;4907632018497 -51 3080;-1888563058343 -49 3081;-2839077479165 -\
    51 3082;127274290967 -48 3083;16014419602253 -51 3084;-3553777023681 -50 3085;-877962523875 -4\
    7 3086;329428323043 -49 3087;-4203084929349 -51 3049;-6595724826253 -50 3048;13927776135461 -5\
    1 3050;-8434141814181 -51 3052;1739542355883 -49 3051;-481470098851 -48 3053;-162272148083 -5\
    0 3054;-39468228501843 -51 3055;-2271375140769 -49 3056;-782781612875 -49 3058;-432641306627 -\
    49 3057;-1242657231779 -51 3059;-7584786673517 -51 3060;-655797647811 -49 3062;2290581766243 -\
    51 3061;3665484929979 -51 3063;5250852391467 -51 3064;-3549683569615 -51 3065;-4779158803737 -\
    50 3066;-3012606361237 -51 3068;1284966833465 -49 3067"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (20 : Fin 339) 212 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (20 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (20 : Fin 339)) 4503599627370496 true 212 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-198909929573 -51 3069;-375144832\
    0013 -51 3071;150041214669 -45 3070;-3351441182257 -51 3072;-6582719579909 -50 3073;7475532979\
    73 -51 3074;-373026346473 -47 3075;574081526421 -49 3076;7537893459 -49 3078;160924148779 -48 \
    3077;4106645695511 -51 3079;4738767197185 -50 3080;951932856159 -50 3082;-10464336281677 -51 3\
    081;-730475985917 -48 3083;256507612549 -51 3084;3513855227695 -51 3085;79346796183 -51 3086;-\
    18474412929927 -51 3087;1035528990247 -49 3088;8982530482743 -51 3088;9760173881403 -51 3089;2\
    878187131781 -49 3090;-525447348905 -48 3090;2222932209159 -50 3091;-2354060668997 -50 3092;80\
    061558649 -44 3093;175163152237 -51 3093;24126188496943 -51 3094;2277880887993 -48 3095;-38003\
    2104645 -50 3095;-10244493204389 -51 3096;8790793456547 -50 3097;-7837665895109 -51 3098;-2084\
    922651321 -51 3098;-7907357557841 -51 3099;9146941780793 -50 3100;-135714453953 -50 3101;-2746\
    37500387 -47 3101;-6752737042817 -51 3102;1055749863729 -48 3103;-4235874554125 -51 3103;-6940\
    314719633 -50 3104;-3229592188269 -50 3105;-18195242774131 -51 3105;3961725247933 -50 3106;-13\
    689567448063 -51 3107;11797413424999 -51 3108;1448148876121 -48 3109;1149506674859 -49 3109;-1\
    1805826545777 -51 3110;570243623857 -49 3111;1338412585763 -51 3111;3469590427141 -49 3112;-56\
    295541177 -45 3113;-9146870778139 -51 3114;-864676247867 -48 3114;-14265765033931 -51 3115;154\
    8617466879 -50 3116;11111376984791 -51 3117;2933401350565 -50 3118;-688737273513 -51 3118;1415\
    828968277 -49 3119"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (20 : Fin 339) 276 63 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (20 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (20 : Fin 339)) 4503599627370496 true 276 63 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "1415828968277 -49 3119;51\
    78065427617 -51 3118;11111376984791 -51 3117;1548617466879 -50 3116;-14265765033931 -51 31\
    15;-16064280761075 -51 3114;-56295541177 -45 3113;3469590427141 -49 3112;3619387081191 -5\
    1 3111;-11805826545777 -51 3110;4045804427101 -49 3109;11797413424999 -51 3108;-1368956744\
    8063 -51 3107;3961725247933 -50 3106;-24654427150669 -51 3105;-6940314719633 -50 3104;4210\
    124355707 -51 3103;-6752737042817 -51 3102;-2332814457049 -50 3101;9146941780793 -50 3100;\
    -7907357557841 -51 3099;-4961294273215 -50 3098;8790793456547 -50 3097;-10244493204389 -5\
    1 3096;8731491447327 -50 3095;24126188496943 -51 3094;10423042659309 -51 3093;-23540606689\
    97 -50 3092;2222932209159 -50 3091;1827292433971 -49 3090;9760173881403 -51 3089;131246464\
    43731 -51 3088;-17156699637755 -51 3087;-13968053585817 -51 3086;-3593698819667 -51 3085;8\
    135463607401 -50 3084;-301600847475 -47 3083;-935211766847 -51 3082;-18018588515049 -51 30\
    81;14385166412867 -51 3080;5069510716111 -50 3079;-538303987737 -51 3078;2757607297489 -5\
    1 3077;808124910335 -51 3076;-16560369542687 -51 3075;-1227008575995 -49 3074;-14142235727\
    957 -51 3073;6513147754915 -51 3072;-301582597111 -47 3071;45265063737 -44 3070;3793323599\
    59 -50 3069;-2874702817155 -50 3068;-6697671394997 -51 3067;-17568870831855 -51 3066;-6916\
    541395029 -50 3065;3281628483591 -49 3064;7798185545295 -51 3063;33715176953 -50 3062;-356\
    8916356213 -50 3061;361644969431 -49 3060;331483031599 -50 3059;5131939053261 -51 3058;551\
    8261252549 -51 3057;-3456244053629 -51 3056;-51853985453615 -51 3055;-1074384195989 -51 30\
    54;5518900303563 -51 3053;-26828152868723 -51 3052;2105168575695 -49 3051;4718006667855 -4\
    9 3050;-73021146657 -44 3049;5149531806903 -50 3048;225042147623 -48 3047;7197756241651 -5\
    0 3046;-5933810696511 -50 3045;-1150771672445 -51 3044;6585086154369 -51 3043;111060127908\
    91 -51 3042;-2566797876947 -51 3041;1076799173015 -49 3040;-1225758242033 -50 3039;1686127\
    936103 -49 3038;-1748323894113 -51 3037;-2848810024437 -50 3036;2860119256327 -51 3035;488\
    632806847 -48 3034;-2488604777539 -49 3033;5160589787741 -50 3032;-3183840722295 -51 3031;\
    -13134274414855 -51 3030;262055688403 -45 3029;-359909998733 -47 3028;316385451691 -50 302\
    7;243702743065 -45 3026;1116653557563 -50 3025;412566463737 -50 3024;2949783133779 -51 302\
    3;389937209643 -50 3022;-2323341361047 -51 3021;-3231442248447 -50 3020;-544305330091 -49 \
    3019;-2760844240881 -50 3018;-1975783041983 -50 3017;35753504791771 -51 3016;-373077960201\
    9 -51 3015;2957669887995 -50 3014;-938119411169 -50 3013;2064986606455 -51 3012;-899645713\
    679 -50 3011;3761521703845 -51 3010;4375373861351 -51 3009;-10787057609307 -51 3008;108737\
    92392025 -51 3007;-16640807554033 -51 3006;-131392590589 -46 3005;-1388751650429 -51 3004;\
    14096057566391 -51 3003;4511592997183 -50 3002;-669039730927 -47 3001;-16064671424185 -51 \
    3000;3077765696985 -49 2999;-2590558670633 -51 2998;3258102750233 -51 2997;12966578409633 \
    -51 2996;3838283514451 -49 2995;1523400991109 -50 2994;14756527949665 -51 2993;-1734716483\
    033 -50 2992;-88415198227 -46 2991;-4720128493171 -51 2990;-2841110606525 -50 2989;-102263\
    12021729 -51 2988;641394810527 -49 2987;-1935507237953 -49 2986;15332441716329 -50 2985;49\
    6313594719 -49 2984;-11106584962507 -51 2983;-759699942811 -47 2982;2216247125663 -51 2981\
    \x3b-241171151529 -50 2980;-10163510406005 -51 2979;7814902234835 -50 2978;-377911234507 -\
    49 2977;6918658889805 -51 2976;14244127116077 -50 2975;582142644725 -51 2974;-138048316922\
    07 -51 2973;-2286389198123 -50 2972;11735391589817 -51 2971;-488629525595 -51 2970;1375626\
    2082727 -51 2969;10426287723307 -51 2968;-3184176324141 -51 2967;-16598126520977 -51 2966;\
    -2058489783343 -50 2965;821550387187 -47 2964;-6292919031419 -51 2963;6321656127049 -51 29\
    62;-2689544086677 -48 2961;-191912747111 -46 2960;2888752539353 -50 2959;8106034947415 -5\
    1 2958;-472478505677 -50 2957;-15176147330775 -51 2956;988471789713 -51 2955;148260801510\
    1 -51 2954;-307751044513 -50 2953;5031000455485 -51 2952;-9481269865169 -50 2951;110920950\
    91707 -51 2950;7177064338455 -50 2949;359276769343 -50 2948;-660045013257 -50 2947;-303594\
    0945511 -51 2946;-4177929963015 -50 2945;11451252815725 -51 2944;-428803444315 -47 2943;26\
    66592244351 -49 2942;4567892694615 -51 2941;-8734258647921 -50 2940;20834339172081 -51 293\
    9;2811274826533 -49 2938;-4260572989647 -51 2937;-246174866909 -46 2936;-20311013276207 -5\
    1 2935;8276651393143 -51 2934;16596620297463 -51 2933;8247639593 -48 2748;444061319481 -4\
    9 2559;-4762153129693 -50 2249;-8688208010907 -51 1935;-1971916543571 -49 1736;89490289794\
    07 -51 1539;758042569779 -48 1340;3046141115351 -51 1020;519169407149 -49 692"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "11111376984791 -51 27039119913779712;\
    3469590427141 -49 27039119645347840;-14265765033931 -51 27039119645344256;3619387081191 -5\
    1 27039119511130112;-16064280761075 -51 27039119511126528;1415828968277 -49 27039119376908\
    800;5178065427617 -51 27039119242691072;-56295541177 -45 27039119108476928;1548617466879 -\
    50 27039119108473344;8790793456547 -50 27039114813505544;-13689567448063 -51 2703911481350\
    5537;-7907357557841 -51 27039114811408392;-6940314719633 -50 27039114811408385;-1024449320\
    4389 -51 27039114807214144;-6752737042817 -51 27039114807214088;-3882376049911 -51 2703911\
    4807214081;-4961294273215 -50 27039114796728328;4210124355707 -51 27039114796728321;873149\
    1447327 -50 27039114792534080;-2332814457049 -50 27039114792534024;-8471209442265 -51 2703\
    9114792534017;9146941780793 -50 27039114788339720;11797413424999 -51 27039114788339713;-17\
    156699637755 -51 27036987395411968;-3593698819667 -51 27036987393314816;-13968053585817 -5\
    1 27036987259097088;-538303987737 -51 27036986858569728;-935211766847 -51 2703698685854105\
    6;5069510716111 -50 27036986856472576;-301600847475 -47 27036986856443904;14385166412867 -\
    51 27036986724352000;8135463607401 -50 27036986724323328;2757607297489 -51 270369867222548\
    48;-18018588515049 -51 27036986722226176;33715176953 -50 27036847272103936;-2874702817155 \
    -50 27036847272099904;-17568870831855 -51 27036847270006784;808124910335 -51 2703684727000\
    2752;7798185545295 -51 27036847265812480;379332359959 -50 27036847265808448;361644969431 -\
    49 27036847263715328;-14142235727957 -51 27036847263711296;5131939053261 -51 2703684726161\
    8176;-301582597111 -47 27036847261614144;-6916541395029 -50 27036847255326720;-16560369542\
    687 -51 27036847255322688;3281628483591 -49 27036847253229568;-1227008575995 -49 270368472\
    53225536;331483031599 -50 27036847196635136;6513147754915 -51 27036847196602880;-356891635\
    6213 -50 27036847186120704;-6697671394997 -51 27036847186116672;5518261252549 -51 27036847\
    051902976;45265063737 -44 27036847051898944;225042147623 -48 27035887883784192;71977562416\
    51 -50 27035887881687040;1067401864243 -48 27035887212724224;-13018393065467 -51 270358872\
    12695552;1076799173015 -49 27035887210627072;6585086154369 -51 27035887210598400;295766988\
    7995 -50 27034788233744384;-938119411169 -50 27034788231647232;-10787057609307 -51 2703478\
    7896131584;-899645713679 -50 27034787896102912;4375373861351 -51 27034787701096448;2064986\
    606455 -51 27034787701067776;10873792392025 -51 27034787694804992;3761521703845 -51 270347\
    87694776320;3077765696985 -49 27034513355866112;-16640807554033 -51 27034513355837440;-259\
    0558670633 -51 27034513353768960;-131392590589 -46 27034513353740288;3258102750233 -51 270\
    34513286660096;-669039730927 -47 27034513286631424;12966578409633 -51 27034513085333504;-1\
    6064671424185 -51 27034513085304832;1523400991109 -50 27034513018224640;14096057566391 -5\
    1 27034513018195968;3838283514451 -49 27034512951115776;-1388751650429 -51 270345129510871\
    04;14756527949665 -51 27034512816898048;4511592997183 -50 27034512816869376;-318384072229\
    5 -51 27034373974949888;1686127936103 -49 27034373974917632;262055688403 -45 2703437377362\
    3296;-2488604777539 -49 27034373773591040;5160589787741 -50 27034373706514432;-12257582420\
    33 -50 27034373706482176;-13134274414855 -51 27034373505187840;488632806847 -48 2703437350\
    5155584;-359909998733 -47 27034373438078976;-1748323894113 -51 27034373438046720;243702743\
    065 -45 27034373303861248;2860119256327 -51 27034373303828992;316385451691 -50 27034373169\
    643520;-2848810024437 -50 27034373169611264;9760173881403 -51 27030318714191936;2857205291\
    5261 -51 27030318714191873;13124646443731 -51 27030318699511872;17732212395193 -51 2703031\
    8699511809;-2354060668997 -50 27030318695317505;-1935507237953 -49 27025992140722176;15332\
    441716329 -50 27025992138625024;-10163510406005 -51 27025991803109376;-11106584962507 -51 \
    27025991803080704;-241171151529 -50 27025991670988800;496313594719 -49 27025991670960128;7\
    814902234835 -50 27025991668891648;-759699942811 -47 27025991668862976;-377911234507 -49 2\
    7025991601782784;2216247125663 -51 27025991601754112;-73021146657 -44 27025922882273344;-2\
    6828152868723 -51 27025922882273288;-3456244053629 -51 27025922880176136;4718006667855 -4\
    9 27025922875981888;5518900303563 -51 27025922875981832;-51853985453615 -51 27025922871787\
    528;5149531806903 -50 27025922867593280;2105168575695 -49 27025922867593224;-107438419598\
    9 -51 27025922865496072;-10226312021729 -51 27025920667680832;-4720128493171 -51 270259206\
    67680776;-1734716483033 -50 27025920657195016;641394810527 -49 27025920653000768;-28411106\
    06525 -50 27025920653000712;-88415198227 -46 27025920648806408;-2058489783343 -50 27025714\
    914033664;-488629525595 -51 27025714914001408;821550387187 -47 27025714911936512;137562620\
    82727 -51 27025714911904256;-3184176324141 -51 27025714909839360;6918658889805 -51 2702571\
    4909807104;-16598126520977 -51 27025714905645056;14244127116077 -50 27025714905612800;-629\
    2919031419 -51 27025714838536192;10426287723307 -51 27025714838503936;6321656127049 -51 27\
    025714771427328;582142644725 -51 27025714771395072;-2689544086677 -48 27025714704318464;-1\
    3804831692207 -51 27025714704286208;-191912747111 -46 27025714637209600;-2286389198123 -5\
    0 27025714637177344;2888752539353 -50 27025714502991872;11735391589817 -51 270257145029596\
    16;35753504791771 -51 27025437813112896;-3231442248447 -50 27025437813112840;412566463737 \
    -50 27025437811015688;1116653557563 -50 27025437743906824;-2760844240881 -50 2702543760968\
    9152;389937209643 -50 27025437609689096;7177064338455 -50 27025358156992512;988471789713 -\
    51 27025358156988928;-660045013257 -50 27025358154895360;-307751044513 -50 270253581548917\
    76;8106034947415 -51 27025358150697472;-472478505677 -50 27025358146503168;-4177929963015 \
    -50 27025358012289024;-9481269865169 -50 27025358012285440;-428803444315 -47 2702379311536\
    9472;32079438478213 -51 27023792712744960;15234261672019 -51 27023792712716288;-4260572989\
    647 -51 27023792578527232;-8734258647921 -50 27023792578498560;8276651393143 -51 270232433\
    59584256;-246174866909 -46 27023243359555584;8247639593 -48 27023243225337856;-47621531296\
    93 -50 27023243091120128;-1971916543571 -49 27023243024011264;8949028979407 -51 2702324295\
    6902400;3046141115351 -51 27023242822684672;-20311013276207 -51 22518544082145792;16596620\
    297463 -51 22518544082142208;-15176147330775 -51 22518544082141704;2949783133779 -51 22518\
    544082141697;1960146459039 -49 22518543813710336;359276769343 -50 22518543813709832;-19757\
    83041983 -50 22518543813709825;1482608015101 -51 22518543813706248;-2323341361047 -51 2251\
    8543813706241;-6611530382311 -51 22518543679492608;11451252815725 -51 22518543679492160;-3\
    035940945511 -51 22518543679492104;-3730779602019 -51 22518543679492097;11092095091707 -5\
    1 22518543679488576;5031000455485 -51 22518543679488520;-544305330091 -49 2251854367948851\
    3"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 20 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ)
    orbit (20 : Fin 339) 20 319 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (20 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (20 : Fin 339) 20 64 255 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (20 : Fin
      339) 84 64 191 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (20 : Fin
      339) 148 64 127 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (20 : Fin
      339) 212 64 63 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 20 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 20 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows020Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows021Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 21 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "29305175566879 -52 3120;-41291532\
    76407 -51 1936;7452692951733 -50 2250;673666740799 -51 1936;16041960543323 -51 2250;-141313708\
    8189 -51 2560;1231450895941 -49 2749;-3609575346785 -51 693;2333406597661 -51 1021;-5105183169\
    695 -50 693;8679853488865 -51 1021;436834113743 -51 1341;7301091505759 -51 1540;6917778816461 \
    -50 1737;-7737180996049 -51 2936;1881996423981 -49 3121;-2475716197751 -50 3122;-374749936060\
    5 -49 3122;-65311875559 -46 3123;-12867951276091 -51 3124;-9314150014851 -51 3125;-71130198823\
    89 -50 3125;-10372134734987 -51 3126;-1690574358833 -47 3127;-1220510581271 -50 3128;261217760\
    2091 -49 3129;-3007414247513 -48 3130;10384766443477 -51 3131;2302308009313 -51 3132;141916239\
    4327 -51 3133;-10629711880353 -50 3134;-2233000540813 -51 3135;-5375461120339 -49 3136;-189654\
    3527987 -50 3137;63071873557 -51 3138;-73817580207 -49 3139;-15964576499125 -50 3140;318860671\
    2917 -50 3141;-8999060066749 -51 3142;-1109323236069 -46 3143;911639718525 -47 3144;6079152203\
    425 -51 3145;385998755261 -47 3146;-2600033645837 -49 3147;5003098455189 -51 3148;209494567160\
    9 -51 3149;732271034269 -51 3150;-332797736847 -49 3151;5869667430685 -51 3152;369782213629 -4\
    9 3153;5843790273543 -50 3154;4783273140243 -50 3155;347830017833 -46 3156;-3034207393081 -51 \
    3157;-16716063846887 -51 3158;-4617839590443 -51 3159;335786603921 -49 3160;-5985228006469 -5\
    1 3161;1619856316089 -50 3162;-6076727116385 -51 3163;2130945325921 -50 3164;-405297069113 -4\
    7 3165;-3122920683677 -49 3166;-12660427422799 -51 3167"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (21 : Fin 339) 21 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (21 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (21 : Fin 339)) 4503599627370496 true 21 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "4467856250963 -50 3168;-55374\
    32032635 -51 3169;9380808486549 -51 3170;2068654153425 -50 3171;2083342543817 -51 3131;-40\
    99252094577 -51 3132;514754259761 -47 3129;28522948341165 -51 3130;-632339288941 -48 3133;\
    22942223054605 -51 3134;-634757878775 -47 3137;2819987884471 -49 3138;12340564384911 -51 3\
    135;17762307654511 -51 3136;716784718901 -50 3139;11663839830243 -51 3140;3370810337297 -5\
    1 3141;314513044751 -47 3142;2452513852891 -47 3143;-96947386827 -50 3145;-398139805579 -4\
    8 3144;306735599803 -50 3146;176172441337 -46 3147;1433547041423 -48 3149;-1839344749351 -\
    49 3148;5661003051567 -51 3150;3982261962509 -51 3151;800460242315 -51 3152;-243520621910\
    7 -51 3154;1112104087549 -50 3153;-10490994157261 -51 3155;-55598956203 -48 3157;-76154094\
    1397 -50 3156;922269984571 -51 3158;576475161247 -51 3159;1179595377719 -50 3160;-86322082\
    8115 -51 3161;-900740553619 -48 3163;-1206939143871 -49 3162;-13997573258565 -51 3164;-638\
    2189159761 -50 3165;-1536093764401 -48 3167;-1835163241725 -51 3166;3129406702439 -49 3168\
    \x3b-22755599514711 -51 3169;850062452697 -49 3170;-11359114682435 -51 3171;7150408236449 \
    -51 3172;3362398487983 -49 3172;-512212789857 -50 3173;4974542333 -51 3174;6882989874185 -\
    51 3174;-1731061785695 -51 3175;-575357025601 -50 3176;-30254258891351 -51 3177;3264426980\
    5887 -51 3177;15542645229173 -51 3178;-8102469848647 -50 3178;3322221428235 -51 3179;-3029\
    3710313 -45 3180;611780701093 -47 3181;75416901837 -49 3181;66183751899 -48 3182;-55195461\
    83131 -51 3183"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (21 : Fin 339) 85 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (21 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (21 : Fin 339)) 4503599627370496 true 85 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-840721497477 -49 3184;5419011209\
    731 -51 3184;8736016509671 -51 3185;-2002047554149 -51 3185;552246062925 -50 3186;-42585727615\
    45 -51 3187;-3815347629907 -51 3187;-2717928196205 -50 3188;-8782661431559 -51 3189;3822878505\
    03 -51 3190;-525046498001 -48 3191;-3235170328037 -51 3191;-17920084107 -47 3192;-68887453766\
    9 -51 3192;2841189150119 -51 3193;6017416584889 -50 3194;-44529617007 -50 3195;1432797153321 -\
    51 3195;-1597797232853 -50 3196;152458575911 -45 3197;3272064938211 -50 3198;-4513280191843 -5\
    1 3199;-55022489277 -44 3199;2817757880325 -49 3200;2590013370299 -51 3201;11216413383863 -51 \
    3200;2710451345935 -51 3201;-10405157808999 -51 3202;-4487947560041 -51 3203;3555996735661 -5\
    1 3204;-13104540581961 -51 3205;3160366764393 -50 3204;-3488243788037 -48 3205;322460881301 -4\
    8 3206;-1005595245865 -51 3207;-1253206767969 -51 3208;2540780616459 -51 3209;2806828934821 -5\
    0 3210;-286981901185 -46 3211;12452268270645 -51 3211;-1483368881289 -50 3212;754366015039 -5\
    0 3213;361847280269 -50 3214;-39918615561 -50 3214;-7927558644351 -50 3215;372586101073 -49 32\
    16;-1749828726469 -50 3217;6472742303945 -50 3218;-143216946055 -48 3218;-5117701917049 -51 32\
    19;1515466987031 -48 3220;2038690197841 -51 3220;3814468104689 -50 3221;364771252147 -50 3222;\
    -970335875581 -51 3223;-8119298535295 -51 3224;1413276213323 -49 3225;3121343614895 -50 3225;4\
    154326311965 -50 3226;1896815084933 -51 3227;-11455932274703 -51 3228;1800489086615 -50 3228;-\
    12769650843103 -51 3229;-5566833723583 -51 3230"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (21 : Fin 339) 149 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (21 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (21 : Fin 339)) 4503599627370496 true 149 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "2262381128995 -51 3231;4971792530\
    887 -51 3232;4035851098851 -49 3233;-5778976691253 -51 3234;8403482726777 -50 3235;43752835594\
    5 -47 3236;-1178119597293 -47 3237;5534489331999 -50 3238;157270469647 -45 3239;2385126389178\
    1 -51 3240;-186257648689 -51 3241;8366119895723 -51 3242;374918802913 -51 3243;4988872745739 -\
    51 3244;4614188620341 -50 3245;-6733104793835 -50 3246;1582366013001 -49 3247;4359091283973 -5\
    1 3248;7078785500247 -51 3249;-9880584671255 -51 3250;-1001342585359 -50 3251;-2660259156441 -\
    51 3252;5795921127133 -51 3253;1550311311103 -51 3254;1953694086905 -50 3255;951311151881 -48 \
    3256;-70505890139 -49 3257;-124963500613 -51 3258;-1686513585591 -49 3259;8182275783913 -51 32\
    60;-1234630518303 -48 3261;-8117905103383 -51 3262;368078522141 -50 3263;10496265244069 -51 32\
    64;108402980875 -51 3265;-3579554505 -43 3266;-3138845811837 -50 3267;-5263011952389 -51 3268;\
    5486395964229 -51 3269;-1881917105883 -51 3270;-274307190409 -46 3271;13994558250399 -51 3272;\
    -258564964685 -50 3234;-15261462413135 -51 3233;824418536247 -49 3235;-75397524315 -47 3237;28\
    91794724893 -51 3236;1031441554907 -51 3238;16550751306787 -51 3239;-17114393007 -42 3240;-891\
    9611803647 -50 3241;-3936068882009 -51 3243;14264486689 -48 3242;-1469466428393 -50 3244;-1686\
    902953577 -50 3245;253760177027 -51 3247;-3527995320365 -51 3246;-831020117509 -49 3248;-37158\
    0519535 -48 3249;1298177027243 -51 3250;-175908224553 -51 3251;-4501954986875 -50 3253;3663894\
    64729 -48 3252;419613287895 -49 3254"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (21 : Fin 339) 213 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (21 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (21 : Fin 339)) 4503599627370496 true 213 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "14933123106037 -51 3256;-4209\
    2182983 -45 3255;6137501022139 -51 3257;284818896653 -49 3258;204899389141 -46 3259;-12408\
    84717247 -51 3260;-5583647333545 -51 3261;-4191409649683 -51 3263;5490474475 -44 3262;-345\
    643503965 -47 3264;6419514377711 -51 3265;561173540755 -50 3267;124609326895 -49 3266;1443\
    964327879 -51 3268;-651972675311 -48 3269;2617736917139 -50 3270;18267626543315 -51 3271;1\
    853532910951 -51 3272;745514416067 -49 3273;172215007183 -51 3273;10035882549753 -51 3274;\
    2169873157229 -49 3275;7439816559971 -51 3275;-676745225015 -50 3276;-124071611943 -48 327\
    7;-1878017239589 -51 3278;-10385469562773 -51 3278;-2956259576287 -49 3279;6347017680867 -\
    51 3280;-1415045388463 -50 3280;936553008191 -49 3281;14624729529751 -51 3282;60578039400\
    3 -50 3283;15523195627145 -51 3283;-3690799600479 -51 3284;7527045776953 -51 3285;-8373515\
    48501 -48 3286;-7872177610727 -50 3286;2186570263491 -51 3287;2461666097239 -51 3288;16148\
    25846201 -51 3288;112463045607 -46 3289;-15845798980817 -51 3290;-3854828556635 -50 3290;4\
    920435844165 -50 3291;-4269997333609 -49 3292;2053748681853 -49 3293;1819449174973 -49 329\
    4;-3928587648955 -51 3294;-1776865302703 -51 3295;-685482862791 -51 3296;12355167724843 -5\
    1 3296;6918612326471 -51 3297;4152251193365 -51 3298;59854050941 -44 3299;-4117895996647 -\
    50 3299;-852571391429 -50 3300;7850062295191 -51 3301;-7390445273323 -51 3302;-11956528699\
    593 -51 3303;1602538786853 -50 3303;6659505491475 -51 3304"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (21 : Fin 339) 277 62 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (21 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (21 : Fin 339)) 4503599627370496 true 277 62 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "6659505491475 -51 3304;-8\
    751451125887 -51 3303;-7390445273323 -51 3302;7850062295191 -51 3301;-852571391429 -50 330\
    0;-287236736423 -50 3299;4152251193365 -51 3298;6918612326471 -51 3297;2917421215513 -49 3\
    296;-1776865302703 -51 3295;3349209050937 -51 3294;2053748681853 -49 3293;-4269997333609 -\
    49 3292;4920435844165 -50 3291;-23555456094087 -51 3290;112463045607 -46 3289;25478074646\
    5 -47 3288;2186570263491 -51 3287;-11221583804731 -50 3286;7527045776953 -51 3285;-3690799\
    600479 -51 3284;16734756415151 -51 3283;14624729529751 -51 3282;936553008191 -49 3281;3516\
    926903941 -51 3280;-2956259576287 -49 3279;-6131743401181 -50 3278;-124071611943 -48 3277;\
    -676745225015 -50 3276;16119309188887 -51 3275;10035882549753 -51 3274;3154272671451 -51 3\
    273;7924045580675 -50 3272;9489796450227 -51 3271;3353556728395 -51 3270;270614561741 -51 \
    3269;-1909523812255 -50 3268;-1288836135541 -49 3267;-104482161425 -49 3266;3263958679293 \
    -50 3265;4965969180629 -51 3264;-3455252605401 -51 3263;-7415124370583 -51 3262;-154606914\
    79969 -51 3261;3470695533333 -50 3260;-47318472463 -49 3259;1014312085999 -51 3258;5855477\
    461583 -51 3257;22543612321085 -51 3256;606744231449 -50 3255;3228764462683 -51 3254;-3207\
    988846617 -51 3253;270856561391 -51 3252;-2178593395271 -51 3251;-2145601911003 -49 3250;4\
    106141343967 -51 3249;1035010813937 -51 3248;6583224229031 -51 3247;-16994204908035 -51 32\
    46;731821416691 -48 3245;2049939888953 -51 3244;-445143759887 -48 3243;8480235789235 -51 3\
    242;-18025481255983 -51 3241;15088694672197 -51 3240;26616061364195 -51 3239;1210042021890\
    5 -51 3238;-156689640201 -44 3237;9892248420013 -51 3236;10052319799271 -50 3235;-62961066\
    20623 -51 3234;881941982269 -51 3233;4971792530887 -51 3232;2262381128995 -51 3231;-556683\
    3723583 -51 3230;-12769650843103 -51 3229;-7854954101473 -51 3228;1896815084933 -51 3227;4\
    154326311965 -50 3226;5947896041541 -50 3225;-8119298535295 -51 3224;-970335875581 -51 322\
    3;364771252147 -50 3222;3814468104689 -50 3221;14162426094089 -51 3220;-5117701917049 -51 \
    3219;5899874519725 -50 3218;-1749828726469 -50 3217;372586101073 -49 3216;-7927558644351 -\
    50 3215;80482166177 -48 3214;754366015039 -50 3213;-1483368881289 -50 3212;3268847432725 -\
    51 3211;2806828934821 -50 3210;2540780616459 -51 3209;-1253206767969 -51 3208;-10055952458\
    65 -51 3207;322460881301 -48 3206;-41010490886257 -51 3205;9876730264447 -51 3204;-4487947\
    560041 -51 3203;-10405157808999 -51 3202;2650232358117 -50 3201;22487444905163 -51 3200;-1\
    1556158819299 -51 3199;3272064938211 -50 3198;152458575911 -45 3197;-1597797232853 -50 319\
    6;1343737919307 -51 3195;6017416584889 -50 3194;2841189150119 -51 3193;-975595883381 -51 3\
    192;-7435542312045 -51 3191;382287850503 -51 3190;-8782661431559 -51 3189;-2717928196205 -\
    50 3188;-2018480097863 -49 3187;552246062925 -50 3186;3366984477761 -50 3185;205612521982\
    3 -51 3184;-5519546183131 -51 3183;66183751899 -48 3182;2522539706209 -49 3181;-3029371031\
    3 -45 3180;3322221428235 -51 3179;-662294468121 -51 3178;298751364317 -48 3177;-5753570256\
    01 -50 3176;-1731061785695 -51 3175;3443982208259 -50 3174;-512212789857 -50 3173;20600002\
    188381 -51 3172;-7221806375585 -51 3171;12781058297337 -51 3170;-14146515773673 -50 3169;1\
    0726669655841 -50 3168;-24949177538007 -51 3167;-14326845976433 -51 3166;-9624565712665 -5\
    0 3165;-9735682606723 -51 3164;-13282651545337 -51 3163;-794021971653 -50 3162;-8560561043\
    23 -48 3161;1851168585561 -50 3160;-1010341107299 -49 3159;-3948448465579 -49 3158;-347899\
    9042705 -51 3157;4803739343931 -50 3156;-924447876775 -51 3155;9252374327979 -51 3154;1851\
    668514807 -50 3153;833765959125 -48 3152;2651071015121 -51 3151;1598318521459 -49 3150;135\
    63322002993 -51 3149;-2354280542215 -51 3148;-1190654115141 -49 3147;3394725641891 -50 314\
    6;5885257429771 -51 3145;1425139631471 -48 3144;233867380753 -47 3143;-3966851350733 -51 3\
    142;9748023763131 -51 3141;-20265313168007 -51 3140;569149558487 -50 3139;11343023411441 -\
    51 3138;-6974606558187 -50 3137;-3739536826845 -51 3136;5053781922049 -50 3135;16827992938\
    99 -51 3134;-3639551917201 -51 3133;-112309005329 -47 3132;6234054493647 -50 3131;44636343\
    61061 -51 3130;4671194641135 -49 3129;-1220510581271 -50 3128;-1690574358833 -47 3127;-103\
    72134734987 -51 3126;-23540189779629 -51 3125;-12867951276091 -51 3124;-65311875559 -46 31\
    23;-9970714918961 -50 3122;1881996423981 -49 3121;29305175566879 -52 3120;-7737180996049 -\
    51 2936;1231450895941 -49 2749;-1413137088189 -51 2560;30947346446789 -51 2250;-4319358169\
    51 -48 1936;6917778816461 -50 1737;7301091505759 -51 1540;436834113743 -51 1341;5506630043\
    263 -50 1021;-13819941686175 -51 693"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-7390445273323 -51 50265583;-85257139\
    1429 -50 50265519;-287236736423 -50 50265455;6918612326471 -51 50265391;2917421215513 -49 \
    50265327;6659505491475 -51 50265231;-8751451125887 -51 50265167;7850062295191 -51 50265135\
    \x3b4152251193365 -51 50265103;2053748681853 -49 50264559;4920435844165 -50 50264495;-2355\
    5456094087 -51 50264431;112463045607 -46 50264367;254780746465 -47 50264303;-177686530270\
    3 -51 50264207;3349209050937 -51 50264143;-4269997333609 -49 50264111;7527045776953 -51 50\
    263535;-3690799600479 -51 50263471;16734756415151 -51 50263407;5932782296255 -51 50263183;\
    -18926240705521 -51 50263119;14624729529751 -51 50263055;-124071611943 -48 50262511;-67674\
    5225015 -50 50262447;16119309188887 -51 50262383;-1789155755395 -51 50262159;-910921413091\
    1 -51 50262095;3353556728395 -51 50066927;-1909523812255 -50 50066863;-1288836135541 -49 5\
    0066831;-104482161425 -49 50066799;7924045580675 -50 50066735;9489796450227 -51 50066671;2\
    70614561741 -51 50066639;4965969180629 -51 50066575;-3455252605401 -51 50066543;-741512437\
    0583 -51 50066511;3263958679293 -50 50066447;-47318472463 -49 50065903;5855477461583 -51 5\
    0065839;22543612321085 -51 50065807;606744231449 -50 50065775;-15460691479969 -51 50065711\
    \x3b3470695533333 -50 50065647;1014312085999 -51 50065615;3228764462683 -51 50065551;-3207\
    988846617 -51 50065519;270856561391 -51 50065487;4106141343967 -51 50001391;1035010813937 \
    -51 50001327;6583224229031 -51 50001295;-16994204908035 -51 50001263;-2178593395271 -51 50\
    001199;-2145601911003 -49 50001135;2049939888953 -51 50001039;-445143759887 -48 50001007;8\
    480235789235 -51 50000975;731821416691 -48 50000911;26616061364195 -51 50000367;1210042021\
    8905 -51 50000303;-156689640201 -44 50000271;9892248420013 -51 50000239;-18025481255983 -5\
    1 50000175;15088694672197 -51 50000111;10052319799271 -50 50000015;-6296106620623 -51 4999\
    9983;881941982269 -51 49999951;2262381128995 -51 49935855;-12769650843103 -51 49935791;-78\
    54954101473 -51 49935727;4971792530887 -51 49935663;-5566833723583 -51 49935567;4154326311\
    965 -50 49935503;5947896041541 -50 49935439;1896815084933 -51 49935375;-970335875581 -51 4\
    9934831;3814468104689 -50 49934767;14162426094089 -51 49934703;-8119298535295 -51 49934639\
    \x3b364771252147 -50 49934543;-5117701917049 -51 49934479;5899874519725 -50 49934415;37258\
    6101073 -49 49870319;-7927558644351 -50 49870255;80482166177 -48 49870191;-1749828726469 -\
    50 49870127;-1483368881289 -50 49869967;3268847432725 -51 49869903;754366015039 -50 498698\
    39;2540780616459 -51 49869295;-1005595245865 -51 49869231;-41010490886257 -51 49869167;280\
    6828934821 -50 49869103;-4487947560041 -51 49868943;2650232358117 -50 49868879;32720649382\
    11 -50 49804783;-1597797232853 -50 49804719;1343737919307 -51 49804655;-11556158819299 -5\
    1 49804527;152458575911 -45 49804495;2841189150119 -51 49804431;-975595883381 -51 49804367\
    \x3b6017416584889 -50 49804303;382287850503 -51 49803759;-2717928196205 -50 49803599;-1550\
    9462703497 -51 49803503;-8782661431559 -51 49803471;552246062925 -50 49803407;336698447776\
    1 -50 49803343;-5519546183131 -51 49739247;66183751899 -48 49739183;2522539706209 -49 4973\
    9119;2056125219823 -51 49738991;3322221428235 -51 49738895;-662294468121 -51 49738831;-302\
    93710313 -45 49738767;-575357025601 -50 49738223;-1731061785695 -51 49738063;463898766552\
    7 -50 49737967;-512212789857 -50 49737871;20600002188381 -51 49737807;-7390445273323 -51 4\
    9280495;-852571391429 -50 49280431;-287236736423 -50 49280367;6659505491475 -51 49280303;-\
    8751451125887 -51 49280239;7850062295191 -51 49280207;6918612326471 -51 49280143;291742121\
    5513 -49 49280079;4152251193365 -51 49280015;2053748681853 -49 49279471;8064006385627 -51 \
    49279279;-10103123521575 -50 49279215;-4269997333609 -49 49279183;112463045607 -46 4927911\
    9;254780746465 -47 49279055;7527045776953 -51 49214959;-3690799600479 -51 49214895;1673475\
    6415151 -51 49214831;2186570263491 -51 49214767;-11221583804731 -50 49214703;936553008191 \
    -49 49214607;3516926903941 -51 49214543;14624729529751 -51 49214479;-124071611943 -48 4921\
    3935;-6589264377589 -50 49213743;3855822386525 -51 49213679;10035882549753 -51 49213583;31\
    54272671451 -51 49213519;12781058297337 -51 45611503;-7221806375585 -51 45611375;107266696\
    55841 -50 45611343;-24949177538007 -51 45611279;-14326845976433 -51 45611247;-141465157736\
    73 -50 45611215;-9735682606723 -51 45611183;-13282651545337 -51 45611119;-794021971653 -5\
    0 45611087;-9624565712665 -50 45611055;1851168585561 -50 45609455;-856056104323 -48 456093\
    27;-3948448465579 -49 45609295;-3478999042705 -51 45609231;4803739343931 -50 45609199;-101\
    0341107299 -49 45609167;-924447876775 -51 45609135;9252374327979 -51 45609071;185166851480\
    7 -50 45609039;2651071015121 -51 45545967;833765959125 -48 45545839;1598318521459 -49 4554\
    5807;13563322002993 -51 45545743;-2354280542215 -51 45545711;3394725641891 -50 45545647;58\
    85257429771 -51 45545583;1425139631471 -48 45545551;-1190654115141 -49 45545519;-396685135\
    0733 -51 45543919;233867380753 -47 45543791;-20265313168007 -51 45543759;11343023411441 -5\
    1 45543695;-3739536826845 -51 45543663;1682799293899 -51 45543599;-112309005329 -47 455435\
    35;4463634361061 -51 45543503;7924045580675 -50 45087151;3353556728395 -51 45087149;948979\
    6450227 -51 45087085;-1288836135541 -49 45086991;-1909523812255 -50 45086989;270614561741 \
    -51 45086927;-104482161425 -49 45086925;-3455252605401 -51 45086831;4965969180629 -51 4508\
    6829;3263958679293 -50 45086767;-7415124370583 -51 45086765;-15460691479969 -51 45083055;-\
    47318472463 -49 45083053;3470695533333 -50 45082989;22543612321085 -51 45082925;5855477461\
    583 -51 45082893;1014312085999 -51 45082861;606744231449 -50 45082829;-3207988846617 -51 4\
    5082765;3228764462683 -51 45082733;270856561391 -51 45082669;-2178593395271 -51 44954927;6\
    583224229031 -51 44954925;1035010813937 -51 44954923;4106141343967 -51 44954921;-214560191\
    1003 -49 44954889;-16994204908035 -51 44954825;-445143759887 -48 44954761;731821416691 -4\
    8 44954729;2049939888953 -51 44954697;8480235789235 -51 44954633;-18025481255983 -51 44946\
    735;-156689640201 -44 44946733;12100420218905 -51 44946731;26616061364195 -51 44946729;150\
    88694672197 -51 44946697;9892248420013 -51 44946633;-6296106620623 -51 44946569;1005231979\
    9271 -50 44946505;881941982269 -51 44946441;-1220510581271 -50 43514351;-10372134734987 -5\
    1 43514191;-23540189779629 -51 43514095;-1690574358833 -47 43514063;-65311875559 -46 43514\
    031;-9970714918961 -50 43513935;-12867951276091 -51 43513903;1881996423981 -49 43512303;12\
    226895089523 -51 43511983;6917778816461 -50 43511951;41960606533315 -51 43511887;293051755\
    66879 -52 43448815;4971792530887 -51 42989999;2262381128995 -51 42989997;-9168242283343 -5\
    0 42989775;-7854954101473 -51 42989773;10205467708863 -51 42989615;5947896041541 -50 42989\
    613;-970335875581 -51 42973679;-8119298535295 -51 42973615;364771252147 -50 42973487;14162\
    426094089 -51 42973423;3814468104689 -50 42973391;5899874519725 -50 42973263;-511770191704\
    9 -51 42973231;-11556158819299 -51 40892780;3272064938211 -50 40892779;-1597797232853 -50 \
    40892715;152458575911 -45 40892623;1343737919307 -51 40892619;2841189150119 -51 40892555;6\
    017416584889 -50 40892463;-975595883381 -51 40892459;-7435542312045 -51 40884588;382287850\
    503 -51 40884587;-2717928196205 -50 40884523;-8782661431559 -51 40884491;-2018480097863 -4\
    9 40884427;552246062925 -50 40884363;3366984477761 -50 40884267;2056125219823 -51 40630636\
    \x3b-5519546183131 -51 40630635;66183751899 -48 40630571;2522539706209 -49 40630475;332222\
    1428235 -51 40630411;-30293710313 -45 40630379;-662294468121 -51 40630315;298751364317 -4\
    8 40622444;-575357025601 -50 40622443;-1731061785695 -51 40622379;3443982208259 -50 406222\
    83;-512212789857 -50 40622219;20600002188381 -51 40622123;372586101073 -49 40498671;804821\
    66177 -48 40498543;-1749828726469 -50 40498479;-7927558644351 -50 40498383;754366015039 -5\
    0 40498319;3268847432725 -51 40498255;-1483368881289 -50 40498191;2540780616459 -51 404822\
    87;-41010490886257 -51 40482159;2806828934821 -50 40482095;-1005595245865 -51 40481999;265\
    0232358117 -50 40481871;-4487947560041 -51 40481807;-7221806375585 -51 7338348;12781058297\
    337 -51 7338347;10726669655841 -50 7338283;-14146515773673 -50 7338220;-24949177538007 -5\
    1 7338219;-14326845976433 -51 7338187;-9735682606723 -51 7338123;-9624565712665 -50 733806\
    0;-13282651545337 -51 7338059;-794021971653 -50 7338027;-856056104323 -48 7330156;18511685\
    85561 -50 7330155;-3948448465579 -49 7330091;-1010341107299 -49 7330059;-3478999042705 -5\
    1 7330027;4803739343931 -50 7329995;-924447876775 -51 7329931;9252374327979 -51 7329867;18\
    51668514807 -50 7329835;1598318521459 -49 7075052;13563322002993 -51 7075051;833765959125 \
    -48 7075049;2651071015121 -51 7075047;-2354280542215 -51 7075015;-1190654115141 -49 707495\
    1;3394725641891 -50 7074919;5885257429771 -51 7074887;1425139631471 -48 7074823;-202653131\
    68007 -51 7058668;11343023411441 -51 7058667;233867380753 -47 7058665;-3966851350733 -51 7\
    058663;-3739536826845 -51 7058631;1682799293899 -51 7058535;-112309005329 -47 7058503;4463\
    634361061 -51 7058439;-1220510581271 -50 3144043;-37421324476315 -51 3143947;-235401897796\
    29 -51 3143883;-14957931293979 -51 3143787;-9970714918961 -50 3143723;1881996423981 -49 31\
    27659;6917778816461 -50 3127467;12226895089523 -51 3127403;41960606533315 -51 3127339;2930\
    5175566879 -52 2619755;-7737180996049 -51 27023243359555584;9748023763131 -51 270232433595\
    51552;-1253206767969 -51 27023243359551496;436834113743 -51 27023243225337856;56914955848\
    7 -50 27023243225333824;322460881301 -48 27023243225333768;-13819941686175 -51 27023243091\
    120128;5053781922049 -50 27023243091116544;-6974606558187 -50 27023243091116096;9876730264\
    447 -51 27023243091116040;-1413137088189 -51 27023242956902400;-3639551917201 -51 27023242\
    956898368;-10405157808999 -51 27023242956898312;-431935816951 -48 27023242822684672;467119\
    4641135 -49 27023242822681088;6234054493647 -50 27023242822680640;22487444905163 -51 27023\
    242822680584"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 21 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ)
    orbit (21 : Fin 339) 21 318 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (21 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (21 : Fin 339) 21 64 254 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (21 : Fin
      339) 85 64 190 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (21 : Fin
      339) 149 64 126 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (21 : Fin
      339) 213 64 62 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_eq

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  checked_rfl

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

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows021Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource346UpperRows022Count001



open ReplayOrbitCoefficients.Generated.UpperBlock346

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock346.termSlice 22 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "36889585862457 -52 1921;37396\
    83967319 -51 1922;7048205396181 -51 1923;-2980421692635 -51 1924;2821095487903 -50 1925;25\
    61560242183 -50 1926;-5087198047345 -51 671;6679530817713 -51 1001;4923077744061 -51 673;1\
    0248806644931 -51 1003;-1185596290757 -50 1327;1313121147463 -51 1527;4483788324253 -49 17\
    25;5243244788333 -51 1927;-1004626073717 -49 1928;-4000724349741 -51 1941;4881485082493 -5\
    1 1942;-337152462935 -48 1943;-8497990970631 -51 1944;5120658523813 -50 1937;-63030467059\
    7 -51 1938;5962274109353 -51 1939;-4326718564511 -51 1940;163991613719 -48 1945;2012012409\
    239 -50 1952;-12512987438661 -51 1953;283358646031 -51 1954;-65783983253 -50 1955;17769554\
    7339 -48 1956;-11992146413059 -51 1957;-3357946606761 -51 1946;384587253639 -48 1947;-6340\
    501090051 -50 1948;2189127278655 -51 1949;8528010317575 -50 1950;-8452882596651 -51 1951;-\
    4901852632157 -50 1958;7879433595121 -51 1959;-2271638581827 -49 1960;-1446242643829 -50 1\
    973;1418046882161 -49 1974;-490123139551 -51 1975;-952216982911 -51 1976;2161827263401 -5\
    1 1970;-38997206019 -42 1971;1945599456193 -51 1972;-1144654300115 -51 1977;-344840697747 \
    -47 1978;-922813456721 -48 1965;681909365143 -48 1966;436304803397 -49 1967;-1021329403086\
    5 -51 1961;1879425411175 -49 1962;691153926093 -51 1963;-8201651457013 -51 1964;-160194006\
    8135 -49 1968;5122207414803 -50 1969;-9505332576261 -51 1983;11981590398911 -51 1984;-6343\
    871883549 -51 1985;-12490754419043 -51 1986;8967571775305 -51 1979;5654171925751 -51 1980;\
    -3346756434765 -51 1981"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (22 : Fin 339) 22 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (22 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (22 : Fin 339)) 4503599627370496 true 22 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-11715270271165 -51 1982;-599\
    2157503567 -49 1987;-1153628677451 -49 1988;6852980600155 -51 1995;-1190192148011 -50 1996\
    \x3b-2234734200355 -51 1997;-2604479455351 -50 1998;-2879046039751 -50 1999;-452722706362\
    1 -50 2000;-2683326505715 -51 1989;-111785567079 -50 1990;-25592758211821 -51 1991;1350166\
    8389475 -51 1992;-895280624709 -50 1993;-1676057224901 -49 1994;-11161388356813 -51 2001;-\
    2611956517165 -49 2002;1135248836987 -51 2003;10112140632255 -51 2016;-316165557935 -48 20\
    17;2182331991527 -51 2018;-10003867328353 -51 2019;-4570284261789 -50 2013;7378592253145 -\
    50 2014;-5086181921889 -51 2015;923188487783 -50 2020;14233720800669 -51 2021;144751166598\
    3 -51 2008;-6579408856729 -51 2009;-1503881607463 -51 2010;823418368067 -49 2004;283342966\
    259 -50 2005;1508983805053 -50 2006;-135073702313 -51 2007;-10446668722619 -51 2011;-11390\
    944254953 -51 2012;-13212699605627 -51 2026;400679673509 -49 2027;10292697004987 -51 2028;\
    -2628998426021 -49 2029;-9271057613007 -51 2022;-336840801831 -50 2023;8008057532145 -51 2\
    024;-210067571523 -47 2025;-7789452777367 -51 2030;-11697098420225 -51 2031;1128315864837\
    5 -51 2035;-4447585966983 -51 2036;-8573165218635 -51 2037;2602400735281 -50 2032;37571461\
    30697 -51 2033;-3219784449705 -51 2034;15788050036041 -51 2038;976980376409 -47 2039;95118\
    29217285 -51 2040;4603799142883 -51 2054;-11210516381077 -51 2055;7193908965207 -50 2056;3\
    561992718087 -51 2057;-13612781073561 -51 2051;-692553866335 -47 2052;-4387107202435 -51 2\
    053;11146483888289 -51 2058;-3918783607035 -51 2059"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (22 : Fin 339) 86 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (22 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (22 : Fin 339)) 4503599627370496 true 86 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-856187016225 -48 2060;-700858365\
    885 -51 2045;4105130490029 -51 2046;-294822989559 -51 2047;1629437078545 -50 2041;-80938887014\
    53 -51 2042;-1406041450343 -51 2043;3408455569159 -51 2044;-1660761101117 -51 2048;10982665909\
    127 -51 2049;8079041148541 -51 2050;-2035921970175 -49 2065;7700116402273 -50 2066;57830468693\
    35 -50 2067;-3836767690481 -50 2068;3894168594097 -51 2061;-6259766672783 -51 2062;-2662576211\
    809 -49 2063;462949655281 -48 2064;-11105484085 -44 2069;133648493799 -50 2070;-3316136046953 \
    -51 2071;1590898266851 -51 2078;-918287195105 -48 2079;-14366080332803 -51 2080;-1519514336270\
    3 -51 2081;245955515315 -46 2082;-4333985635537 -51 2083;-1976717016373 -51 2072;1491210501743\
    7 -51 2073;2166131747629 -48 2074;-10683055841367 -51 2075;-9010910743807 -51 2076;-3776694926\
    897 -50 2077;672854014395 -48 2084;8623804647567 -51 2085;-10475600194853 -50 2086;-8370051379\
    39 -47 2099;-2340954587913 -49 2100;-207667201587 -49 2101;-1038901068747 -50 2102;-1115447061\
    7231 -51 2096;-151506015141 -47 2097;-940322894999 -51 2098;2482453370971 -49 2103;-1765001675\
    8005 -51 2104;-2500693862313 -51 2091;1500008186337 -51 2092;9161035362631 -51 2093;-166981431\
    8857 -50 2087;2308896348603 -51 2088;-2790939595159 -50 2089;985621070223 -49 2090;46972238409\
    3 -46 2094;-1203699856647 -49 2095;1574369800781 -50 2109;-1307978965055 -50 2110;214935914730\
    5 -49 2111;-3116167185703 -51 2112;3254477209669 -49 2105;-15887069110661 -51 2106;82829342707\
    5 -51 2107;1190127902259 -50 2108;-4513470020765 -50 2113"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (22 : Fin 339) 150 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (22 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (22 : Fin 339)) 4503599627370496 true 150 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "8483771134157 -51 2114;-662577887\
    0351 -51 2118;-232265458299 -51 2119;-87154948109 -47 2120;549950143211 -47 2115;157086271817\
    5 -51 2116;1547459867607 -48 2117;4438300297737 -51 2121;2949259773213 -49 2122;626747895519 -\
    48 2123;-6976974049997 -51 2137;10007361831355 -51 2138;-8340319323 -49 2139;1291169305139 -5\
    0 2140;2436703582385 -50 2134;-4782241878655 -50 2135;-9471388357399 -51 2136;-4207421173963 -\
    51 2141;-1519085815849 -51 2142;363301410637 -50 2143;-1686758382791 -49 2128;677758369249 -4\
    8 2129;3540175769035 -51 2130;2865185367769 -49 2124;878017657749 -48 2125;-1560763664147 -50 \
    2126;1723374793413 -50 2127;5958394937297 -50 2131;-1412491845031 -50 2132;6084223967159 -50 2\
    133;-283560092077 -48 2148;-4066812003053 -50 2149;-2769563978849 -50 2150;-9499571526879 -51 \
    2151;-1585433868807 -51 2144;-4000775049809 -51 2145;-4545285474933 -50 2146;-5815245358647 -5\
    1 2147;-1586349682613 -50 2152;3368197455801 -51 2153;-7241337939673 -51 2154;-4912815257449 -\
    51 2158;787310477661 -48 2159;1437742865521 -51 2160;-6385439727429 -51 2155;-322600435595 -4\
    9 2156;8144799824743 -51 2157;1286186701635 -50 2161;310042963205 -50 2162;2847079324993 -49 2\
    163;933229815619 -50 2177;6976482012487 -51 2178;12579244536401 -51 2179;3720734108633 -50 218\
    0;14112260624057 -51 2174;3541360919763 -49 2175;-7086672913083 -51 2176;-1290070086435 -49 21\
    81;620061318091 -49 2182;160162182689 -46 2183;6336436999259 -51 2168;-857791020071 -51 2169;1\
    0318527105701 -51 2170;2994660682861 -50 2164"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (22 : Fin 339) 214 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (22 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (22 : Fin 339)) 4503599627370496 true 214 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-4009180103541 -50 2165;-11514593\
    673463 -51 2166;-5575476741481 -51 2167;-964731585981 -51 2171;2019637914049 -50 2172;-6321828\
    716683 -50 2173;1118500296065 -49 2188;1808093433231 -50 2189;15083671642205 -51 2190;-3111375\
    469087 -50 2191;-5709382270393 -51 2184;7107306802235 -51 2185;-234284150703 -48 2186;28181557\
    18889 -49 2187;387800316463 -49 2192;-9690290288795 -50 2193;-894733237341 -51 2194;3296657209\
    021 -50 2198;-2059900232701 -50 2199;-2248780218599 -51 2200;-3591955961787 -50 2195;261462414\
    049 -48 2196;11087916711257 -51 2197;333329080813 -50 2201;89832727659 -50 2202;-860679843955\
    3 -51 2203;-16201745029895 -51 2204;1085772721687 -51 2219;1430347134835 -49 2220;362612406524\
    9 -50 2221;-4689714210895 -51 2222;632206829915 -49 2216;-2756470931577 -49 2217;284267669599\
    5 -51 2218;-5061361476551 -51 2223;21539977651237 -51 2224;513910646157 -51 2225;-166902828891\
    1 -50 2226;1091389805175 -49 2209;-2644910556941 -50 2210;-2560949668341 -51 2211;639636938817\
    9 -51 2205;-874861307033 -48 2206;3029122960055 -51 2207;3434310218647 -49 2208;-703712871159 \
    -51 2212;2229447363953 -51 2213;-1929021470383 -50 2214;265488579217 -48 2215;352417131919 -4\
    9 2231;-1156480296729 -49 2232;-4283606375389 -51 2233;17636962215 -44 2234;8518078639081 -51 \
    2227;15098239413839 -51 2228;2005605050429 -50 2229;-2350710879831 -49 2230;-1672981037581 -5\
    1 2235;-1020238082503 -50 2236;2418974864743 -51 2237;-151337994865 -48 2238"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (22 : Fin 339) 278 61 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block346.matrixQ orbit (22 : Fin 339)
    (ReplaySquareRows.Block346.matrixRow (22 : Fin 339)) 4503599627370496 true 278 61 (by
    decide) (fun _ => rfl)).trans ?_
  checked_eq

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1672981037581 -51 27039119511126528;\
    2005605050429 -50 27039119509029376;15098239413839 -51 27039119506932224;8518078639081 -5\
    1 27039119504835072;-4283606375389 -51 27039119502737920;-1156480296729 -49 27039119500640\
    768;352417131919 -49 27039119498543616;-151337994865 -48 27039119364325888;2418974864743 -\
    51 27039119232205312;-1020238082503 -50 27039119230108160;-2350710879831 -49 2703911910218\
    5472;17636962215 -44 27039119095890432;-2560949668341 -51 27039115079843848;3029122960055 \
    -51 27039115075649600;265488579217 -48 27039115075649544;-2644910556941 -50 27039115073552\
    392;1091389805175 -49 27039115065163784;2842676695995 -51 27039114945626113;-166902828891\
    1 -50 27039114939335168;-874861307033 -48 27039114939334720;-1929021470383 -50 27039114939\
    334664;-2756470931577 -49 27039114939334657;513910646157 -51 27039114937237505;36261240652\
    49 -50 27039114930946560;6396369388179 -51 27039114930946112;2229447363953 -51 27039114930\
    946056;632206829915 -49 27039114930946049;1430347134835 -49 27039114928849408;215399776512\
    37 -51 27039114928848897;1085772721687 -51 27039114926751745;3434310218647 -49 27039114807\
    218176;-703712871159 -51 27039114796728328;-4689714210895 -51 27039114792534528;-506136147\
    6551 -51 27039114792534017;387800316463 -49 27036986858541056;-894733237341 -51 2703698685\
    6443904;-9690290288795 -50 27036986852249600;-234284150703 -48 27036986850152448;-57093822\
    70393 -51 27036986848055296;15083671642205 -51 27036986841763840;1118500296065 -49 2703698\
    6839666688;-7241337939673 -51 27036986724323328;-1586349682613 -50 27036986722226176;33681\
    97455801 -51 27036986718031872;7107306802235 -51 27036986715963392;-4000775049809 -51 2703\
    6986715934720;2818155718889 -49 27036986713866240;-4545285474933 -50 27036986713837568;-58\
    15245358647 -51 27036986711740416;-1585433868807 -51 27036986709643264;-1129359284911 -49 \
    27036986707546112;-45944839437 -43 27036986705448960;-9499571526879 -51 27036986703351808;\
    -283560092077 -48 27036986701254656;-6321828716683 -50 27036847808974848;6336436999259 -5\
    1 27036847806906368;10318527105701 -51 27036847672688640;2019637914049 -50 270368473392128\
    00;160162182689 -46 27036847339209216;2994660682861 -50 27036847337144320;14112260624057 -\
    51 27036847337112064;-7086672913083 -51 27036847332917760;620061318091 -49 270368473287230\
    08;933229815619 -50 27036847322432000;-964731585981 -51 27036847272103936;-5575476741481 -\
    51 27036847270035456;-1290070086435 -49 27036847261614144;3720734108633 -50 27036847255323\
    136;4564275933921 -51 27036847204995072;-11514593673463 -51 27036847202926592;608422396715\
    9 -50 27036847202897920;3540175769035 -51 27036847198703616;1723374793413 -50 270368471966\
    06464;878017657749 -48 27036847194509312;3541360919763 -49 27036847194505280;-156076366414\
    7 -50 27036847190315008;-1412491845031 -50 27036847188217856;12579244536401 -51 2703684718\
    8214272;5958394937297 -50 27036847186120704;-1686758382791 -49 27036847184023552;-40091801\
    03541 -50 27036847068708864;-4782241878655 -50 27036847068676608;363301410637 -50 27036847\
    068676160;-9471388357399 -51 27036847064481856;8491921921921 -50 27036847053996544;-151908\
    5815849 -51 27036847053996096;1291169305139 -50 27036847051899392;-4207421173963 -51 27036\
    847051898944;2865185367769 -49 27036847049805824;-8340319323 -49 27036847049802240;2436703\
    582385 -50 27036847049801792;-6976974049997 -51 27036847045607488;8483771134157 -51 270358\
    87212695552;-4513470020765 -50 27035887210598400;-15887069110661 -51 27035887204306944;320\
    8549231593 -51 27035887200112640;3254477209669 -49 27035887198015488;-1307978965055 -50 27\
    035887195918336;5481269403517 -51 27035887191724032;1574369800781 -50 27035887189626880;-3\
    316136046953 -51 27034787701067776;-577102487641 -50 27034787694776320;-2662576211809 -49 \
    27034787692679168;-2556169430535 -51 27034787688484864;3894168594097 -51 27034787686387712\
    \x3b5783046869335 -50 27034787684290560;241459294487 -46 27034787680096256;-2035921970175 \
    -49 27034787677999104;8079041148541 -51 27034513091624960;10982665909127 -51 2703451308743\
    0656;-1660761101117 -51 27034513085333504;-294822989559 -51 27034513083236352;410513049002\
    9 -51 27034513079042048;-700858365885 -51 27034513076944896;-1406041450343 -51 27034513009\
    836032;3408455569159 -51 27034512942727168;-856187016225 -48 27034512823160832;-3918783607\
    035 -51 27034512818966528;11146483888289 -51 27034512816869376;-4387107202435 -51 27034512\
    814772224;-8093888701453 -51 27034512810606592;-692553866335 -47 27034512810577920;1629437\
    078545 -50 27034512808509440;-13612781073561 -51 27034512808480768;7193908965207 -50 27034\
    512806383616;3561992718087 -51 27034512804286464;-11210516381077 -51 27034512802189312;460\
    3799142883 -51 27034512800092160;469722384093 -46 27034373773623296;1500008186337 -51 2703\
    4373769428992;-2500693862313 -51 27034373767331840;-1203699856647 -49 27034373700222976;91\
    61035362631 -51 27034373498896384;985621070223 -49 27034373431787520;2482453370971 -49 270\
    34373303828992;2308896348603 -51 27034373299666944;-151506015141 -47 27034373299634688;-16\
    69814318857 -50 27034373297569792;-11154470617231 -51 27034373297537536;-17650016758005 -5\
    1 27034373295440384;-940322894999 -51 27034373289148928;-1038901068747 -50 270343732870517\
    76;-2340954587913 -49 27034373284954624;-837005137939 -47 27034373282857472;-279093959515\
    9 -50 27034373163352064;-207667201587 -49 27034373148639744;11087916711257 -51 27030318850\
    506760;-16201745029895 -51 27030318850506753;-2248780218599 -51 27030318848409601;26146241\
    4049 -48 27030318844215304;-8606798439553 -51 27030318844215297;-2059900232701 -50 2703031\
    8842118145;-3591955961787 -50 27030318835826696;89832727659 -50 27030318835826689;32966572\
    09021 -50 27030318833729537;333329080813 -50 27030318699511809;-11697098420225 -51 2702599\
    1670960128;-7789452777367 -51 27025991668862976;8008057532145 -51 27025991666765824;-21006\
    7571523 -47 27025991664668672;-9271057613007 -51 27025991662571520;10292697004987 -51 2702\
    5991658377216;-2628998426021 -49 27025991656280064;-13212699605627 -51 27025991654182912;-\
    3572893090509 -48 27025991601754112;-3346756434765 -51 27025991599656960;-336840801831 -5\
    0 27025991595491328;-3030549172707 -50 27025991595462656;8967571775305 -51 270259915933655\
    04;-6343871883549 -51 27025991591268352;68347167119 -47 27025991587074048;-9505332576261 -\
    51 27025991584976896;-6385439727429 -51 27025923421241352;-4912815257449 -51 2702592341914\
    4200;2847079324993 -49 27025923352035336;8144799824743 -51 27025923219914816;143774286552\
    1 -51 27025923217817608;310042963205 -50 27025923083599880;-322600435595 -49 2702592295147\
    9360;1570862718175 -51 27025922951479304;6066218362989 -51 27025922949382152;626747895519 \
    -48 27025922947285000;1547459867607 -48 27025922945187848;-87154948109 -47 270259229430906\
    96;2949259773213 -49 27025922938896392;549950143211 -47 27025922936799240;-6625778870351 -\
    51 27025922934702088;1286186701635 -50 27025922882273288;4438300297737 -51 270259228675932\
    24;-3219784449705 -51 27025920803995656;-8573165218635 -51 27025920801898504;951182921728\
    5 -51 27025920799801352;3757146130697 -51 27025920797704200;-4447585966983 -51 27025920795\
    607048;976980376409 -47 27025920791412744;2602400735281 -50 27025920789315592;112831586483\
    75 -51 27025920787218440;15788050036041 -51 27025920653000712;-1503881607463 -51 270257151\
    15360256;1447511665983 -51 27025715113263104;-11390944254953 -51 27025715046154240;-104466\
    68722619 -51 27025714911936512;436304803397 -49 27025714846924800;-1124133935585 -51 27025\
    714844827648;5122207414803 -50 27025714842730496;-1601940068135 -49 27025714838536192;-922\
    813456721 -48 27025714836439040;-135073702313 -51 27025714777718784;-8201651457013 -51 270\
    25714769330176;1508983805053 -50 27025714710609920;691153926093 -51 27025714702221312;-508\
    6181921889 -51 27025714645565952;823418368067 -49 27025714643501056;-4570284261789 -50 270\
    25714643468800;14233720800669 -51 27025714641371648;923188487783 -50 27025714637177344;187\
    9425411175 -49 27025714635112448;7378592253145 -50 27025714635080192;-10003867328353 -51 2\
    7025714632983040;2182331991527 -51 27025714630885888;10112140632255 -51 27025714628788736;\
    1945599456193 -51 27025714511348224;283342966259 -50 27025714509283328;-38997206019 -42 27\
    025714509251072;-344840697747 -47 27025714507153920;-1144654300115 -51 27025714502959616;-\
    10213294030865 -51 27025714500894720;2161827263401 -51 27025714500862464;-952216982911 -5\
    1 27025714498765312;-490123139551 -51 27025714496668160;785715766291 -49 27025714494571008\
    \x3b-1446242643829 -50 27025714490376704;-10683055841367 -51 27025437888610312;-1519514336\
    2703 -51 27025437886513160;14912105017437 -51 27025437882318856;-918287195105 -48 27025437\
    880221704;8623804647567 -51 27025437813112840;-10475600194853 -50 27025437746003976;-37766\
    94926897 -50 27025437613883456;-4333985635537 -51 27025437611786248;-1676057224901 -49 270\
    25358431715840;-111785567079 -50 27025358429618688;-4527227063621 -50 27025358425424384;-1\
    190192148011 -50 27025358423327232;1135248836987 -51 27025358289109504;-2611956517165 -49 \
    27025358154891776;-8452882596651 -51 27025358029062656;13501668389475 -51 2702535802696908\
    8;2189127278655 -51 27025358026965504;-11992146413059 -51 27025358022771200;-667565859651 \
    -48 27025358020674048;-2271638581827 -49 27025358016479744;7879433595121 -51 2702535801228\
    5440;384587253639 -48 27025358010188288;-12512987438661 -51 27025358008091136;16399161371\
    9 -48 27023792578498560;817777772421 -50 27023792574304256;-630304670597 -51 2702379257220\
    7104;5120658523813 -50 27023792570109952;-11195210674111 -51 27023792565915648;48814850824\
    93 -51 27023792563818496;-4000724349741 -51 27023792561721344;-1004626073717 -49 270232430\
    91148800;2561560242183 -50 27023243086954496;-2980421692635 -51 27023243084857344;37396839\
    67319 -51 27023243082760192;4483788324253 -49 27023243015651328;1313121147463 -51 27023242\
    948542464;10248806644931 -51 27023242816421888;6679530817713 -51 27023242814324736;5243244\
    788333 -51 22518543679489024;-4901852632157 -50 22518543679488576;-11161388356813 -51 2251\
    8543679488520;672854014395 -48 22518543679488513;-1185596290757 -50 22518543677391872;8528\
    010317575 -50 22518543677391424;-895280624709 -50 22518543677391368;-9010910743807 -51 225\
    18543677391361;4923077744061 -51 22518543675294720;-6340501090051 -50 22518543675294272;-2\
    5592758211821 -51 22518543675294216;2166131747629 -48 22518543675294209;-5087198047345 -5\
    1 22518543673197568;-3357946606761 -51 22518543673197120;-2683326505715 -51 22518543673197\
    064;-1976717016373 -51 22518543673197057;2821095487903 -50 22518543671100416;177695547339 \
    -48 22518543671099968;-2879046039751 -50 22518543671099912;245955515315 -46 22518543671099\
    905;7048205396181 -51 22518543669003264;-487843888581 -49 22518543669002760;-1436608033280\
    3 -51 22518543669002753;36889585862457 -52 22518543666906112;2012012409239 -50 22518543666\
    905664;6852980600155 -51 22518543666905608;1590898266851 -51 22518543666905601"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 22 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ)
    orbit (22 : Fin 339) 22 317 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block346.matrixQ orbit (22 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit
    (22 : Fin 339) 22 64 253 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (22 : Fin
      339) 86 64 189 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (22 : Fin
      339) 150 64 125 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block346.matrixQ) orbit (22 : Fin
      339) 214 64 61 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 22 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 22 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource346UpperRows022Count001
end
end
end
