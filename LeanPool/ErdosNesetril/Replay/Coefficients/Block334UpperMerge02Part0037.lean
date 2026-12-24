/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.ReplayPlan326337
public import LeanPool.ErdosNesetril.Replay.RunCollect
import LeanPool.ErdosNesetril.Replay.RankedCollect
public import LeanPool.ErdosNesetril.Replay.StreamRow
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.ZipColumns

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Block334UpperMerge02Part0037 -/
section
section
section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows296Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 296 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "38936590479763 -52 5706;707161\
    199865 -51 5707;-152950601643 -47 5707;-11382145630069 -51 5708;6359108809221 -51 5709;-221764\
    45732919 -51 5709;-10931560621815 -51 5710;-2474063030537 -50 5711;338260377153 -47 5711;-2222\
    127684767 -51 5712;-11294414889 -47 5713;-2419130044775 -50 5714;208591272461 -49 5714;8067015\
    36971 -48 5715;-8586357074015 -51 5716;230549556295 -50 5717;2691371698059 -50 5717;9438632132\
    3 -47 5718;-3624083108621 -51 5719;447995424339 -51 5719;-626397175439 -51 5720;2796883015553 \
    -50 5721;559889482505 -48 5722;-162720852233 -50 5722;-2828795310115 -50 5723;10556558228459 -\
    51 5724;9653803168981 -51 5724;2769814407927 -51 5725;3765760439761 -50 5726;399172819833 -49 \
    5727;-7622414414229 -51 5727;14550535795529 -51 5728;-2060948554859 -50 5729;-530991529303 -5\
    1 5730;-3646556930445 -49 5730;-15321965871875 -51 5731;-12573692789493 -50 5732;-302270483752\
    9 -51 5733;-1478402160949 -51 5733;6236592144011 -51 5734;720171249343 -49 5735;-126241357295\
    9 -51 5736;8756690886021 -51 5736"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "3747138656531 -50 5736;720171\
    249343 -49 5735;6236592144011 -51 5734;-2250553499239 -50 5733;-12573692789493 -50 5732;-15321\
    965871875 -51 5731;-15117219251083 -51 5730;-2060948554859 -50 5729;14550535795529 -51 5728;-6\
    025723134897 -51 5727;3765760439761 -50 5726;2769814407927 -51 5725;315786896835 -45 5724;-282\
    8795310115 -50 5723;2076837077787 -50 5722;2796883015553 -50 5721;-626397175439 -51 5720;-1588\
    043842141 -50 5719;94386321323 -47 5718;1460960627177 -49 5717;-8586357074015 -51 5716;8067015\
    36971 -48 5715;-2001947499853 -50 5714;-11294414889 -47 5713;-2222127684767 -51 5712;232019986\
    687 -50 5711;-10931560621815 -51 5710;-7908668461849 -50 5709;-11382145630069 -51 5708;-174004\
    8426423 -51 5707;38936590479763 -52 5706"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-2250553499239 -50 266206477;-1257369\
    2789493 -50 266206476;-15117219251083 -51 266206473;-2060948554859 -50 266206472;145505357\
    95529 -51 266206408;3747138656531 -50 266206313;720171249343 -49 266206312;6236592144011 -\
    51 266206220;-15321965871875 -51 266206216;2076837077787 -50 266204557;2796883015553 -50 2\
    66204556;6513550976537 -49 266204272;-14243947694245 -51 266204271;-6025723134897 -51 2662\
    04269;3765760439761 -50 266204268;-1588043842141 -50 266204265;94386321323 -47 266204264;-\
    2001947499853 -50 266204260;-11294414889 -47 266204259;-626397175439 -51 266204239;-222212\
    7684767 -51 266204227;2769814407927 -51 266204172;806701536971 -48 266204163;-790866846184\
    9 -50 266203248;-11382145630069 -51 266203247;232019986687 -50 266203241;-10931560621815 -\
    51 266203240;-1740048426423 -51 266203236;38936590479763 -52 266203235;374146289323 -48 26\
    6202217;-11133350290807 -50 266202216;-15117219251083 -51 266202212;-2060948554859 -50 266\
    202211;6236592144011 -51 266202124;-385715038173 -50 266202115;2769814407927 -51 134148208\
    \x3b-626397175439 -51 134148207;-6025723134897 -51 134148201;2076837077787 -50 134148200;3\
    765760439761 -50 134148196;2796883015553 -50 134148195;4231484611001 -51 134148175;1143905\
    8110933 -50 134148168;-2001947499853 -50 134148167;-12733766553077 -51 134148163;-11294414\
    889 -47 134148162;232019986687 -50 67039305;-7908668461849 -50 67039304;-1740048426423 -5\
    1 67039303;-10931560621815 -51 67039300;-11382145630069 -51 67039299;38936590479763 -52 67\
    039298"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 296 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (296 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (296 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (296 : Fin 339)) 4503599627370496 true 296 43 (by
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
    expand_routedSlice 296 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 296 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows296Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows297Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 297 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "16664746453273 -51 5706;-12097\
    08109111 -49 5707;-9013615456295 -51 5709;696028624145 -50 5708;853637960571 -50 5709;64261324\
    3775 -51 5711;2927959812627 -49 5710;-2015620665647 -48 5711;4028058377093 -49 5712;1905272598\
    29 -48 5714;1409520451147 -50 5713;-9321642210573 -51 5714;6155781904799 -50 5715;-65482020510\
    3 -49 5717;558252252177 -50 5716;-85486075799 -46 5717;-632706252065 -48 5719;979192786925 -4\
    9 5718;2804828796747 -51 5719;-320301656795 -51 5720;-620472801963 -48 5722;-1754365122917 -4\
    8 5721;663233131485 -49 5722;1989127495545 -50 5724;-8044008132237 -51 5723;8775199246309 -51 \
    5724;-2005408337033 -50 5725;1507802724023 -51 5727;1944192886783 -51 5726;-1376431910227 -48 \
    5727;-2683321727769 -50 5728;16868638157651 -51 5730;-122190222545 -49 5729;-11568777520097 -5\
    1 5730;12487071029921 -51 5731;-12155696896055 -51 5733;-5032533241621 -50 5732;-389700979958\
    5 -50 5733;1985221859855 -51 5734;2343340887883 -49 5736;-499760793241 -51 5735;-227494807424\
    3 -51 5736"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "7098415477289 -51 5736;-49976\
    0793241 -51 5735;1985221859855 -51 5734;-19949716495225 -51 5733;-5032533241621 -50 5732;12487\
    071029921 -51 5731;2649930318777 -50 5730;-122190222545 -49 5729;-2683321727769 -50 5728;-9503\
    652557793 -51 5727;1944192886783 -51 5726;-2005408337033 -50 5725;12753454237399 -51 5724;-804\
    4008132237 -51 5723;-577712472441 -49 5722;-1754365122917 -48 5721;-320301656795 -51 5720;-225\
    6821219773 -51 5719;979192786925 -49 5718;-1338708811495 -49 5717;558252252177 -50 5716;615578\
    1904799 -50 5715;-7797424131941 -51 5714;1409520451147 -50 5713;4028058377093 -49 5712;-154823\
    52081401 -51 5711;2927959812627 -49 5710;-7306339535153 -51 5709;696028624145 -50 5708;-120970\
    8109111 -49 5707;16664746453273 -51 5706"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-19949716495225 -51 266206477;-5032533241\
    621 -50 266206476;2649930318777 -50 266206473;-122190222545 -49 266206472;-2683321727769 -50 2\
    66206408;7098415477289 -51 266206313;-499760793241 -51 266206312;1985221859855 -51 266206220;1\
    2487071029921 -51 266206216;-577712472441 -49 266204557;-1754365122917 -48 266204556;739861899\
    1419 -51 266204272;-6927503627883 -51 266204271;-9503652557793 -51 266204269;1944192886783 -5\
    1 266204268;-2256821219773 -51 266204265;979192786925 -49 266204264;-7797424131941 -51 2662042\
    60;1409520451147 -50 266204259;-320301656795 -51 266204239;4028058377093 -49 266204227;-200540\
    8337033 -50 266204172;6155781904799 -50 266204163;-7306339535153 -51 266203248;696028624145 -5\
    0 266203247;-15482352081401 -51 266203241;2927959812627 -49 266203240;-1209708109111 -49 26620\
    3236;16664746453273 -51 266203235;-803206313621 -47 266202217;-10564827276483 -51 266202216;26\
    49930318777 -50 266202212;-122190222545 -49 266202211;1985221859855 -51 266202124;712042757438\
    3 -51 266202115;-2005408337033 -50 134148208;-320301656795 -51 134148207;-9503652557793 -51 13\
    4148201;-577712472441 -49 134148200;1944192886783 -51 134148196;-1754365122917 -48 134148195;1\
    4211898658985 -50 134148175;2570898885823 -50 134148168;-7797424131941 -51 134148167;-30107324\
    80183 -51 134148163;1409520451147 -50 134148162;-15482352081401 -51 67039305;-7306339535153 -5\
    1 67039304;-1209708109111 -49 67039303;2927959812627 -49 67039300;696028624145 -50 67039299;16\
    664746453273 -51 67039298"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 297 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (297 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (297 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (297 : Fin 339)) 4503599627370496 true 297 42 (by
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
    expand_routedSlice 297 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 297 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows297Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0148



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows296Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows297Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-24450823493703 -51 266206477;-880311\
    3015557 -49 266206476;-9817358613529 -51 266206473;-2305328999949 -50 266206472;9183892339\
    991 -51 266206408;14592692790351 -51 266206313;2380924204131 -51 266206312;4110907001933 -\
    50 266206220;-1417447420977 -50 266206216;921412132905 -50 266204557;-4220577476115 -50 26\
    6204556;33452822897567 -51 266204272;-1323215707633 -47 266204271;-7764687846345 -50 26620\
    4269;9475713766305 -51 266204268;-5432908904055 -51 266204265;1356738072217 -49 266204264;\
    -11801319131647 -51 266204260;1319165132035 -50 266204259;-473349416117 -50 266204239;1389\
    0105823605 -51 266204227;-1241002266139 -51 266204172;9382588052683 -50 266204163;-2312367\
    6458851 -51 266203248;-9990088381779 -51 266203247;-15018312108027 -51 266203241;780278628\
    693 -51 266203240;-6578880862867 -51 266203236;72266083386309 -52 266203235;-123226633791\
    9 -48 266202217;-32831527858097 -51 266202216;-9817358613529 -51 266202212;-2305328999949 \
    -50 266202211;4110907001933 -50 266202124;6348997498037 -51 266202115;-1241002266139 -51 1\
    34148208;-473349416117 -50 134148207;-7764687846345 -50 134148201;921412132905 -50 1341482\
    00;9475713766305 -51 134148196;-4220577476115 -50 134148195;32655281928971 -51 134148175;3\
    502489249189 -48 134148168;-11801319131647 -51 134148167;-3936124758315 -49 134148163;1319\
    165132035 -50 134148162;-15018312108027 -51 67039305;-23123676458851 -51 67039304;-6578880\
    862867 -51 67039303;780278628693 -51 67039300;-9990088381779 -51 67039299;72266083386309 -\
    52 67039298"

theorem rowsMatch : ReplayPlan326337.merge 104 13521606402434446949298167524010
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows296Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows297Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows296Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows297Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows296Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows297Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows296Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows297Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows296Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows297Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0148
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows298Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 298 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "22091513969409 -51 5706;622803\
    5495363 -51 5709;-830317670721 -50 5709;1192942983813 -50 5708;-6149866953409 -51 5711;-124148\
    77130709 -51 5711;-7382985176839 -51 5710;-972237981631 -50 5712;-4712010849181 -50 5714;90724\
    38753565 -50 5714;594096335959 -51 5713;-6147097867213 -50 5715;-6022117169841 -50 5717;515014\
    0283197 -51 5717;1016512032803 -51 5716;8922928693223 -51 5719;-949138593845 -49 5719;-4432748\
    036245 -50 5718;307470668863 -51 5720;16254393059623 -51 5722;705278399989 -48 5722;6349036117\
    59 -50 5721;-14680446619901 -51 5724;2000453160589 -49 5724;-5480651503487 -51 5723;1038132200\
    2577 -50 5725;-647179738571 -50 5727;-1653806585729 -48 5727;-12326950516583 -51 5726;21025574\
    80151 -50 5728;1672793526035 -51 5730;-18156741009741 -51 5730;196827437821 -48 5729;-10928912\
    44055 -51 5731;102048249389 -45 5733;5534798096583 -51 5733;-5838622063697 -50 5732;-106292819\
    29537 -51 5734;6614191851475 -51 5736;10734999536233 -51 5736;567284842213 -48 5735"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "4337297846927 -49 5736;567284\
    842213 -48 5735;-10629281929537 -51 5734;12065886057479 -51 5733;-5838622063697 -50 5732;-1092\
    891244055 -51 5731;-8241973741853 -50 5730;196827437821 -48 5729;2102557480151 -50 5728;-72624\
    06081487 -50 5727;-12326950516583 -51 5726;10381322002577 -50 5725;-6678633977545 -51 5724;-54\
    80651503487 -51 5723;21896620259535 -51 5722;634903611759 -50 5721;307470668863 -51 5720;51263\
    74317843 -51 5719;-4432748036245 -50 5718;-6894094056485 -51 5717;1016512032803 -51 5716;-6147\
    097867213 -50 5715;34065843003 -43 5714;594096335959 -51 5713;-972237981631 -50 5712;-92823720\
    42059 -50 5711;-7382985176839 -51 5710;4567400153921 -51 5709;1192942983813 -50 5708;220915139\
    69409 -51 5706"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "12065886057479 -51 266206477;-5838622\
    063697 -50 266206476;-8241973741853 -50 266206473;196827437821 -48 266206472;210255748015\
    1 -50 266206408;4337297846927 -49 266206313;567284842213 -48 266206312;-10629281929537 -5\
    1 266206220;-1092891244055 -51 266206216;21896620259535 -51 266204557;634903611759 -50 266\
    204556;-6786364017015 -50 266204272;-1116034867671 -49 266204271;-7262406081487 -50 266204\
    269;-12326950516583 -51 266204268;5126374317843 -51 266204265;-4432748036245 -50 266204264\
    \x3b34065843003 -43 266204260;594096335959 -51 266204259;307470668863 -51 266204239;-97223\
    7981631 -50 266204227;10381322002577 -50 266204172;-6147097867213 -50 266204163;4567400153\
    921 -51 266203248;1192942983813 -50 266203247;-9282372042059 -50 266203241;-7382985176839 \
    -51 266203240;22091513969409 -51 266203235;29415077445187 -51 266202217;-3569482694845 -5\
    0 266202216;-8241973741853 -50 266202212;196827437821 -48 266202211;-10629281929537 -51 26\
    6202124;3112223716247 -51 266202115;10381322002577 -50 134148208;307470668863 -51 13414820\
    7;-7262406081487 -50 134148201;21896620259535 -51 134148200;-12326950516583 -51 134148196;\
    634903611759 -50 134148195;-1779833962211 -48 134148175;-8446353716187 -51 134148168;34065\
    843003 -43 134148167;-6664817771587 -50 134148163;594096335959 -51 134148162;-928237204205\
    9 -50 67039305;4567400153921 -51 67039304;-7382985176839 -51 67039300;1192942983813 -50 67\
    039299;22091513969409 -51 67039298"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 298 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (298 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (298 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (298 : Fin 339)) 4503599627370496 true 298 41 (by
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
    expand_routedSlice 298 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 298 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows298Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows299Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 299 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "4636349133721 -49 5706;-845877\
    961967 -50 5707;5723900665841 -51 5707;15304793160895 -51 5710;264761934927 -50 5711;303517235\
    2849 -49 5711;-10221149701935 -51 5720;484495504219 -51 5723;-7607892127147 -50 5724;178980334\
    9075 -50 5724;-2710481821365 -50 5725;4585663721881 -50 5721;-2046189084999 -51 5722;-30423056\
    54129 -50 5722;-3217143615779 -50 5726;-1822624459523 -50 5727;5232177593771 -51 5727;35832206\
    95613 -50 5712;-1251710353945 -48 5716;10147171355027 -51 5717;-12645871204255 -51 5717;263396\
    4161139 -50 5713;781112762243 -48 5714;4895840262095 -51 5714;-2554983736525 -51 5715;-8745779\
    031673 -51 5718;-1422916360419 -51 5719;2703852375131 -50 5719;6637852799855 -51 5728;-8497765\
    796713 -51 5732;5943744829 -41 5733;3654448736797 -51 5733;160214924839 -46 5734;889843158939 \
    -48 5729;-8834963432795 -51 5730;-2066379247241 -51 5730;2508067646695 -50 5731;-798769807982\
    3 -51 5735;-801168584791 -48 5736;-3334745450243 -50 5736"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-6539419789407 -50 5736;-7987\
    698079823 -51 5735;160214924839 -46 5734;9740843441693 -51 5733;-8497765796713 -51 5732;250806\
    7646695 -50 5731;-2725335670009 -49 5730;889843158939 -48 5729;6637852799855 -51 5728;15869286\
    74725 -51 5727;-3217143615779 -50 5726;-2710481821365 -50 5725;-727261097259 -47 5724;48449550\
    4219 -51 5723;-8130800393257 -51 5722;4585663721881 -50 5721;-10221149701935 -51 5720;39847883\
    89843 -51 5719;-8745779031673 -51 5718;-624674962307 -49 5717;-1251710353945 -48 5716;-2554983\
    736525 -51 5715;11144742360039 -51 5714;2633964161139 -50 5713;3583220695613 -50 5712;63351066\
    40625 -50 5711;15304793160895 -51 5710;4032144741907 -51 5707;4636349133721 -49 5706"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "9740843441693 -51 266206477;-84977657\
    96713 -51 266206476;-2725335670009 -49 266206473;889843158939 -48 266206472;6637852799855 \
    -51 266206408;-6539419789407 -50 266206313;-7987698079823 -51 266206312;160214924839 -46 2\
    66206220;2508067646695 -50 266206216;-8130800393257 -51 266204557;4585663721881 -50 266204\
    556;-3533719351343 -49 266204272;-9529187327341 -51 266204271;1586928674725 -51 266204269;\
    -3217143615779 -50 266204268;3984788389843 -51 266204265;-8745779031673 -51 266204264;1114\
    4742360039 -51 266204260;2633964161139 -50 266204259;-10221149701935 -51 266204239;3583220\
    695613 -50 266204227;-2710481821365 -50 266204172;-2554983736525 -51 266204163;63351066406\
    25 -50 266203241;15304793160895 -51 266203240;4032144741907 -51 266203236;4636349133721 -4\
    9 266203235;-3337996137121 -51 266202217;-2060682984567 -48 266202216;-2725335670009 -49 2\
    66202212;889843158939 -48 266202211;160214924839 -46 266202124;11653988093245 -51 26620211\
    5;-2710481821365 -50 134148208;-10221149701935 -51 134148207;1586928674725 -51 134148201;-\
    8130800393257 -51 134148200;-3217143615779 -50 134148196;4585663721881 -50 134148195;46114\
    57654701 -51 134148175;-10150089015529 -51 134148168;11144742360039 -51 134148167;-9137483\
    179507 -50 134148163;2633964161139 -50 134148162;6335106640625 -50 67039305;4032144741907 \
    -51 67039303;15304793160895 -51 67039300;4636349133721 -49 67039298"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 299 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (299 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (299 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (299 : Fin 339)) 4503599627370496 true 299 40 (by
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
    expand_routedSlice 299 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 299 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows299Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0149



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows298Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows299Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "5451682374793 -49 266206477;-20175009\
    924107 -51 266206476;-13692645081871 -50 266206473;135833824595 -45 266206472;108429677601\
    57 -51 266206408;2135175904447 -50 266206313;-3449419342119 -51 266206312;-5502404334689 -\
    51 266206220;3923244049335 -51 266206216;6882909933139 -50 266204557;652570916705 -47 2662\
    04556;-13853802719701 -50 266204272;-13993326798025 -51 266204271;-12937883488249 -51 2662\
    04269;-18761237748141 -51 266204268;4555581353843 -50 266204265;-17611275104163 -51 266204\
    264;19865598168807 -51 266204260;5862024658237 -51 266204259;-619604939567 -47 266204239;1\
    305491356991 -49 266204227;1917710045303 -48 266204172;-14849179470951 -51 266204163;45674\
    00153921 -51 266203248;1192942983813 -50 266203247;-1473632700717 -49 266203241;9902259980\
    07 -48 266203240;4032144741907 -51 266203236;40636910504293 -51 266203235;13038540654033 -\
    50 266202217;-11812214633113 -50 266202216;-13692645081871 -50 266202212;135833824595 -45 \
    266202211;-5502404334689 -51 266202124;3691552952373 -49 266202115;1917710045303 -48 13414\
    8208;-619604939567 -47 134148207;-12937883488249 -51 134148201;6882909933139 -50 134148200\
    \x3b-18761237748141 -51 134148196;652570916705 -47 134148195;-9627214042987 -51 134148175;\
    -4649110682929 -49 134148168;19865598168807 -51 134148167;-7901150475547 -49 134148163;586\
    2024658237 -51 134148162;-1473632700717 -49 67039305;4567400153921 -51 67039304;4032144741\
    907 -51 67039303;990225998007 -48 67039300;1192942983813 -50 67039299;40636910504293 -51 6\
    7039298"

theorem rowsMatch : ReplayPlan326337.merge 98 10867462958206572921828493929130
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows298Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows299Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows298Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows299Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows298Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows299Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows298Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows299Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows298Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows299Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0149
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0074



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0148.source ++
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0149.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-2644093994531 -51 266206477;-5538746\
    1986335 -51 266206476;-37202648777271 -51 266206473;2041353387091 -50 266206472;5006715025\
    037 -49 266206408;18863044599245 -51 266206313;-267123784497 -49 266206312;2719409669177 -\
    51 266206220;1088349207381 -51 266206216;1951080516511 -48 266204557;999989857525 -50 2662\
    04556;5745217458165 -51 266204272;-35164778120153 -51 266204271;-28467259180939 -51 266204\
    269;-2321380995459 -49 266204268;3678253803631 -51 266204265;-12184322815295 -51 266204264\
    \x3b1008034879645 -48 266204260;8500354922307 -51 266204259;-5430188932653 -50 266204239;1\
    9112071251569 -51 266204227;14100678096285 -51 266204172;3915996634415 -51 266204163;-9278\
    138152465 -50 266203248;-7604202414153 -51 266203247;-20912842910895 -51 266203241;8702086\
    612749 -51 266203240;-19896375945 -44 266203236;153539904394895 -52 266203235;810947530235\
    7 -50 266202217;-56455957124323 -51 266202216;-37202648777271 -51 266202212;2041353387091 \
    -50 266202211;2719409669177 -51 266202124;21115209307529 -51 266202115;14100678096285 -51 \
    134148208;-5430188932653 -50 134148207;-28467259180939 -51 134148201;1951080516511 -48 134\
    148200;-2321380995459 -49 134148196;999989857525 -50 134148195;719627121437 -46 134148175;\
    2355867815449 -49 134148168;1008034879645 -48 134148167;-5918637616931 -48 134148163;85003\
    54922307 -51 134148162;-20912842910895 -51 67039305;-9278138152465 -50 67039304;-198963759\
    45 -44 67039303;8702086612749 -51 67039300;-7604202414153 -51 67039299;153539904394895 -5\
    2 67039298"

theorem rowsMatch : ReplayPlan326337.merge 104 13521606402434446949298167524010
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0148.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0149.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0148.checked.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0149.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0148.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0149.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0148.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0149.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0148.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0149.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0074
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows300Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 300 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "23488813578337 -51 5706;-10577\
    059924115 -51 5707;-6287883965079 -50 5711;94488924043 -48 5710;-5556976721183 -51 5711;-21368\
    90387501 -51 5720;-175304455641 -47 5724;1608232178001 -50 5723;6476922204037 -50 5724;-345022\
    085549 -51 5725;-6674172087707 -51 5722;-1016711003397 -47 5721;-5763825695555 -51 5722;172465\
    0804795 -51 5727;-2401808339547 -49 5726;-9326031193135 -51 5727;1152331293879 -51 5712;-20338\
    66688729 -49 5717;-1453545602425 -51 5716;7719809005671 -51 5717;-1612508823799 -48 5714;-2207\
    852225369 -50 5713;401527269589 -49 5714;4203441112331 -50 5715;-21831433779307 -51 5719;-2024\
    369865451 -49 5718;-930239054205 -49 5719;3918552104039 -49 5728;-908000805065 -47 5733;117681\
    09999615 -51 5732;-1915182746115 -50 5733;18603298691 -49 5734;-11308948175987 -51 5730;157736\
    81426995 -51 5729;827375872931 -47 5730;1928076548757 -50 5731;-14969084352169 -51 5736;-59300\
    07771475 -51 5735;-6755819094319 -51 5736"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-2715612930811 -48 5736;-5930\
    007771475 -51 5735;18603298691 -49 5734;-9179189186635 -50 5733;11768109999615 -51 5732;192807\
    6548757 -50 5731;1929065790909 -51 5730;15773681426995 -51 5729;3918552104039 -49 5728;-190034\
    5097085 -49 5727;-2401808339547 -49 5726;-345022085549 -51 5725;5074486558909 -50 5724;1608232\
    178001 -50 5723;-6218998891631 -50 5722;-1016711003397 -47 5721;-2136890387501 -51 5720;-25552\
    389996127 -51 5719;-2024369865451 -49 5718;-415657749245 -51 5717;-1453545602425 -51 5716;4203\
    441112331 -50 5715;-2823490378009 -49 5714;-2207852225369 -50 5713;1152331293879 -51 5712;-181\
    32744651341 -51 5711;94488924043 -48 5710;-10577059924115 -51 5707;23488813578337 -51 5706"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-9179189186635 -50 266206477;117681099996\
    15 -51 266206476;1929065790909 -51 266206473;15773681426995 -51 266206472;3918552104039 -49 26\
    6206408;-2715612930811 -48 266206313;-5930007771475 -51 266206312;18603298691 -49 266206220;19\
    28076548757 -50 266206216;-6218998891631 -50 266204557;-1016711003397 -47 266204556;9733315368\
    573 -51 266204272;1762918753577 -51 266204271;-1900345097085 -49 266204269;-2401808339547 -49 \
    266204268;-25552389996127 -51 266204265;-2024369865451 -49 266204264;-2823490378009 -49 266204\
    260;-2207852225369 -50 266204259;-2136890387501 -51 266204239;1152331293879 -51 266204227;-345\
    022085549 -51 266204172;4203441112331 -50 266204163;-18132744651341 -51 266203241;94488924043 \
    -48 266203240;-10577059924115 -51 266203236;23488813578337 -51 266203235;-20041640909879 -50 2\
    66202217;1459525557035 -49 266202216;1929065790909 -51 266202212;15773681426995 -51 266202211;\
    18603298691 -49 266202124;9765180756835 -50 266202115;-345022085549 -51 134148208;-21368903875\
    01 -51 134148207;-1900345097085 -49 134148201;-6218998891631 -50 134148200;-2401808339547 -49 \
    134148196;-1016711003397 -47 134148195;9559213518541 -51 134148175;-7909537313777 -50 13414816\
    8;-2823490378009 -49 134148167;-6334560708227 -51 134148163;-2207852225369 -50 134148162;-1813\
    2744651341 -51 67039305;-10577059924115 -51 67039303;94488924043 -48 67039300;23488813578337 -\
    51 67039298"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 300 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (300 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (300 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (300 : Fin 339)) 4503599627370496 true 300 39 (by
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
    expand_routedSlice 300 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 300 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows300Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows301Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 301 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "44878092761259 -52 5706;579954\
    5638675 -50 5711;5122472072783 -50 5711;5640582705867 -51 5710;-8020777566347 -51 5720;1160413\
    8061195 -51 5724;3685164292893 -50 5724;1759674614947 -51 5723;-5149111183361 -50 5725;4401004\
    914491 -50 5722;10792452467273 -51 5722;5548876351807 -51 5721;-1956636311679 -51 5727;5803986\
    774567 -50 5727;1183680567303 -48 5726;-4615744596069 -50 5712;6738877377777 -51 5717;-4721159\
    006791 -49 5717;-6389905456077 -50 5716;4555846385605 -50 5714;-1377892011965 -48 5714;-141138\
    94797595 -51 5713;257034201847 -49 5715;-1240930370435 -50 5719;-3392514223099 -51 5719;-93177\
    8538587 -50 5718;-4905382740045 -50 5728;-1530452075887 -50 5733;-14144329395771 -51 5733;-238\
    9962565535 -50 5732;22039774661433 -51 5734;21075246773675 -51 5730;11117192791955 -51 5730;-7\
    27384074525 -51 5729;-2781266512445 -50 5731;514854751957 -50 5736;-1484519108511 -51 5736;240\
    6070131861 -50 5735"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-454809604597 -51 5736;240607\
    0131861 -50 5735;22039774661433 -51 5734;-17205233547545 -51 5733;-2389962565535 -50 5732;-278\
    1266512445 -50 5731;16096219782815 -50 5730;-727384074525 -51 5729;-4905382740045 -50 5728;965\
    1337237455 -51 5727;1183680567303 -48 5726;-5149111183361 -50 5725;18974466646981 -51 5724;175\
    9674614947 -51 5723;19594462296255 -51 5722;5548876351807 -51 5721;-8020777566347 -51 5720;-58\
    74374963969 -51 5719;-931778538587 -50 5718;-12145758649387 -51 5717;-6389905456077 -50 5716;2\
    57034201847 -49 5715;-955721662255 -50 5714;-14113894797595 -51 5713;-4615744596069 -50 5712;5\
    461008855729 -49 5711;5640582705867 -51 5710;44878092761259 -52 5706"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-17205233547545 -51 266206477;-238996\
    2565535 -50 266206476;16096219782815 -50 266206473;-727384074525 -51 266206472;-4905382740\
    045 -50 266206408;-454809604597 -51 266206313;2406070131861 -50 266206312;22039774661433 -\
    51 266206220;-2781266512445 -50 266206216;19594462296255 -51 266204557;5548876351807 -51 2\
    66204556;3414353998797 -50 266204272;-11020136297207 -51 266204271;9651337237455 -51 26620\
    4269;1183680567303 -48 266204268;-5874374963969 -51 266204265;-931778538587 -50 266204264;\
    -955721662255 -50 266204260;-14113894797595 -51 266204259;-8020777566347 -51 266204239;-46\
    15744596069 -50 266204227;-5149111183361 -50 266204172;257034201847 -49 266204163;54610088\
    55729 -49 266203241;5640582705867 -51 266203240;44878092761259 -52 266203235;-883002157607\
    1 -50 266202217;8053783163 -49 266202216;16096219782815 -50 266202212;-727384074525 -51 26\
    6202211;22039774661433 -51 266202124;-3843324626245 -49 266202115;-5149111183361 -50 13414\
    8208;-8020777566347 -51 134148207;9651337237455 -51 134148201;19594462296255 -51 134148200\
    \x3b1183680567303 -48 134148196;5548876351807 -51 134148195;-4101676192375 -50 134148175;9\
    54333033625 -51 134148168;-955721662255 -50 134148167;-12883693374381 -51 134148163;-14113\
    894797595 -51 134148162;5461008855729 -49 67039305;5640582705867 -51 67039300;448780927612\
    59 -52 67039298"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 301 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (301 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (301 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (301 : Fin 339)) 4503599627370496 true 301 38 (by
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
    expand_routedSlice 301 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 301 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows301Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0150



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows300Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows301Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-35563611920815 -51 266206477;69881848685\
    45 -51 266206476;34121505356539 -51 266206473;7523148676235 -50 266206472;2931721468033 -50 26\
    6206408;-22179713051085 -51 266206313;-1117867507753 -51 266206312;22114187856197 -51 26620622\
    0;-106648745461 -47 266206216;7156464512993 -51 266204557;-10718499702545 -51 266204556;165620\
    23366167 -51 266204272;-4628608771815 -50 266204271;2049956849115 -51 266204269;-34447204941 -\
    49 266204268;-982086405003 -46 266204265;-4980518269489 -50 266204264;-6602702418273 -50 26620\
    4260;-18529599248333 -51 266204259;-1269708494231 -48 266204239;-8079157898259 -51 266204227;-\
    10643244452271 -51 266204172;4717509516025 -50 266204163;3711290771575 -51 266203241;639649409\
    8211 -51 266203240;-10577059924115 -51 266203236;91855719917933 -52 266203235;-14435831242975 \
    -49 266202217;733789670099 -48 266202216;34121505356539 -51 266202212;7523148676235 -50 266202\
    211;22114187856197 -51 266202124;2078531504345 -50 266202115;-10643244452271 -51 134148208;-12\
    69708494231 -48 134148207;2049956849115 -51 134148201;7156464512993 -51 134148200;-3444720494\
    1 -49 134148196;-10718499702545 -51 134148195;1355861133791 -51 134148175;-14864741593929 -51 \
    134148168;-6602702418273 -50 134148167;-1201140880163 -47 134148163;-18529599248333 -51 134148\
    162;3711290771575 -51 67039305;-10577059924115 -51 67039303;6396494098211 -51 67039300;9185571\
    9917933 -52 67039298"

theorem rowsMatch : ReplayPlan326337.merge 94 50342894930936546046084033194
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows300Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows301Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows300Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows301Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows300Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows301Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows300Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows301Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows300Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows301Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0150
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows302Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 302 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "24043460185905 -51 5737;-24912\
    80275633 -50 5738;6014946890077 -49 5738;-8356374659937 -51 5739;15595245750941 -51 5740;-7859\
    760013517 -51 5741;1174021046387 -50 5741;8390451876211 -51 5742;12055843764439 -50 5743;17023\
    816613035 -51 5744;-949671306901 -51 5744;4234109040369 -51 5745;17409816042005 -51 5746;80595\
    2659069 -48 5746;743893098621 -51 5739;-569919367451 -48 5743;14148554629549 -51 5744;-2881342\
    588037 -49 5744;25125420138063 -51 5740;5960647828313 -51 5741;2521618996557 -50 5741;-7891502\
    648101 -51 5742;-9946687872959 -51 5745;4084749508811 -50 5746;843295595237 -48 5746;752992415\
    031 -51 5747;3720156753287 -51 5748;4448014513421 -50 5749;2109599223321 -50 5749;93454920432\
    3 -51 5750;17011299334281 -51 5748;-4952563268299 -49 5749;-2186427827975 -51 5749;-5985931963\
    681 -51 5750;9623370099795 -51 5751;1039110220839 -50 5752;2426928761493 -51 5752"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "4505149203171 -51 5752;962337\
    0099795 -51 5751;-2525691379679 -50 5750;-8881453427687 -51 5749;1295716005473 -47 5748;752992\
    415031 -51 5747;38773301094075 -51 5746;-2856289416295 -50 5745;18697329583535 -51 5744;977616\
    6294635 -50 5743;249474614055 -50 5742;1373041975171 -49 5741;10180166472251 -49 5740;-1903120\
    390329 -49 5739;9538613504521 -50 5738;24043460185905 -51 5737"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-8881453427687 -51 266206480;12957160\
    05473 -47 266206479;752992415031 -51 266206415;4505149203171 -51 266206320;9623370099795 -\
    51 266206319;-2525691379679 -50 266206223;18697329583535 -51 266204560;9776166294635 -50 2\
    66204559;38773301094075 -51 266204272;-2856289416295 -50 266204271;1373041975171 -49 26620\
    4269;10180166472251 -49 266204268;-1903120390329 -49 266204236;249474614055 -50 266204172;\
    9538613504521 -50 266203248;24043460185905 -51 266203247;-1094076056129 -49 266202224;3035\
    4826187363 -51 266202223;-4298390344327 -51 266202127;-3556766166603 -50 134148271;2873531\
    5338805 -50 134148202;1729969219585 -48 134148197;1373041975171 -49 134148170;101801664722\
    51 -49 134148165;9538613504521 -50 67039370;24043460185905 -51 67039365"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 302 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (302 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (302 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (302 : Fin 339)) 4503599627370496 true 302 37 (by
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
    expand_routedSlice 302 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 302 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows302Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows303Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 303 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "29828695108789 -51 5737;954764\
    3398087 -51 5738;7491155762393 -50 5739;22973857356641 -51 5741;63303788339 -47 5740;-12254188\
    97657 -51 5741;-6055790450963 -51 5742;7466684110803 -51 5744;4535548018925 -51 5743;648017371\
    1235 -50 5744;-11235978232943 -51 5746;-3240174678075 -51 5745;5264444936417 -51 5746;-1438632\
    600875 -49 5739;10579315745071 -51 5744;-28598118580875 -51 5743;16650729528741 -51 5744;18467\
    22288463 -51 5741;-9625544734255 -51 5740;-1410784872053 -51 5741;3352814092477 -50 5742;-2345\
    327929505 -50 5746;2844971984883 -51 5745;-3515725848971 -49 5746;-857044278665 -50 5747;-2221\
    487277955 -50 5749;-932214273649 -50 5748;-3578311547429 -51 5749;-1278881463553 -47 5750;4288\
    319490879 -51 5749;1403448815685 -50 5748;12918963494483 -51 5749;-9582955598701 -51 5750;-298\
    8906839969 -50 5752;2056714025957 -51 5751;-1091605144095 -51 5752"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-7069418824033 -51 5752;20567\
    14025957 -51 5751;-30045059015549 -51 5750;9185996882023 -51 5749;117808635509 -48 5748;-85704\
    4278665 -50 5747;-6181273137855 -49 5746;-49400336649 -48 5745;47657076807085 -51 5744;-120312\
    85280975 -50 5743;649837733991 -51 5742;11092187937697 -50 5741;-8612684120831 -51 5740;461389\
    0560643 -50 5739;9547643398087 -51 5738;29828695108789 -51 5737"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "9185996882023 -51 266206480;117808635509 \
    -48 266206479;-857044278665 -50 266206415;-7069418824033 -51 266206320;2056714025957 -51 26620\
    6319;-30045059015549 -51 266206223;47657076807085 -51 266204560;-12031285280975 -50 266204559;\
    -6181273137855 -49 266204272;-49400336649 -48 266204271;11092187937697 -50 266204269;-86126841\
    20831 -51 266204268;4613890560643 -50 266204236;649837733991 -51 266204172;9547643398087 -51 2\
    66203248;29828695108789 -51 266203247;1058289028995 -50 266202224;2999183110029 -51 266202223;\
    -31759147572879 -51 266202127;9877618855277 -51 134148271;22931984255665 -51 134148202;-122288\
    86627571 -50 134148197;11092187937697 -50 134148170;-8612684120831 -51 134148165;954764339808\
    7 -51 67039370;29828695108789 -51 67039365"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 303 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (303 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (303 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (303 : Fin 339)) 4503599627370496 true 303 36 (by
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
    expand_routedSlice 303 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 303 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows303Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0151



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows302Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows303Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2379245737 -44 266206480;2709240646455 -4\
    8 266206479;-961096142299 -51 266206415;-1282134810431 -50 266206320;1460010515719 -48 2662063\
    19;-35096441774907 -51 266206223;16588601597655 -49 266204560;-563779746585 -48 266204559;1404\
    8208542655 -51 266204272;-3053890762891 -50 266204271;13838271888039 -50 266204269;32107981768\
    173 -51 266204268;807649779985 -50 266204236;1148786962101 -51 266204172;28624870407129 -51 26\
    6203248;26936077647347 -50 266203247;-1129863083263 -50 266202224;2084625581087 -47 266202223;\
    -18028768958603 -50 266202127;2764086522071 -51 134148271;80402614933275 -51 134148202;-530900\
    9749231 -50 134148197;13838271888039 -50 134148170;32107981768173 -51 134148165;2862487040712\
    9 -51 67039370;26936077647347 -50 67039365"

theorem rowsMatch : ReplayPlan326337.merge 52 3002399751580330
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows302Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows303Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows302Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows303Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows302Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows303Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows302Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows303Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows302Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows303Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0151
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0075



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0150.source ++
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0151.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2379245737 -44 266206480;270924064645\
    5 -48 266206479;-35563611920815 -51 266206477;6988184868545 -51 266206476;34121505356539 -\
    51 266206473;7523148676235 -50 266206472;-961096142299 -51 266206415;2931721468033 -50 266\
    206408;-1282134810431 -50 266206320;1460010515719 -48 266206319;-22179713051085 -51 266206\
    313;-1117867507753 -51 266206312;-35096441774907 -51 266206223;22114187856197 -51 26620622\
    0;-106648745461 -47 266206216;16588601597655 -49 266204560;-563779746585 -48 266204559;715\
    6464512993 -51 266204557;-10718499702545 -51 266204556;15305115954411 -50 266204272;-38412\
    49767353 -49 266204271;29726500625193 -51 266204269;31970192948409 -51 266204268;-98208640\
    5003 -46 266204265;-4980518269489 -50 266204264;-6602702418273 -50 266204260;-185295992483\
    33 -51 266204259;-1269708494231 -48 266204239;807649779985 -50 266204236;-8079157898259 -5\
    1 266204227;-4747228745085 -50 266204172;4717509516025 -50 266204163;28624870407129 -51 26\
    6203248;26936077647347 -50 266203247;3711290771575 -51 266203241;6396494098211 -51 2662032\
    40;-10577059924115 -51 266203236;91855719917933 -52 266203235;-1129863083263 -50 266202224\
    \x3b2084625581087 -47 266202223;-14435831242975 -49 266202217;733789670099 -48 266202216;3\
    4121505356539 -51 266202212;7523148676235 -50 266202211;-18028768958603 -50 266202127;2211\
    4187856197 -51 266202124;2078531504345 -50 266202115;2764086522071 -51 134148271;-10643244\
    452271 -51 134148208;-1269708494231 -48 134148207;80402614933275 -51 134148202;20499568491\
    15 -51 134148201;7156464512993 -51 134148200;-5309009749231 -50 134148197;-34447204941 -4\
    9 134148196;-10718499702545 -51 134148195;1355861133791 -51 134148175;13838271888039 -50 1\
    34148170;-14864741593929 -51 134148168;-6602702418273 -50 134148167;32107981768173 -51 134\
    148165;-1201140880163 -47 134148163;-18529599248333 -51 134148162;28624870407129 -51 67039\
    370;26936077647347 -50 67039365;3711290771575 -51 67039305;-10577059924115 -51 67039303;63\
    96494098211 -51 67039300;91855719917933 -52 67039298"

theorem rowsMatch : ReplayPlan326337.merge 74 426703038251798052869865012366173081605
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0150.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0151.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0150.checked.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0151.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0150.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0151.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0150.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0151.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0150.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0151.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0075
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge02Part0037



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0074.source ++
    EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0075.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2379245737 -44 266206480;270924064645\
    5 -48 266206479;-19103852957673 -50 266206477;-24199638558895 -50 266206476;-770285855183 \
    -49 266206473;4782251031663 -49 266206472;-961096142299 -51 266206415;12945151518107 -50 2\
    66206408;-1282134810431 -50 266206320;1460010515719 -48 266206319;-3238934035 -41 26620631\
    3;-2186362645741 -51 266206312;-35096441774907 -51 266206223;12416798762687 -50 266206220;\
    -618030719995 -51 266206216;16588601597655 -49 266204560;-563779746585 -48 266204559;22765\
    108645081 -51 266204557;-8718519987495 -51 266204556;36355449366987 -51 266204272;-5052977\
    7189565 -51 266204271;629620722127 -50 266204269;22684668966573 -51 266204268;-27748511156\
    465 -51 266204265;-22145359354273 -51 266204264;-2570562899693 -50 266204260;-501462216301\
    3 -50 266204259;-10509022909577 -50 266204239;807649779985 -50 266204236;5516456676655 -5\
    0 266204227;4606220606115 -51 266204172;13351015666465 -51 266204163;10068594102199 -51 26\
    6203248;46267952880541 -51 266203247;-2150194017415 -48 266203241;943661294435 -47 2662032\
    40;-13123796045075 -51 266203236;61348906078207 -50 266203235;-1129863083263 -50 266202224\
    \x3b2084625581087 -47 266202223;-20762187183593 -50 266202217;-50585639763531 -51 26620221\
    6;-770285855183 -49 266202212;4782251031663 -49 266202211;-18028768958603 -50 266202127;12\
    416798762687 -50 266202124;25272272316219 -51 266202115;2764086522071 -51 134148271;172871\
    6822007 -50 134148208;-10509022909577 -50 134148207;80402614933275 -51 134148202;-16510813\
    95739 -47 134148201;22765108645081 -51 134148200;-5309009749231 -50 134148197;-14723926252\
    5 -45 134148196;-8718519987495 -51 134148195;24383929019775 -51 134148175;13838271888039 -\
    50 134148170;-5441270332133 -51 134148168;-2570562899693 -50 134148167;32107981768173 -51 \
    134148165;-8320919377257 -48 134148163;-5014622163013 -50 134148162;28624870407129 -51 670\
    39370;26936077647347 -50 67039365;-2150194017415 -48 67039305;-9278138152465 -50 67039304;\
    -13123796045075 -51 67039303;943661294435 -47 67039300;-7604202414153 -51 67039299;6134890\
    6078207 -50 67039298"

theorem rowsMatch : ReplayPlan326337.merge 121 3008576840187966721532691869914389870385829
    EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0074.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0075.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0074.checked.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0075.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0074.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0075.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0074.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0075.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0074.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0075.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge02Part0037
end
end

section
section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows304Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 304 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "29900220277017 -51 5737;-18583\
    115646405 -51 5739;11728159109803 -51 5741;-5907825481873 -51 5741;7696765178345 -51 5740;-362\
    7035762259 -50 5742;7083173339971 -50 5744;9200712805317 -51 5744;14592927588075 -51 5743;-708\
    1433523167 -51 5746;11145316875095 -50 5746;-1116568734751 -51 5745;-1195272529495 -49 5739;16\
    08473122741 -51 5744;4986897325653 -51 5744;-2857733201531 -51 5743;12547767682729 -51 5741;13\
    117068641511 -51 5741;-5709438126597 -51 5740;-339015515583 -48 5742;-2199815959625 -51 5746;1\
    110547285025 -50 5746;1081147719603 -49 5745;6163902574073 -50 5747;-11061069988007 -51 5749;7\
    7993843175 -45 5749;176104972011 -46 5748;-18674405145769 -51 5750;313484919519 -45 5749;-8924\
    438149985 -51 5749;1116572719199 -48 5748;-10704574253705 -51 5750;116514609353 -45 5752;19530\
    75604415 -51 5752;-895642990265 -51 5751"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "9410010603007 -51 5752;-89564\
    2990265 -51 5751;-14689489699737 -50 5750;633641584303 -48 5749;1820992607243 -48 5748;6163902\
    574073 -50 5747;1903809854681 -48 5746;3208022143661 -51 5745;29962429933653 -51 5744;73344964\
    9159 -47 5743;-4983097824591 -50 5742;15742584976085 -50 5741;496831762937 -49 5740;-233642057\
    64385 -51 5739;29900220277017 -51 5737"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "633641584303 -48 266206480;1820992607243 \
    -48 266206479;6163902574073 -50 266206415;9410010603007 -51 266206320;-895642990265 -51 266206\
    319;-14689489699737 -50 266206223;29962429933653 -51 266204560;733449649159 -47 266204559;1903\
    809854681 -48 266204272;3208022143661 -51 266204271;15742584976085 -50 266204269;496831762937 \
    -49 266204268;-23364205764385 -51 266204236;-4983097824591 -50 266204172;29900220277017 -51 26\
    6203247;14479143277431 -51 266202224;13672297867679 -51 266202223;-266424597677 -45 266202127;\
    -33330401413567 -51 134148271;45192908771101 -51 134148202;14943216530205 -51 134148197;157425\
    84976085 -50 134148170;496831762937 -49 134148165;29900220277017 -51 67039365"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 304 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (304 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (304 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (304 : Fin 339)) 4503599627370496 true 304 35 (by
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
    expand_routedSlice 304 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 304 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows304Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows305Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 305 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "10394514115283 -50 5753;-47786\
    89702041 -50 5754;7893733360287 -51 5754;-2029116539757 -49 5754;5209862354099 -51 5755;206314\
    6911743 -50 5756;-2597386744025 -50 5756;834351487475 -51 5756;11387765612387 -51 5757;-248798\
    8800397 -49 5757;4491303578165 -51 5757;5810115150527 -51 5758;-1262188054521 -49 5759;-519185\
    198063 -48 5759;2014508692061 -51 5759;1140155838039 -48 5760;-5469003043051 -51 5760;35876878\
    7813 -48 5760;-185830934821 -46 5761;-1581731713899 -50 5762;-1232933119137 -49 5762;350639719\
    547 -50 5762;1164781072271 -50 5763;2641970137159 -50 5764;-1601979270233 -51 5764;11464291513\
    27 -50 5764;-886052992273 -47 5765;-12773124130829 -51 5766;-1327696481981 -51 5766;5876768673\
    63 -50 5766;-347339032421 -48 5767;5435443571779 -51 5768;3724317666515 -50 5768;102134350962\
    1 -51 5768"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "6952711207215 -50 5768;-34733\
    9032421 -48 5767;-3231366719521 -49 5766;-886052992273 -47 5765;5974819306739 -51 5764;1164781\
    072271 -50 5763;-1848479116313 -49 5762;-185830934821 -46 5761;6522393963765 -51 5760;-7187725\
    110527 -51 5759;5810115150527 -51 5758;1481778497241 -49 5757;-234128177089 -51 5756;520986235\
    4099 -51 5755;-9780112202823 -51 5754;10394514115283 -50 5753"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-3231366719521 -49 266337324;695271120721\
    5 -50 266337320;-347339032421 -48 266337318;5974819306739 -51 266337315;1164781072271 -50 2663\
    37313;-886052992273 -47 266337281;-1848479116313 -49 266336296;-332665573381 -50 266336291;-18\
    5830934821 -46 266336290;5810115150527 -51 266336289;-234128177089 -51 266206287;148177849724\
    1 -49 266206280;-9780112202823 -51 266206275;10394514115283 -50 266206274;6952711207215 -50 26\
    6206220;-3231366719521 -49 266206216;-347339032421 -48 266206214;5974819306739 -51 266206211;5\
    209862354099 -51 266206210;-886052992273 -47 266206209;1164781072271 -50 266206208;-1848479116\
    313 -49 266204172;-332665573381 -50 266204163;-185830934821 -46 266204162;5810115150527 -51 26\
    6204160;1481778497241 -49 266140684;-234128177089 -51 266140680;-9780112202823 -51 266140675;5\
    209862354099 -51 266140673;10394514115283 -50 266140672"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 305 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (305 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (305 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (305 : Fin 339)) 4503599627370496 true 305 34 (by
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
    expand_routedSlice 305 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 305 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows305Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0152



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows304Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows305Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-3231366719521 -49 266337324;695271120721\
    5 -50 266337320;-347339032421 -48 266337318;5974819306739 -51 266337315;1164781072271 -50 2663\
    37313;-886052992273 -47 266337281;-1848479116313 -49 266336296;-332665573381 -50 266336291;-18\
    5830934821 -46 266336290;5810115150527 -51 266336289;633641584303 -48 266206480;1820992607243 \
    -48 266206479;6163902574073 -50 266206415;9410010603007 -51 266206320;-895642990265 -51 266206\
    319;-234128177089 -51 266206287;1481778497241 -49 266206280;-9780112202823 -51 266206275;10394\
    514115283 -50 266206274;-14689489699737 -50 266206223;6952711207215 -50 266206220;-32313667195\
    21 -49 266206216;-347339032421 -48 266206214;5974819306739 -51 266206211;5209862354099 -51 266\
    206210;-886052992273 -47 266206209;1164781072271 -50 266206208;29962429933653 -51 266204560;73\
    3449649159 -47 266204559;1903809854681 -48 266204272;3208022143661 -51 266204271;1574258497608\
    5 -50 266204269;496831762937 -49 266204268;-23364205764385 -51 266204236;-8680056057217 -50 26\
    6204172;-332665573381 -50 266204163;-185830934821 -46 266204162;5810115150527 -51 266204160;29\
    900220277017 -51 266203247;14479143277431 -51 266202224;13672297867679 -51 266202223;-26642459\
    7677 -45 266202127;1481778497241 -49 266140684;-234128177089 -51 266140680;-9780112202823 -51 \
    266140675;5209862354099 -51 266140673;10394514115283 -50 266140672;-33330401413567 -51 1341482\
    71;45192908771101 -51 134148202;14943216530205 -51 134148197;15742584976085 -50 134148170;4968\
    31762937 -49 134148165;29900220277017 -51 67039365"

theorem rowsMatch : ReplayPlan326337.merge 54 6595924654543266725807609173
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows304Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows305Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows304Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows305Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows304Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows305Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows304Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows305Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows304Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows305Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0152
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows306Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 306 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "44752601097205 -52 5769;642282\
    91861 -50 5770;-1475301146075 -51 5770;-102535946839 -51 5771;423812891441 -50 5772;9836818007\
    423 -51 5773;-1061415285123 -51 5773;4325094823683 -51 5774;9208112910101 -51 5775;49261636827\
    47 -51 5775;-1192849285007 -49 5760;2825109978977 -49 5776;-7871265969561 -50 5777;-1380636111\
    301 -50 5777;-878957115721 -51 5778;619736631683 -50 5779;-690718009425 -49 5779;514714013113\
    9 -51 5780;-5950013253649 -51 5781;8348866403491 -51 5782;626435712789 -51 5782;349326752541 -\
    48 5783;-4795093285011 -51 5784;-129308423009 -47 5785;-7765862395223 -51 5785;-5603377159121 \
    -51 5786;5610746149599 -51 5787;609145272391 -49 5788;5225138197727 -50 5788;6531433077431 -5\
    1 5789;1070249836929 -50 5790;967215423895 -50 5791;3009090483971 -50 5791"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "1988152953933 -49 5791;107024\
    9836929 -50 5790;6531433077431 -51 5789;6443428742509 -50 5788;5610746149599 -51 5787;-5603377\
    159121 -51 5786;-9834797163367 -51 5785;-4795093285011 -51 5784;349326752541 -48 5783;11219127\
    64535 -48 5782;-5950013253649 -51 5781;5147140131139 -51 5780;-761699387167 -50 5779;-87895711\
    5721 -51 5778;-4625951040431 -49 5777;2825109978977 -49 5776;883392287053 -47 5775;43250948236\
    83 -51 5774;2193850680575 -49 5773;423812891441 -50 5772;-102535946839 -51 5771;-134684456235\
    3 -51 5770;44752601097205 -52 5769;-1192849285007 -49 5760"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "6443428742509 -50 266337389;561074614959\
    9 -51 266337388;1988152953933 -49 266337385;1070249836929 -50 266337384;-9834797163367 -51 266\
    337380;-4795093285011 -51 266337379;6531433077431 -51 266337320;349326752541 -48 266337315;-56\
    03377159121 -51 266337283;-761699387167 -50 266336365;-878957115721 -51 266336364;112191276453\
    5 -48 266336361;-5950013253649 -51 266336360;-4625951040431 -49 266336356;2825109978977 -49 26\
    6336355;5147140131139 -51 266336296;-1192849285007 -49 266336291;2193850680575 -49 266206320;4\
    23812891441 -50 266206319;17486872946799 -50 266206313;3019085161785 -49 266206312;65314330774\
    31 -51 266206310;-1397705215715 -48 266206308;35162414527183 -52 266206307;-45489048213 -45 26\
    6206211;1121912764535 -48 266204269;-5950013253649 -51 266204268;-761699387167 -50 266204265;-\
    878957115721 -51 266204264;-4625951040431 -49 266204260;2825109978977 -49 266204259;5147140131\
    139 -51 266204232;-1192849285007 -49 266204163;5727419828787 -49 266140684;5172720606565 -51 2\
    66140680;-102535946839 -51 266140675;-1346844562353 -51 266140673;44752601097205 -52 266140672"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 306 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (306 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (306 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (306 : Fin 339)) 4503599627370496 true 306 33 (by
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
    expand_routedSlice 306 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 306 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows306Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows307Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 307 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "8723675062817 -50 5769;6876160\
    948401 -51 5770;-6276384413049 -51 5771;-4267158750979 -51 5773;3840022560041 -50 5772;7976933\
    3217 -47 5773;1547381229385 -49 5775;-635391117077 -51 5774;-1583871608841 -49 5775;-200309494\
    6849 -49 5760;304043293655 -46 5777;-11566515559129 -51 5776;8011687445495 -51 5777;-217063884\
    5131 -49 5779;-3394413604307 -50 5778;-3072064196947 -49 5779;4177627420477 -50 5780;626540008\
    3563 -51 5782;-3358495235457 -51 5781;198117318169 -51 5782;2178008996837 -51 5783;-7875766795\
    115 -51 5785;-4954995744219 -49 5784;742407039925 -48 5785;-502005928867 -48 5786;575002991964\
    3 -51 5788;10002756386299 -51 5787;1176277587201 -51 5788;-63655816499 -47 5789;1438946681607 \
    -50 5791;1310807831307 -50 5790;1025151336537 -47 5791"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "9640157373903 -50 5791;131080\
    7831307 -50 5790;-63655816499 -47 5789;1731576876711 -49 5788;10002756386299 -51 5787;-5020059\
    28867 -48 5786;-1936510475715 -51 5785;-4954995744219 -49 5784;2178008996837 -51 5783;16158793\
    50433 -49 5782;-3358495235457 -51 5781;4177627420477 -50 5780;-2621351521039 -48 5779;-3394413\
    604307 -50 5778;17741072842455 -51 5777;-11566515559129 -51 5776;-570162179 -43 5775;-63539111\
    7077 -51 5774;-2990849419507 -51 5773;3840022560041 -50 5772;-6276384413049 -51 5771;687616094\
    8401 -51 5770;8723675062817 -50 5769;-2003094946849 -49 5760"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1731576876711 -49 266337389;1000275638629\
    9 -51 266337388;9640157373903 -50 266337385;1310807831307 -50 266337384;-1936510475715 -51 266\
    337380;-4954995744219 -49 266337379;-63655816499 -47 266337320;2178008996837 -51 266337315;-50\
    2005928867 -48 266337283;-2621351521039 -48 266336365;-3394413604307 -50 266336364;16158793504\
    33 -49 266336361;-3358495235457 -51 266336360;17741072842455 -51 266336356;-11566515559129 -5\
    1 266336355;4177627420477 -50 266336296;-2003094946849 -49 266336291;-2990849419507 -51 266206\
    320;3840022560041 -50 266206319;13030330368413 -50 266206313;2997245232959 -49 266206312;-6365\
    5816499 -47 266206310;2469825236343 -50 266206308;-1186316425621 -50 266206307;-2028605711787 \
    -49 266206211;1615879350433 -49 266204269;-3358495235457 -51 266204268;-2621351521039 -48 2662\
    04265;-3394413604307 -50 266204264;17741072842455 -51 266204260;-11566515559129 -51 266204259;\
    4177627420477 -50 266204232;-2003094946849 -49 266204163;-3136810937331 -51 266140684;70446540\
    03005 -51 266140680;-6276384413049 -51 266140675;6876160948401 -51 266140673;8723675062817 -5\
    0 266140672"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 307 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (307 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (307 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (307 : Fin 339)) 4503599627370496 true 307 32 (by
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
    expand_routedSlice 307 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 307 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows307Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0153



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows306Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows307Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "9906582495931 -50 266337389;780675126794\
    9 -50 266337388;13616463281769 -50 266337385;595264417059 -48 266337384;-5885653819541 -50 266\
    337380;-24615076261887 -51 266337379;5512940013447 -51 266337320;4972623017165 -51 266337315;-\
    9619424590057 -51 266337283;-11247105471323 -50 266336365;-7667784324335 -51 266336364;3859704\
    879503 -49 266336361;-4654254244553 -50 266336360;-762731319269 -51 266336356;-266075643221 -5\
    1 266336355;13502394972093 -51 266336296;-199746514491 -45 266336291;5784553302793 -51 2662063\
    20;2131917725741 -49 266206319;7629300828803 -48 266206313;752041299343 -46 266206312;55129400\
    13447 -51 266206310;-3120995626517 -50 266206308;30417148824699 -52 266206307;-2756430483195 -\
    49 266206211;3859704879503 -49 266204269;-4654254244553 -50 266204268;-11247105471323 -50 2662\
    04265;-7667784324335 -51 266204264;-762731319269 -51 266204260;-266075643221 -51 266204259;135\
    02394972093 -51 266204232;-199746514491 -45 266204163;19772868377817 -51 266140684;61086873047\
    85 -50 266140680;-398682522493 -47 266140675;21598892133 -43 266140673;79647301348473 -52 2661\
    40672"

theorem rowsMatch : ReplayPlan326337.merge 76 50371909150609548946090
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows306Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows307Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows306Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows307Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows306Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows307Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows306Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows307Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows306Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows307Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0153
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0076



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0152.source ++
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0153.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "9906582495931 -50 266337389;780675126\
    7949 -50 266337388;13616463281769 -50 266337385;595264417059 -48 266337384;-5885653819541 \
    -50 266337380;-24615076261887 -51 266337379;-3231366719521 -49 266337324;19418362427877 -5\
    1 266337320;-347339032421 -48 266337318;171053786311 -45 266337315;1164781072271 -50 26633\
    7313;-9619424590057 -51 266337283;-886052992273 -47 266337281;-11247105471323 -50 26633636\
    5;-7667784324335 -51 266336364;3859704879503 -49 266336361;-4654254244553 -50 266336360;-7\
    62731319269 -51 266336356;-266075643221 -51 266336355;6108478506841 -51 266336296;-6724554\
    037093 -50 266336291;-185830934821 -46 266336290;5810115150527 -51 266336289;633641584303 \
    -48 266206480;1820992607243 -48 266206479;6163902574073 -50 266206415;1899320488225 -48 26\
    6206320;7632027912699 -51 266206319;7629300828803 -48 266206313;752041299343 -46 266206312\
    \x3b5512940013447 -51 266206310;-3120995626517 -50 266206308;30417148824699 -52 266206307;\
    -234128177089 -51 266206287;1481778497241 -49 266206280;-9780112202823 -51 266206275;10394\
    514115283 -50 266206274;-14689489699737 -50 266206223;6952711207215 -50 266206220;-3231366\
    719521 -49 266206216;-347339032421 -48 266206214;-5050902626041 -51 266206211;520986235409\
    9 -51 266206210;-886052992273 -47 266206209;1164781072271 -50 266206208;29962429933653 -5\
    1 266204560;733449649159 -47 266204559;1903809854681 -48 266204272;3208022143661 -51 26620\
    4271;23461994735091 -50 266204269;-3660590718679 -50 266204268;-11247105471323 -50 2662042\
    65;-7667784324335 -51 266204264;-762731319269 -51 266204260;-266075643221 -51 266204259;-2\
    3364205764385 -51 266204236;13502394972093 -51 266204232;-8680056057217 -50 266204172;-672\
    4554037093 -50 266204163;-185830934821 -46 266204162;5810115150527 -51 266204160;299002202\
    77017 -51 266203247;14479143277431 -51 266202224;13672297867679 -51 266202223;-26642459767\
    7 -45 266202127;25699982366781 -51 266140684;11983246432481 -51 266140680;-16159032562711 \
    -51 266140675;10739178740147 -51 266140673;121225357809605 -52 266140672;-33330401413567 -\
    51 134148271;45192908771101 -51 134148202;14943216530205 -51 134148197;15742584976085 -50 \
    134148170;496831762937 -49 134148165;29900220277017 -51 67039365"

theorem rowsMatch : ReplayPlan326337.merge 91 928290468740286800226997414188300385158485
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0152.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0153.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0152.checked.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0153.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0152.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0153.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0152.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0153.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0152.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0153.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0076
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows308Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 308 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "23369442422353 -52 5769;-20404\
    1277019 -50 5771;2653064829387 -49 5773;3899058581565 -51 5773;-2631339566581 -51 5772;4160250\
    80087 -49 5775;-4693870946647 -50 5775;-1764582501513 -49 5774;1289798955903 -51 5760;36233674\
    4431 -51 5777;1624159350621 -49 5777;2352537189035 -51 5776;21755993643 -45 5779;-362956076082\
    7 -51 5779;-13419439528927 -51 5778;3301009233353 -51 5780;464958198471 -48 5782;-494374550468\
    5 -51 5782;2923504494767 -51 5781;1054835666639 -49 5783;-15104187537015 -51 5785;10446541203 \
    -43 5785;7239699046635 -51 5784;-20506805731 -45 5786;3647718831479 -51 5788;844878980591 -48 \
    5788;-1910321529843 -51 5787;-2927948672111 -51 5789;-5346201430765 -51 5791;-2532551842097 -4\
    9 5791;2711547725703 -49 5790"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-15476408799153 -51 5791;2711\
    547725703 -49 5790;-2927948672111 -51 5789;10406750676207 -51 5788;-1910321529843 -51 5787;-20\
    506805731 -45 5786;-12429872989047 -51 5785;7239699046635 -51 5784;1054835666639 -49 5783;-122\
    4079916917 -51 5782;2923504494767 -51 5781;3301009233353 -51 5780;-2237177167675 -51 5779;-134\
    19439528927 -51 5778;6858974146915 -51 5777;2352537189035 -51 5776;-3861820786473 -50 5775;-17\
    64582501513 -49 5774;14511317899113 -51 5773;-2631339566581 -51 5772;-204041277019 -50 5771;23\
    369442422353 -52 5769;1289798955903 -51 5760"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "10406750676207 -51 266337389;-19103215298\
    43 -51 266337388;-15476408799153 -51 266337385;2711547725703 -49 266337384;-12429872989047 -5\
    1 266337380;7239699046635 -51 266337379;-2927948672111 -51 266337320;1054835666639 -49 2663373\
    15;-20506805731 -45 266337283;-2237177167675 -51 266336365;-13419439528927 -51 266336364;-1224\
    079916917 -51 266336361;2923504494767 -51 266336360;6858974146915 -51 266336356;2352537189035 \
    -51 266336355;3301009233353 -51 266336296;1289798955903 -51 266336291;14511317899113 -51 26620\
    6320;-2631339566581 -51 266206319;-3198324923973 -49 266206313;1877539366917 -51 266206312;-29\
    27948672111 -51 266206310;-12429872989047 -51 266206308;37848840515623 -52 266206307;124941227\
    2867 -50 266206211;-1224079916917 -51 266204269;2923504494767 -51 266204268;-2237177167675 -5\
    1 266204265;-13419439528927 -51 266204264;6858974146915 -51 266204260;2352537189035 -51 266204\
    259;3301009233353 -51 266204232;1289798955903 -51 266204163;6787676326167 -51 266140684;-96896\
    69572633 -51 266140680;-204041277019 -50 266140675;23369442422353 -52 266140672"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 308 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (308 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (308 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (308 : Fin 339)) 4503599627370496 true 308 31 (by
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
    expand_routedSlice 308 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 308 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows308Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows309Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 309 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "13013365755717 -51 5792;378267\
    931277 -47 5793;1512246246711 -51 5793;-2078214138023 -50 5793;5796998936193 -51 5794;-1180837\
    543541 -50 5794;2859684117229 -51 5794;-4958321715389 -51 5761;-11138859453475 -51 5795;-46073\
    42140041 -51 5795;-6177098417241 -51 5795;9379372793185 -51 5780;-1096822015369 -50 5780;46975\
    04266753 -50 5780;-4356309346109 -51 5796;-1677023738817 -51 5797;699523954473 -49 5797;117513\
    0838957 -51 5797;6890053769 -44 5798;9286055507919 -51 5799;5185661329817 -50 5799;-4245739656\
    415 -51 5799;7383930806155 -50 5800;-1045657100119 -48 5801;-5328131599571 -50 5801;-361805363\
    2383 -51 5801;-346450443299 -51 5802;1740060759419 -51 5803;-5338407963235 -50 5803;3635475347\
    17 -48 5803"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-6028374889315 -51 5803;-3464\
    50443299 -51 5802;-22639573632477 -51 5801;7383930806155 -50 5800;7705819255569 -50 5799;68900\
    53769 -44 5798;143512682377 -47 5797;-4356309346109 -51 5796;-21923300010757 -51 5795;15737519\
    91585 -49 5794;3408104871097 -51 5793;13013365755717 -51 5792;16580737295953 -51 5780;-4958321\
    715389 -51 5761"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-22639573632477 -51 266337327;-6028374889\
    315 -51 266337320;-346450443299 -51 266337319;7705819255569 -50 266337315;6890053769 -44 26633\
    7314;7383930806155 -50 266337281;18876940213985 -51 266336296;-4356309346109 -51 266336295;-21\
    923300010757 -51 266336291;-4958321715389 -51 266336290;-447936695653 -45 266206280;-346450443\
    299 -51 266206278;7705819255569 -50 266206275;3408104871097 -51 266206223;1573751991585 -49 26\
    6206220;7824894247371 -50 266206210;13013365755717 -51 266206209;143512682377 -47 266204236;16\
    580737295953 -51 266204232;-4356309346109 -51 266204230;-21923300010757 -51 266204227;-4958321\
    715389 -51 266204162;9703112837437 -51 266140684;13013365755717 -51 266140673"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 309 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (309 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (309 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (309 : Fin 339)) 4503599627370496 true 309 30 (by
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
    expand_routedSlice 309 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 309 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows309Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0154



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows308Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows309Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "10406750676207 -51 266337389;-19103215298\
    43 -51 266337388;-15476408799153 -51 266337385;2711547725703 -49 266337384;-12429872989047 -5\
    1 266337380;7239699046635 -51 266337379;-22639573632477 -51 266337327;-4478161780713 -50 26633\
    7320;-346450443299 -51 266337319;9815490588847 -50 266337315;6890053769 -44 266337314;-2050680\
    5731 -45 266337283;7383930806155 -50 266337281;-2237177167675 -51 266336365;-13419439528927 -5\
    1 266336364;-1224079916917 -51 266336361;2923504494767 -51 266336360;6858974146915 -51 2663363\
    56;2352537189035 -51 266336355;11088974723669 -50 266336296;-4356309346109 -51 266336295;-1031\
    6750527427 -50 266336291;-4958321715389 -51 266336290;14511317899113 -51 266206320;-2631339566\
    581 -51 266206319;-3198324923973 -49 266206313;1877539366917 -51 266206312;-2927948672111 -51 \
    266206310;-12429872989047 -51 266206308;37848840515623 -52 266206307;-447936695653 -45 2662062\
    80;-346450443299 -51 266206278;7705819255569 -50 266206275;3408104871097 -51 266206223;1573751\
    991585 -49 266206220;1249412272867 -50 266206211;7824894247371 -50 266206210;13013365755717 -5\
    1 266206209;-1224079916917 -51 266204269;2923504494767 -51 266204268;-2237177167675 -51 266204\
    265;-13419439528927 -51 266204264;6858974146915 -51 266204260;2352537189035 -51 266204259;1435\
    12682377 -47 266204236;9940873264653 -50 266204232;-4356309346109 -51 266204230;-2192330001075\
    7 -51 266204227;1289798955903 -51 266204163;-4958321715389 -51 266204162;4122697290901 -49 266\
    140684;-9689669572633 -51 266140680;-204041277019 -50 266140675;13013365755717 -51 266140673;2\
    3369442422353 -52 266140672"

theorem rowsMatch : ReplayPlan326337.merge 61 84009396454999276235729818718208
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows308Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows309Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows308Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows309Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows308Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows309Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows308Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows309Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows308Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows309Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0154
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows310Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 310 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "39455578348989 -52 5804;116949\
    21641595 -51 5805;9018418645595 -51 5805;-341415494141 -49 5806;-1752037447319 -51 5807;651489\
    533563 -50 5807;-202058619915 -49 5759;-6233850438549 -51 5808;37322708597 -45 5809;-670574298\
    9205 -51 5809;23191440552093 -51 5776;-2077017230865 -51 5777;-2631677045987 -51 5777;-4207202\
    523167 -50 5795;-2173344451511 -49 5810;2101231293191 -50 5811;14767655057139 -51 5811;2459895\
    810157 -50 5812;-1304012414711 -51 5813;280489535995 -49 5814;4145068071783 -50 5814;-47050260\
    07823 -51 5815;695902660011 -47 5816;-1732490210195 -48 5817;3475569823803 -51 5817;-337746886\
    3085 -51 5818;-2225497896713 -51 5819;-11133714619085 -51 5820;438854960861 -48 5820"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-7622874932197 -51 5820;-2225\
    497896713 -51 5819;-3377468863085 -51 5818;-10384351857757 -51 5817;695902660011 -47 5816;-470\
    5026007823 -51 5815;4706047143773 -50 5814;-1304012414711 -51 5813;2459895810157 -50 5812;1897\
    0117643521 -51 5811;-2173344451511 -49 5810;-4317089638997 -51 5809;-6233850438549 -51 5808;-4\
    49058380193 -51 5807;-341415494141 -49 5806;10356670143595 -50 5805;39455578348989 -52 5804;-4\
    207202523167 -50 5795;-1177173569213 -49 5777;23191440552093 -51 5776;-202058619915 -49 5759"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-10384351857757 -51 266337677;69590266001\
    1 -47 266337676;1789219355349 -51 266337389;-6893574827 -42 266337388;1542322757229 -51 266337\
    324;-4705026007823 -51 266337292;3663257001131 -49 266336365;-14927228244593 -51 266336364;-11\
    77173569213 -49 266336356;23191440552093 -51 266336355;-4611319762997 -50 266336291;1035667014\
    3595 -50 266206704;39455578348989 -52 266206703;-449058380193 -51 266206480;-341415494141 -49 \
    266206479;-7622874932197 -51 266206477;-2225497896713 -51 266206476;-10384351857757 -51 266206\
    473;695902660011 -47 266206472;-3377468863085 -51 266206408;4706047143773 -50 266206313;-13040\
    12414711 -51 266206312;-4705026007823 -51 266206220;2459895810157 -50 266206216;1897011764352\
    1 -51 266204272;-2173344451511 -49 266204271;-4317089638997 -51 266204265;-6233850438549 -51 2\
    66204264;-1177173569213 -49 266204260;23191440552093 -51 266204259;-4207202523167 -50 26620422\
    7;-202058619915 -49 266204163;-449058380193 -51 266140941;9673839155313 -50 266140937;39455578\
    348989 -52 266140936"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 310 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (310 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (310 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (310 : Fin 339)) 4503599627370496 true 310 29 (by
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
    expand_routedSlice 310 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 310 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows310Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows311Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 311 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "37287662023829 -52 5804;107587\
    38325287 -51 5805;-2208402902349 -50 5807;9498035583599 -51 5806;1074927644041 -50 5807;-79017\
    4346681 -48 5759;11369538127259 -51 5809;-2350892602019 -49 5808;63148558127 -49 5809;10655385\
    20875 -48 5777;-86519073997 -51 5776;-6256415475115 -51 5777;292149033205 -47 5795;66622059116\
    79 -51 5811;4121701208789 -50 5810;4656092551445 -50 5811;-1019502596255 -48 5812;271472510277\
    7 -49 5814;-613823109761 -47 5813;-2325518140773 -51 5814;-6202676399427 -50 5815;576661367517\
    9 -51 5817;-12076029327377 -51 5816;-722982994189 -47 5817;-3425352024077 -51 5818;81826516736\
    5 -50 5820;2345441028171 -49 5819;849631739893 -47 5820"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "7615319086509 -50 5820;234544\
    1028171 -49 5819;-3425352024077 -51 5818;-5801114231845 -51 5817;-12076029327377 -51 5816;-620\
    2676399427 -50 5815;8533382270335 -51 5814;-613823109761 -47 5813;-1019502596255 -48 5812;1597\
    4391014569 -51 5811;4121701208789 -50 5810;11622132359767 -51 5809;-2350892602019 -49 5808;-28\
    3368814577 -48 5807;9498035583599 -51 5806;10758738325287 -51 5805;37287662023829 -52 5804;292\
    149033205 -47 5795;2267892691885 -51 5777;-86519073997 -51 5776;-790174346681 -48 5759"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-5801114231845 -51 266337677;-12076029327\
    377 -51 266337676;23764020443353 -51 266337389;-109851410873 -49 266337388;-11581372794117 -5\
    1 266337324;-6202676399427 -50 266337292;107798919431 -43 266336365;-580083995249 -50 26633636\
    4;2267892691885 -51 266336356;-86519073997 -51 266336355;-205876280271 -48 266336291;107587383\
    25287 -51 266206704;37287662023829 -52 266206703;-283368814577 -48 266206480;9498035583599 -5\
    1 266206479;7615319086509 -50 266206477;2345441028171 -49 266206476;-5801114231845 -51 2662064\
    73;-12076029327377 -51 266206472;-3425352024077 -51 266206408;8533382270335 -51 266206313;-613\
    823109761 -47 266206312;-6202676399427 -50 266206220;-1019502596255 -48 266206216;159743910145\
    69 -51 266204272;4121701208789 -50 266204271;11622132359767 -51 266204265;-2350892602019 -49 2\
    66204264;2267892691885 -51 266204260;-86519073997 -51 266204259;292149033205 -47 266204227;-79\
    0174346681 -48 266204163;-283368814577 -48 266140941;10128386954443 -50 266140937;372876620238\
    29 -52 266140936"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 311 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (311 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (311 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (311 : Fin 339)) 4503599627370496 true 311 28 (by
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
    expand_routedSlice 311 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 311 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows311Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0155



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows310Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows311Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-8092733044801 -50 266337677;-94158676720\
    1 -51 266337676;12776619899351 -50 266337389;-992228988729 -49 266337388;-1254881254611 -48 26\
    6337324;-17110378806677 -51 266337292;10562387844715 -49 266336365;-16087396235091 -51 2663363\
    64;-2440801584967 -51 266336356;1444057592381 -47 266336355;-5434824884081 -50 266336291;31472\
    078612477 -51 266206704;38371620186409 -51 266206703;-2716008896809 -51 266206480;813237360703\
    5 -51 266206479;7607763240821 -51 266206477;7156266215971 -51 266206476;-8092733044801 -50 266\
    206473;-941586767201 -51 266206472;-3401410443581 -50 266206408;17945476557881 -51 266206313;-\
    11125182170887 -51 266206312;-17110378806677 -51 266206220;-1618114574863 -50 266206216;174722\
    54329045 -50 266204272;-224987694233 -50 266204271;3652521360385 -50 266204265;-1563742084662\
    5 -51 266204264;-2440801584967 -51 266204260;1444057592381 -47 266204259;-1870010257527 -50 26\
    6204227;-1782407313277 -49 266204163;-2716008896809 -51 266140941;4950556527439 -48 266140937;\
    38371620186409 -51 266140936"

theorem rowsMatch : ReplayPlan326337.merge 70 787061080478274202282
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows310Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows311Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows310Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows311Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows310Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows311Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows310Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows311Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows310Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows311Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0155
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0077



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0154.source ++
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0155.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-8092733044801 -50 266337677;-94158676720\
    1 -51 266337676;35959990474909 -51 266337389;-5879237484759 -51 266337388;-15476408799153 -51 \
    266337385;2711547725703 -49 266337384;-12429872989047 -51 266337380;7239699046635 -51 26633737\
    9;-22639573632477 -51 266337327;-1254881254611 -48 266337324;-4478161780713 -50 266337320;-346\
    450443299 -51 266337319;9815490588847 -50 266337315;6890053769 -44 266337314;-17110378806677 -\
    51 266337292;-20506805731 -45 266337283;7383930806155 -50 266337281;40012374211185 -51 2663363\
    65;-14753417882009 -50 266336364;-1224079916917 -51 266336361;2923504494767 -51 266336360;1104\
    543140487 -49 266336356;25457458667131 -51 266336355;11088974723669 -50 266336296;-43563093461\
    09 -51 266336295;-3937893852877 -48 266336291;-4958321715389 -51 266336290;31472078612477 -51 \
    266206704;38371620186409 -51 266206703;-2716008896809 -51 266206480;8132373607035 -51 26620647\
    9;7607763240821 -51 266206477;7156266215971 -51 266206476;-8092733044801 -50 266206473;-941586\
    767201 -51 266206472;-3401410443581 -50 266206408;14511317899113 -51 266206320;-2631339566581 \
    -51 266206319;5152176861989 -51 266206313;-4623821401985 -50 266206312;-2927948672111 -51 2662\
    06310;-12429872989047 -51 266206308;37848840515623 -52 266206307;-447936695653 -45 266206280;-\
    346450443299 -51 266206278;7705819255569 -50 266206275;3408104871097 -51 266206223;-1081537084\
    0337 -51 266206220;-1618114574863 -50 266206216;1249412272867 -50 266206211;7824894247371 -50 \
    266206210;13013365755717 -51 266206209;17472254329045 -50 266204272;-224987694233 -50 26620427\
    1;-1224079916917 -51 266204269;2923504494767 -51 266204268;5067865553095 -51 266204265;-567516\
    80421 -42 266204264;1104543140487 -49 266204260;25457458667131 -51 266204259;143512682377 -47 \
    266204236;9940873264653 -50 266204232;-4356309346109 -51 266204230;-25663320525811 -51 2662042\
    27;-5839830297205 -51 266204163;-4958321715389 -51 266204162;-2716008896809 -51 266140941;4950\
    556527439 -48 266140937;38371620186409 -51 266140936;4122697290901 -49 266140684;-968966957263\
    3 -51 266140680;-204041277019 -50 266140675;13013365755717 -51 266140673;23369442422353 -52 26\
    6140672"

theorem rowsMatch : ReplayPlan326337.merge 90 115186463994734511822231659137408704970917
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0154.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0155.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0154.checked.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0155.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0154.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0155.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0154.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0155.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0154.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0155.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0077
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge02Part0038



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0076.source ++
    EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0077.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-8092733044801 -50 266337677;-9415867\
    67201 -51 266337676;55773155466771 -51 266337389;9734265051139 -51 266337388;1175651776438\
    5 -51 266337385;3902076559821 -49 266337384;-24201180628129 -51 266337380;-4343844303813 -\
    49 266337379;-22639573632477 -51 266337327;-5741129228743 -49 266337324;10462038866451 -5\
    1 266337320;-346450443299 -51 266337319;-347339032421 -48 266337318;15289211750799 -50 266\
    337315;6890053769 -44 266337314;1164781072271 -50 266337313;-17110378806677 -51 266337292;\
    -10931860156841 -51 266337283;295506867971 -50 266337281;17518163268539 -51 266336365;-371\
    74620088353 -51 266336364;14214739601095 -51 266336361;-6385003994339 -51 266336360;365544\
    1242679 -51 266336356;12595691511955 -50 266336355;28286427954179 -51 266336296;-435630934\
    6109 -51 266336295;-22476129448601 -50 266336291;-10904911629661 -51 266336290;58101151505\
    27 -51 266336289;31472078612477 -51 266206704;38371620186409 -51 266206703;2353123777615 -\
    51 266206480;22700314464979 -51 266206479;7607763240821 -51 266206477;7156266215971 -51 26\
    6206476;-8092733044801 -50 266206473;-941586767201 -51 266206472;6163902574073 -50 2662064\
    15;-3401410443581 -50 266206408;29705881804913 -51 266206320;2500344173059 -50 266206319;6\
    6186583492413 -51 266206313;7408839387503 -50 266206312;323123917667 -48 266206310;-186718\
    64242081 -51 266206308;34132994670161 -51 266206307;-234128177089 -51 266206287;-568520863\
    3207 -49 266206280;-346450443299 -51 266206278;5631526308315 -51 266206275;10394514115283 \
    -50 266206274;-25970874528377 -51 266206223;3090051574093 -51 266206220;-8080848013905 -5\
    0 266206216;-347339032421 -48 266206214;-2552078080307 -51 266206211;20859650848841 -51 26\
    6206210;-1163482120651 -51 266206209;1164781072271 -50 266206208;29962429933653 -51 266204\
    560;733449649159 -47 266204559;25087493747769 -50 266204272;2758046755195 -51 266204271;45\
    699909553265 -51 266204269;-4397676942591 -51 266204268;-17426345389551 -51 266204265;-367\
    24644699887 -51 266204264;3655441242679 -51 266204260;12595691511955 -50 266204259;-210680\
    02846353 -51 266204236;33384141501399 -51 266204232;-4356309346109 -51 266204230;-25663320\
    525811 -51 266204227;-8680056057217 -50 266204172;-19288938371391 -51 266204163;-109049116\
    29661 -51 266204162;5810115150527 -51 266204160;29900220277017 -51 266203247;1447914327743\
    1 -51 266202224;13672297867679 -51 266202223;-266424597677 -45 266202127;-2716008896809 -5\
    1 266140941;4950556527439 -48 266140937;38371620186409 -51 266140936;42190771530385 -51 26\
    6140684;286697107481 -48 266140680;-16567115116749 -51 266140675;2969068061983 -48 2661406\
    73;72297400115979 -51 266140672;-33330401413567 -51 134148271;45192908771101 -51 134148202\
    \x3b14943216530205 -51 134148197;15742584976085 -50 134148170;496831762937 -49 134148165;2\
    9900220277017 -51 67039365"

theorem rowsMatch : ReplayPlan326337.merge 150
    (certificateNumeral% "1021157054408498995119025813840197581910132632209435301")
    EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0076.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0077.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0076.checked.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0077.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0076.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0077.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0076.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0077.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0076.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0077.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge02Part0038
end
end

section
section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows312Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 312 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "29674345398817 -52 5804;-10320\
    990404289 -51 5807;4146872386705 -51 5807;-777774394849 -50 5806;-5540628307955 -51 5759;43101\
    48198637 -50 5809;-5053478996261 -50 5809;3259194050933 -50 5808;8361148451687 -51 5777;147101\
    6146899 -51 5777;-3953694106005 -51 5776;2932824471875 -51 5795;-511676333091 -49 5811;1274965\
    777465 -49 5811;-2601730917899 -51 5810;1130809358823 -50 5812;2694660131685 -51 5814;-8871096\
    813343 -51 5814;-9823617975173 -51 5813;-4059377803899 -50 5815;6815660399439 -51 5817;-462431\
    0490013 -51 5817;-400113552117 -51 5816;-16872267072009 -51 5818;26186853093 -49 5820;60844134\
    97267 -51 5820;-3538486028859 -51 5819"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "6189160909639 -51 5820;-35384\
    86028859 -51 5819;-16872267072009 -51 5818;1095674954713 -50 5817;-400113552117 -51 5816;-4059\
    377803899 -50 5815;-3088218340829 -50 5814;-9823617975173 -51 5813;1130809358823 -50 5812;3816\
    44722187 -48 5811;-2601730917899 -51 5810;-92916349703 -47 5809;3259194050933 -50 5808;-385882\
    376099 -47 5807;-777774394849 -50 5806;29674345398817 -52 5804;2932824471875 -51 5795;49160822\
    99293 -50 5777;-3953694106005 -51 5776;-5540628307955 -51 5759"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1095674954713 -50 266337677;-40011355211\
    7 -51 266337676;12724227981 -51 266337389;-208782875063 -45 266337388;-14610648354363 -51 2663\
    37324;-4059377803899 -50 266337292;195812022781 -48 266336365;3916657183967 -51 266336364;4916\
    082299293 -50 266336356;-3953694106005 -51 266336355;-162987739755 -47 266336291;2967434539881\
    7 -52 266206703;-385882376099 -47 266206480;-777774394849 -50 266206479;6189160909639 -51 2662\
    06477;-3538486028859 -51 266206476;1095674954713 -50 266206473;-400113552117 -51 266206472;-16\
    872267072009 -51 266206408;-3088218340829 -50 266206313;-9823617975173 -51 266206312;-40593778\
    03899 -50 266206220;1130809358823 -50 266206216;381644722187 -48 266204272;-2601730917899 -51 \
    266204271;-92916349703 -47 266204265;3259194050933 -50 266204264;4916082299293 -50 266204260;-\
    3953694106005 -51 266204259;2932824471875 -51 266204227;-5540628307955 -51 266204163;-38588237\
    6099 -47 266140941;-777774394849 -50 266140937;29674345398817 -52 266140936"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 312 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (312 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (312 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (312 : Fin 339)) 4503599627370496 true 312 27 (by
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

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows312Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows313Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 313 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "42503962713981 -52 5821;124278\
    667401 -45 5822;106034770947 -46 5822;4888346689685 -51 5762;8434331791067 -51 5810;5054191019\
    217 -51 5811;-13718180276081 -51 5811;-337802840589 -51 5781;1868436442833 -50 5782;-135002893\
    6459 -50 5782;7431576464195 -51 5797;-5238218030501 -51 5823;-29718123879 -42 5824;14611309485\
    5 -46 5824;6720454018995 -51 5825;-4413102886465 -51 5826;-224638160159 -48 5827;480610854548\
    1 -50 5827;751065879411 -51 5828;353960870465 -49 5829;12071859560365 -51 5830;9065366436379 -\
    51 5830;-6422799353689 -51 5831;10090334495783 -51 5832;-810077247395 -51 5833;2734531844933 -\
    50 5833"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "4658986442471 -51 5833;100903\
    34495783 -51 5832;-6422799353689 -51 5831;2642153249593 -48 5830;353960870465 -49 5829;7510658\
    79411 -51 5828;3907555904845 -50 5827;-4413102886465 -51 5826;6720454018995 -51 5825;-32937688\
    7209 -46 5824;-5238218030501 -51 5823;354592105749 -46 5822;42503962713981 -52 5821;-270749664\
    277 -46 5811;8434331791067 -51 5810;7431576464195 -51 5797;259203753187 -49 5782;-33780284058\
    9 -51 5781;4888346689685 -51 5762"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2642153249593 -48 266337680;353960870465 \
    -49 266337679;12474098252161 -51 266337389;2838615804659 -50 266337388;148827332653 -50 266337\
    327;751065879411 -51 266337292;-300063275743 -45 266336365;1598056880283 -50 266336364;2592037\
    53187 -49 266336361;-337802840589 -51 266336360;1539990394235 -48 266336296;25796212439215 -5\
    1 266206480;11506177977643 -51 266206479;354592105749 -46 266206477;42503962713981 -52 2662064\
    76;-6422799353689 -51 266206415;3907555904845 -50 266206320;-4413102886465 -51 266206319;37357\
    59949203 -50 266206223;-329376887209 -46 266204560;-5238218030501 -51 266204559;-270749664277 \
    -46 266204272;8434331791067 -51 266204271;259203753187 -49 266204269;-337802840589 -51 2662042\
    68;7431576464195 -51 266204236;4888346689685 -51 266204172;354592105749 -46 266140941;42503962\
    713981 -52 266140937"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 313 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (313 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (313 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (313 : Fin 339)) 4503599627370496 true 313 26 (by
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
    expand_routedSlice 313 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 313 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows313Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0156



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows312Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows313Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2642153249593 -48 266337680;353960870465 \
    -49 266337679;1095674954713 -50 266337677;-400113552117 -51 266337676;6243411240071 -50 266337\
    389;-3842436197357 -50 266337388;148827332653 -50 266337327;-14610648354363 -51 266337324;-736\
    7689728387 -51 266337292;-2204694183163 -48 266336365;7112770944533 -51 266336364;25920375318\
    7 -49 266336361;-337802840589 -51 266336360;4916082299293 -50 266336356;-3953694106005 -51 266\
    336355;1539990394235 -48 266336296;-162987739755 -47 266336291;29674345398817 -52 266206703;19\
    622094421631 -51 266206480;9950629187945 -51 266206479;17536108293607 -51 266206477;3542699065\
    6263 -52 266206476;1095674954713 -50 266206473;-400113552117 -51 266206472;-6422799353689 -51 \
    266206415;-16872267072009 -51 266206408;3907555904845 -50 266206320;-4413102886465 -51 2662063\
    19;-3088218340829 -50 266206313;-9823617975173 -51 266206312;3735759949203 -50 266206223;-4059\
    377803899 -50 266206220;1130809358823 -50 266206216;-329376887209 -46 266204560;-523821803050\
    1 -51 266204559;-701353934921 -48 266204272;364537554573 -47 266204271;259203753187 -49 266204\
    269;-337802840589 -51 266204268;-92916349703 -47 266204265;3259194050933 -50 266204264;4916082\
    299293 -50 266204260;-3953694106005 -51 266204259;7431576464195 -51 266204236;2932824471875 -5\
    1 266204227;4888346689685 -51 266204172;-5540628307955 -51 266204163;323301835399 -47 26614094\
    1;39392865134585 -52 266140937;29674345398817 -52 266140936"

theorem rowsMatch : ReplayPlan326337.merge 63 199385824200758039228277463557
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows312Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows313Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows312Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows313Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows312Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows313Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows312Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows313Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows312Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows313Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0156
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows314Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 314 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "43985508422281 -52 5821;435197\
    5512091 -50 5822;198695301141 -47 5762;5573169527615 -51 5811;-1219128742339 -51 5810;-1599718\
    263563 -50 5811;3634963607019 -51 5782;497739005111 -48 5781;324567049569 -47 5782;-1604798705\
    525 -50 5797;3945319306273 -51 5824;-290955862583 -49 5823;3800013159837 -50 5824;-35780612358\
    39 -51 5825;5148941809497 -50 5827;-5544512815301 -51 5826;1540990106819 -51 5827;46607559793 \
    -45 5828;13543374641147 -51 5830;-55416366265 -45 5829;383164626623 -48 5830;-2341875148921 -5\
    0 5831;13229539420381 -51 5833;2074281448829 -51 5832;-4066142297859 -50 5833"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "5097254824663 -51 5833;207428\
    1448829 -51 5832;-2341875148921 -50 5831;16608691654131 -51 5830;-55416366265 -45 5829;4660755\
    9793 -45 5828;11838873725813 -51 5827;-5544512815301 -51 5826;-3578061235839 -51 5825;11545345\
    625947 -51 5824;-290955862583 -49 5823;4351975512091 -50 5822;43985508422281 -52 5821;23737330\
    00489 -51 5811;-1219128742339 -51 5810;-1604798705525 -50 5797;8828036400123 -51 5782;49773900\
    5111 -48 5781;198695301141 -47 5762"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "16608691654131 -51 266337680;-5541636626\
    5 -45 266337679;4234032137619 -49 266337389;-433778920809 -48 266337388;-8261811533681 -51 266\
    337327;46607559793 -45 266337292;3479769656609 -49 266336365;-2382952192671 -51 266336364;8828\
    036400123 -51 266336361;497739005111 -48 266336360;-15236296397 -50 266336296;10852973239397 -\
    50 266206480;-1472365992131 -51 266206479;4351975512091 -50 266206477;43985508422281 -52 26620\
    6476;-2341875148921 -50 266206415;11838873725813 -51 266206320;-5544512815301 -51 266206319;-5\
    95177409087 -51 266206223;11545345625947 -51 266204560;-290955862583 -49 266204559;23737330004\
    89 -51 266204272;-1219128742339 -51 266204271;8828036400123 -51 266204269;497739005111 -48 266\
    204268;-1604798705525 -50 266204236;198695301141 -47 266204172;4351975512091 -50 266140941;439\
    85508422281 -52 266140937"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 314 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (314 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (314 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (314 : Fin 339)) 4503599627370496 true 314 25 (by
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
    expand_routedSlice 314 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 314 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows314Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows315Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 315 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "2959078856103 -49 5821;-847145\
    9691 -46 5762;-1135541868417 -50 5811;-898883771025 -51 5811;-10940948462745 -51 5810;18866157\
    17931 -49 5782;-2722871419223 -51 5782;15098481866931 -51 5781;-2764722594237 -50 5797;-976264\
    66387 -48 5824;-1672300088293 -51 5824;1443763819639 -51 5823;1192916527137 -51 5825;-37110928\
    44991 -51 5827;-4682608841491 -51 5827;-3345449924295 -50 5826;777344145371 -50 5828;-50617289\
    91529 -51 5830;5015714641167 -51 5830;565423268375 -50 5829;6736522406115 -51 5831;-5157941819\
    503 -51 5833;-5869303816429 -51 5833;5445275197499 -51 5832"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-2756811408983 -49 5833;54452\
    75197499 -51 5832;6736522406115 -51 5831;-23007175181 -50 5830;565423268375 -50 5829;777344145\
    371 -50 5828;-4196850843241 -50 5827;-3345449924295 -50 5826;1192916527137 -51 5825;-245331181\
    9389 -51 5824;1443763819639 -51 5823;2959078856103 -49 5821;-3169967507859 -51 5811;-109409484\
    62745 -51 5810;-2764722594237 -50 5797;4823591452501 -51 5782;15098481866931 -51 5781;-8471459\
    691 -46 5762"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-23007175181 -50 266337680;565423268375 -\
    50 266337679;-9710473661207 -50 266337389;-1245624651091 -51 266337388;1982359733313 -49 26633\
    7327;777344145371 -50 266337292;-351454957953 -47 266336365;-4748592321553 -50 266336364;48235\
    91452501 -51 266336361;15098481866931 -51 266336360;-2900265949293 -50 266336296;-553662999314\
    7 -50 266206480;6576121734249 -51 266206479;2959078856103 -49 266206476;6736522406115 -51 2662\
    06415;-4196850843241 -50 266206320;-3345449924295 -50 266206319;2747604817879 -51 266206223;-2\
    453311819389 -51 266204560;1443763819639 -51 266204559;-3169967507859 -51 266204272;-109409484\
    62745 -51 266204271;4823591452501 -51 266204269;15098481866931 -51 266204268;-2764722594237 -5\
    0 266204236;-8471459691 -46 266204172;2959078856103 -49 266140937"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 315 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (315 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (315 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (315 : Fin 339)) 4503599627370496 true 315 24 (by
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

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows315Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0157



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows314Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows315Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "16562677303769 -51 266337680;-1207900\
    452105 -50 266337679;-1242409385969 -50 266337389;-4715856017563 -51 266337388;-3323726004\
    29 -51 266337327;2268786058747 -50 266337292;2073949824797 -49 266336365;-11880136835777 -\
    51 266336364;853226740789 -47 266336361;19080393907819 -51 266336360;-1457751122845 -49 26\
    6336296;2658171623125 -49 266206480;2551877871059 -50 266206479;4351975512091 -50 26620647\
    7;67658139271105 -52 266206476;2052772108273 -51 266206415;3445172039331 -51 266206320;-12\
    235412663891 -51 266206319;269053426099 -48 266206223;4546016903279 -50 266204560;27994036\
    9307 -51 266204559;-398117253685 -50 266204272;-3040019301271 -49 266204271;853226740789 -\
    47 266204269;19080393907819 -51 266204268;-2184760649881 -49 266204236;181752381759 -47 26\
    6204172;4351975512091 -50 266140941;67658139271105 -52 266140937"

theorem rowsMatch : ReplayPlan326337.merge 56 156124786947959466
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows314Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows315Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows314Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows315Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows314Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows315Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows314Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows315Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows314Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows315Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0157
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0078



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0156.source ++
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0157.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "37699903300513 -51 266337680;-49997871117\
    5 -50 266337679;1095674954713 -50 266337677;-400113552117 -51 266337676;2500500927051 -49 2663\
    37389;-12400728412277 -51 266337388;-34717935123 -51 266337327;-14610648354363 -51 266337324;-\
    2830117610893 -51 266337292;-2335438541529 -49 266336365;-1191841472811 -49 266336364;36721107\
    16343 -49 266336361;9371295533615 -50 266336360;4916082299293 -50 266336356;-3953694106005 -5\
    1 266336355;1622229665625 -49 266336296;-162987739755 -47 266336291;29674345398817 -52 2662067\
    03;30254780914131 -51 266206480;15054384930063 -51 266206479;26240059317789 -51 266206477;1288\
    5641240921 -49 266206476;1095674954713 -50 266206473;-400113552117 -51 266206472;-54625340567\
    7 -48 266206415;-16872267072009 -51 266206408;11260283849021 -51 266206320;-4162128887589 -49 \
    266206319;-3088218340829 -50 266206313;-9823617975173 -51 266206312;4811973653599 -50 26620622\
    3;-4059377803899 -50 266206220;1130809358823 -50 266206216;-724013292065 -50 266204560;-247913\
    8830597 -50 266204559;-3203532993369 -50 266204272;-1581869082979 -49 266204271;3672110716343 \
    -49 266204269;9371295533615 -50 266204268;-92916349703 -47 266204265;3259194050933 -50 2662042\
    64;4916082299293 -50 266204260;-3953694106005 -51 266204259;-1307466135329 -51 266204236;29328\
    24471875 -51 266204227;7796384797829 -51 266204172;-5540628307955 -51 266204163;6938390195283 \
    -50 266140941;53525502202845 -51 266140937;29674345398817 -52 266140936"

theorem rowsMatch : ReplayPlan326337.merge 79 200701230309939015616268216842
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0156.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0157.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0156.checked.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0157.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0156.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0157.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0156.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0157.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0156.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0157.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0078
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows316Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 316 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "26280865015283 -52 5753;-96436\
    0949453 -50 5756;12869773123497 -50 5756;2079564023251 -51 5756;2626506841705 -51 5754;1276920\
    96885 -46 5754;-1504159134183 -51 5754;-1941428359109 -49 5755;9269871088931 -51 5757;-5432124\
    462595 -51 5757;3430721464349 -50 5757;-1142426514523 -51 5763;530511232747 -49 5766;396047828\
    4129 -51 5766;3110449255117 -51 5766;-6129494392481 -51 5767;-3486452264161 -50 5764;-83083709\
    5225 -51 5764;-362349354973 -46 5764;84197351161 -47 5765;3686561429175 -50 5768;121357354647\
    3 -51 5768;-4183307766291 -50 5768"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "220080872241 -51 5768;-612949\
    4392481 -51 5767;4596486235117 -50 5766;84197351161 -47 5765;-19398920982683 -51 5764;-1142426\
    514523 -51 5763;5349594777517 -50 5757;25890388371339 -51 5756;-1941428359109 -49 5755;2604247\
    403921 -50 5754;26280865015283 -52 5753"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "4596486235117 -50 266337324;220080872241 \
    -51 266337320;-6129494392481 -51 266337318;-19398920982683 -51 266337315;-1142426514523 -51 26\
    6337313;84197351161 -47 266337281;25890388371339 -51 266206287;5349594777517 -50 266206280;260\
    4247403921 -50 266206275;26280865015283 -52 266206274;220080872241 -51 266206220;459648623511\
    7 -50 266206216;-6129494392481 -51 266206214;-19398920982683 -51 266206211;-1941428359109 -49 \
    266206210;84197351161 -47 266206209;-1142426514523 -51 266206208;5349594777517 -50 266140684;2\
    5890388371339 -51 266140680;2604247403921 -50 266140675;-1941428359109 -49 266140673;262808650\
    15283 -52 266140672"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 316 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (316 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (316 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (316 : Fin 339)) 4503599627370496 true 316 23 (by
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
    expand_routedSlice 316 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 316 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows316Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows317Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 317 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "3865720805465 -49 5804;-259109\
    853829 -48 5805;7548837862975 -51 5805;-9705948210525 -51 5772;1042514727367 -50 5773;-6255009\
    311247 -51 5773;17587002464287 -51 5793;3596114721093 -50 5806;-5190081031011 -51 5807;-129970\
    24277765 -51 5807;-31681045221 -43 5812;64507866587 -46 5816;-7628647584743 -50 5817;590285994\
    35 -47 5817;-14874193400395 -51 5818;7200708439731 -51 5813;2684051306215 -49 5814;17645467102\
    9 -51 5814;-3004685901449 -49 5815;1990420462161 -49 5819;2660978600817 -49 5820;766435511628\
    7 -51 5820"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "18308269519555 -51 5820;19904\
    20462161 -49 5819;-14874193400395 -51 5818;-7156418789263 -50 5817;64507866587 -46 5816;-30046\
    85901449 -49 5815;10912659895889 -51 5814;7200708439731 -51 5813;-31681045221 -43 5812;-227338\
    8163597 -48 5807;3596114721093 -50 5806;5475959032343 -51 5805;3865720805465 -49 5804;17587002\
    464287 -51 5793;-4169979856513 -51 5773;-9705948210525 -51 5772"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-7156418789263 -50 266337677;64507866587 \
    -46 266337676;7305232353861 -49 266337389;15162390288375 -51 266337388;-22984540976971 -51 266\
    337324;-3004685901449 -49 266337292;5475959032343 -51 266206704;3865720805465 -49 266206703;-2\
    273388163597 -48 266206480;3596114721093 -50 266206479;18308269519555 -51 266206477;1990420462\
    161 -49 266206476;-7156418789263 -50 266206473;64507866587 -46 266206472;-14874193400395 -51 2\
    66206408;-4169979856513 -51 266206320;-9705948210525 -51 266206319;10912659895889 -51 26620631\
    3;7200708439731 -51 266206312;17587002464287 -51 266206223;-3004685901449 -49 266206220;-31681\
    045221 -43 266206216;-2273388163597 -48 266140941;12668188474529 -51 266140937;3865720805465 -\
    49 266140936;6708511303887 -50 266140684;-9705948210525 -51 266140680"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 317 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (317 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (317 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (317 : Fin 339)) 4503599627370496 true 317 22 (by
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
    expand_routedSlice 317 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 317 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows317Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0158



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows316Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows317Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-7156418789263 -50 266337677;64507866587 \
    -46 266337676;7305232353861 -49 266337389;15162390288375 -51 266337388;-13791568506737 -51 266\
    337324;220080872241 -51 266337320;-6129494392481 -51 266337318;-19398920982683 -51 266337315;-\
    1142426514523 -51 266337313;-3004685901449 -49 266337292;84197351161 -47 266337281;54759590323\
    43 -51 266206704;3865720805465 -49 266206703;-2273388163597 -48 266206480;3596114721093 -50 26\
    6206479;18308269519555 -51 266206477;1990420462161 -49 266206476;-7156418789263 -50 266206473;\
    64507866587 -46 266206472;-14874193400395 -51 266206408;-4169979856513 -51 266206320;-97059482\
    10525 -51 266206319;10912659895889 -51 266206313;7200708439731 -51 266206312;25890388371339 -5\
    1 266206287;5349594777517 -50 266206280;2604247403921 -50 266206275;26280865015283 -52 2662062\
    74;17587002464287 -51 266206223;-11798662733555 -51 266206220;541312446829 -50 266206216;-6129\
    494392481 -51 266206214;-19398920982683 -51 266206211;-1941428359109 -49 266206210;8419735116\
    1 -47 266206209;-1142426514523 -51 266206208;-2273388163597 -48 266140941;12668188474529 -51 2\
    66140937;3865720805465 -49 266140936;3014526520351 -48 266140684;8092220080407 -50 266140680;2\
    604247403921 -50 266140675;-1941428359109 -49 266140673;26280865015283 -52 266140672"

theorem rowsMatch : ReplayPlan326337.merge 49 3121487199632016032399957
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows316Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows317Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows316Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows317Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows316Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows317Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows316Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows317Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows316Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows317Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0158
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows318Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 318 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "59362749493891 -52 5804;434691\
    589389 -48 5805;7383147827597 -51 5773;13152145711991 -51 5772;6408462827459 -51 5773;-9425559\
    66065 -48 5793;6943436073053 -51 5807;-7549505503051 -51 5806;-1083231431553 -50 5807;92173097\
    2371 -50 5812;-1235663684787 -50 5817;11333265905233 -51 5816;9871402447767 -51 5817;-76778983\
    86145 -50 5818;-3114471932045 -51 5814;-644335969823 -51 5813;-16806659447829 -51 5814;-444097\
    7205123 -51 5815;10086755260739 -51 5820;4453033145531 -51 5819;-2142270784007 -51 5820"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "1986121119183 -49 5820;445303\
    3145531 -51 5819;-7677898386145 -50 5818;7400075078193 -51 5817;11333265905233 -51 5816;-44409\
    77205123 -51 5815;-9960565689937 -50 5814;-644335969823 -51 5813;921730972371 -50 5812;4776973\
    209947 -51 5807;-7549505503051 -51 5806;434691589389 -48 5805;59362749493891 -52 5804;-9425559\
    66065 -48 5793;861975665941 -47 5773;13152145711991 -51 5772"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "7400075078193 -51 266337677;1133326590523\
    3 -51 266337676;-5988323451571 -50 266337389;952174293927 -49 266337388;-3378083706887 -49 266\
    337324;-4440977205123 -51 266337292;434691589389 -48 266206704;59362749493891 -52 266206703;47\
    76973209947 -51 266206480;-7549505503051 -51 266206479;1986121119183 -49 266206477;44530331455\
    31 -51 266206476;7400075078193 -51 266206473;11333265905233 -51 266206472;-7677898386145 -50 2\
    66206408;861975665941 -47 266206320;13152145711991 -51 266206319;-9960565689937 -50 266206313;\
    -644335969823 -51 266206312;-942555966065 -48 266206223;-4440977205123 -51 266206220;921730972\
    371 -50 266206216;4776973209947 -51 266140941;-4071972787939 -51 266140937;59362749493891 -52 \
    266140936;781395365817 -48 266140684;13152145711991 -51 266140680"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 318 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (318 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (318 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (318 : Fin 339)) 4503599627370496 true 318 21 (by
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

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows318Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows319Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 319 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "36667352269587 -52 5804;-99723\
    45630841 -51 5773;-3533600965753 -51 5773;-506583974317 -50 5772;3893348967207 -50 5793;822635\
    365453 -48 5807;2280718154207 -50 5807;-8341299663087 -50 5806;-1479893204523 -49 5812;7112796\
    94425 -49 5817;3436340607417 -51 5817;3059519223223 -51 5816;-4429107551853 -49 5818;318915120\
    9653 -51 5814;413879767373 -50 5814;-3049850242077 -51 5813;-15209667296971 -51 5815;-31278487\
    11623 -51 5820;6933668478441 -51 5820;-2327337122135 -50 5819"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "1902909883409 -50 5820;-23273\
    37122135 -50 5819;-4429107551853 -49 5818;6281459385117 -51 5817;3059519223223 -51 5816;-15209\
    667296971 -51 5815;4016910744399 -51 5814;-3049850242077 -51 5813;-1479893204523 -49 5812;5571\
    259616019 -50 5807;-8341299663087 -50 5806;36667352269587 -52 5804;3893348967207 -50 5793;-675\
    2973298297 -50 5773;-506583974317 -50 5772"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "6281459385117 -51 266337677;305951922322\
    3 -51 266337676;7822730511217 -51 266337389;-7704524486347 -51 266337388;-738625094547 -46 266\
    337324;-15209667296971 -51 266337292;36667352269587 -52 266206703;5571259616019 -50 266206480;\
    -8341299663087 -50 266206479;1902909883409 -50 266206477;-2327337122135 -50 266206476;62814593\
    85117 -51 266206473;3059519223223 -51 266206472;-4429107551853 -49 266206408;-6752973298297 -5\
    0 266206320;-506583974317 -50 266206319;4016910744399 -51 266206313;-3049850242077 -51 2662063\
    12;3893348967207 -50 266206223;-15209667296971 -51 266206220;-1479893204523 -49 266206216;5571\
    259616019 -50 266140941;-8341299663087 -50 266140937;36667352269587 -52 266140936;-14298121655\
    45 -49 266140684;-506583974317 -50 266140680"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 319 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (319 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (319 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (319 : Fin 339)) 4503599627370496 true 319 20 (by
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
    expand_routedSlice 319 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 319 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows319Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0159



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows318Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows319Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "6840767231655 -50 266337677;179909814105\
    7 -48 266337676;-4153916391925 -51 266337389;-3895827310639 -51 266337388;-9287084463263 -49 2\
    66337324;-9825322251047 -50 266337292;434691589389 -48 266206704;48015050881739 -51 266206703;\
    15919492441985 -51 266206480;-24232104829225 -51 266206479;5875152121775 -50 266206477;-201641\
    098739 -51 266206476;6840767231655 -50 266206473;1799098141057 -48 266206472;-16536113489851 -\
    50 266206408;142832029231 -50 266206320;12138977763357 -51 266206319;-15904220635475 -51 26620\
    6313;-923546552975 -49 266206312;123125102947 -50 266206223;-9825322251047 -50 266206220;-2038\
    055436675 -50 266206216;15919492441985 -51 266140941;-20754572114113 -51 266140937;48015050881\
    739 -51 266140936;132978566089 -49 266140684;12138977763357 -51 266140680"

theorem rowsMatch : ReplayPlan326337.merge 53 12009599006313130
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows318Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows319Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows318Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows319Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows318Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows319Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows318Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows319Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows318Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows319Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0159
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0079



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0158.source ++
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0159.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-39456444701 -47 266337677;2057129607\
    405 -48 266337676;25067013023519 -51 266337389;1408320372217 -48 266337388;-5093990635978\
    9 -51 266337324;220080872241 -51 266337320;-6129494392481 -51 266337318;-19398920982683 -5\
    1 266337315;-1142426514523 -51 266337313;-15834694053945 -50 266337292;84197351161 -47 266\
    337281;8953491747455 -51 266206704;63477934103599 -51 266206703;-2267612866791 -51 2662064\
    80;-17039875387039 -51 266206479;30058573763105 -51 266206477;7760040749905 -51 266206476;\
    -39456444701 -47 266206473;2057129607405 -48 266206472;-47946420380097 -51 266206408;-3884\
    315798051 -51 266206320;38016086763 -45 266206319;-2495780369793 -50 266206313;35065222278\
    31 -51 266206312;25890388371339 -51 266206287;5349594777517 -50 266206280;2604247403921 -5\
    0 266206275;26280865015283 -52 266206274;17833252670181 -51 266206223;-31449307235649 -51 \
    266206220;-748371494923 -49 266206216;-6129494392481 -51 266206214;-19398920982683 -51 266\
    206211;-1941428359109 -49 266206210;84197351161 -47 266206209;-1142426514523 -51 266206208\
    \x3b-2267612866791 -51 266140941;-252699488737 -46 266140937;63477934103599 -51 266140936;\
    6162031606791 -49 266140684;28323417924171 -51 266140680;2604247403921 -50 266140675;-1941\
    428359109 -49 266140673;26280865015283 -52 266140672"

theorem rowsMatch : ReplayPlan326337.merge 71 3220656967923697610916522
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0158.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0159.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0158.checked.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0159.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0158.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0159.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0158.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0159.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0158.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0159.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0079
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge02Part0039



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0078.source ++
    EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0079.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "37699903300513 -51 266337680;-4999787\
    11175 -50 266337679;780023397105 -50 266337677;16056923307123 -51 266337676;3506901673172\
    3 -51 266337389;-1134165434541 -51 266337388;-34717935123 -51 266337327;-8193819339269 -4\
    8 266337324;220080872241 -51 266337320;-6129494392481 -51 266337318;-19398920982683 -51 26\
    6337315;-1142426514523 -51 266337313;-34499505718783 -51 266337292;84197351161 -47 2663372\
    81;-2335438541529 -49 266336365;-1191841472811 -49 266336364;3672110716343 -49 266336361;9\
    371295533615 -50 266336360;4916082299293 -50 266336356;-3953694106005 -51 266336355;162222\
    9665625 -49 266336296;-162987739755 -47 266336291;8953491747455 -51 266206704;156630213606\
    015 -52 266206703;6996792011835 -49 266206480;-124093153561 -47 266206479;28149316540447 -\
    50 266206477;59302605713589 -51 266206476;780023397105 -50 266206473;16056923307123 -51 26\
    6206472;-546253405677 -48 266206415;-32409343726053 -50 266206408;3687984025485 -50 266206\
    320;-3553871499381 -49 266206319;-2791999355311 -49 266206313;-3158547873671 -50 266206312\
    \x3b25890388371339 -51 266206287;5349594777517 -50 266206280;2604247403921 -50 266206275;2\
    6280865015283 -52 266206274;27457199977379 -51 266206223;-39568062843447 -51 266206220;-36\
    5933631023 -50 266206216;-6129494392481 -51 266206214;-19398920982683 -51 266206211;-19414\
    28359109 -49 266206210;84197351161 -47 266206209;-1142426514523 -51 266206208;-72401329206\
    5 -50 266204560;-2479138830597 -50 266204559;-3203532993369 -50 266204272;-1581869082979 -\
    49 266204271;3672110716343 -49 266204269;9371295533615 -50 266204268;-92916349703 -47 2662\
    04265;3259194050933 -50 266204264;4916082299293 -50 266204260;-3953694106005 -51 266204259\
    \x3b-1307466135329 -51 266204236;2932824471875 -51 266204227;7796384797829 -51 266204172;-\
    5540628307955 -51 266204163;11609167523775 -51 266140941;45439118563261 -51 266140937;1566\
    30213606015 -52 266140936;6162031606791 -49 266140684;28323417924171 -51 266140680;2604247\
    403921 -50 266140675;-1941428359109 -49 266140673;26280865015283 -52 266140672"

theorem rowsMatch : ReplayPlan326337.merge 94 893241213193898243110141319546039274144
    EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0078.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0079.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0078.checked.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0079.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0078.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0079.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0078.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0079.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0078.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0079.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge02Part0039
end
end
end

/- ENReplay.Coefficients.Block334UpperMerge02Part0040 -/
section
section
section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows320Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 320 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "29985151446613 -52 5769;-23060\
    48307 -42 5770;-1105168061037 -51 5770;-7603484452991 -50 5771;-1307658160927 -51 5774;5751582\
    710875 -51 5775;3068721247801 -50 5775;-362994603371 -49 5783;590093265261 -49 5787;7514179619\
    253 -51 5788;-619854473363 -50 5788;705974832589 -49 5789;2838108590261 -50 5784;-44517068570\
    3 -46 5785;-2809508414161 -50 5785;-4617073172365 -50 5786;6984186161937 -51 5790;-3325047226\
    5 -50 5791;1414276603715 -51 5791"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "1347775659185 -51 5791;698418\
    6161937 -51 5790;705974832589 -49 5789;6274470672527 -51 5788;590093265261 -49 5787;-461707317\
    2365 -50 5786;-9932239385409 -50 5785;2838108590261 -50 5784;-362994603371 -49 5783;1188902520\
    6477 -51 5775;-1307658160927 -51 5774;-7603484452991 -50 5771;-2285864794221 -51 5770;29985151\
    446613 -52 5769"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "6274470672527 -51 266337389;590093265261 \
    -49 266337388;1347775659185 -51 266337385;6984186161937 -51 266337384;-9932239385409 -50 26633\
    7380;2838108590261 -50 266337379;705974832589 -49 266337320;-362994603371 -49 266337315;-46170\
    73172365 -50 266337283;19511271538189 -51 266206313;4018450531027 -50 266206312;705974832589 -\
    49 266206310;-22150343565039 -51 266206308;41337585807657 -52 266206307;-6473273416049 -49 266\
    206211;11889025206477 -51 266140684;-1307658160927 -51 266140680;-7603484452991 -50 266140675;\
    -2285864794221 -51 266140673;29985151446613 -52 266140672"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 320 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (320 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (320 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (320 : Fin 339)) 4503599627370496 true 320 19 (by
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
    expand_routedSlice 320 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 320 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows320Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows321Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 321 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "15260899884077 -52 5769;397355\
    8932247 -51 5770;587305356591 -49 5771;-1364196321461 -50 5775;-240485283645 -49 5774;-1373308\
    75303 -51 5775;2515140591565 -49 5783;830508943851 -50 5788;1622116645117 -51 5787;-1270159121\
    959 -51 5788;-11155357635361 -51 5789;-191614710041 -48 5785;-6992262346451 -51 5784;-22322061\
    44941 -51 5785;-741783246313 -51 5786;6735795077241 -51 5791;3011240475235 -50 5790;-187099801\
    197 -47 5791"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "3742198258089 -51 5791;301124\
    0475235 -50 5790;-11155357635361 -51 5789;390858765743 -51 5788;1622116645117 -51 5787;-741783\
    246313 -51 5786;-3765123825269 -51 5785;-6992262346451 -51 5784;2515140591565 -49 5783;-286572\
    3518225 -51 5775;-240485283645 -49 5774;587305356591 -49 5771;3973558932247 -51 5770;152608998\
    84077 -52 5769"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "390858765743 -51 266337389;1622116645117 \
    -51 266337388;3742198258089 -51 266337385;3011240475235 -50 266337384;-3765123825269 -51 26633\
    7380;-6992262346451 -51 266337379;-11155357635361 -51 266337320;2515140591565 -49 266337315;-7\
    41783246313 -51 266337283;1267333505607 -51 266206313;6682656461007 -51 266206312;-11155357635\
    361 -51 266206310;104217553489 -50 266206308;1276375191175 -52 266206307;11668000546311 -51 26\
    6206211;-2865723518225 -51 266140684;-240485283645 -49 266140680;587305356591 -49 266140675;39\
    73558932247 -51 266140673;15260899884077 -52 266140672"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 321 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (321 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (321 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (321 : Fin 339)) 4503599627370496 true 321 18 (by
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

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows321Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0160



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows320Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows321Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "3332664719135 -50 266337389;398248970\
    6161 -51 266337388;2544986958637 -50 266337385;13006667112407 -51 266337384;-2362960259608\
    7 -51 266337380;-1316045165929 -51 266337379;-8331458305005 -51 266337320;1076072994097 -4\
    8 266337315;-9975929591043 -51 266337283;5194651260949 -49 266206313;14719557523061 -51 26\
    6206312;-8331458305005 -51 266206310;-21941908458061 -51 266206308;2663372562427 -48 26620\
    6307;-14225093117885 -51 266206211;2255825422063 -49 266140684;-2269599295507 -51 26614068\
    0;-6428873739809 -50 266140675;843847069013 -50 266140673;22623025665345 -51 266140672"

theorem rowsMatch : ReplayPlan326337.merge 40 733007751850
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows320Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows321Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows320Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows321Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows320Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows321Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows320Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows321Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows320Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows321Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0160
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows322Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 322 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "34188800733437 -52 5769;-19906\
    2969077 -48 5771;-11137911717395 -51 5775;2908746091053 -51 5775;-6238209523509 -51 5774;68873\
    13769319 -51 5783;1178467743831 -49 5788;452154383337 -48 5788;-3004472210207 -50 5787;-203336\
    0386309 -50 5789;-3210507251827 -49 5785;-921048352271 -48 5785;2959605912761 -50 5784;2295366\
    574775 -49 5786;-7148223072735 -51 5791;-666616953529 -48 5791;-4472703393895 -51 5790"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-12481158700967 -51 5791;-447\
    2703393895 -51 5790;-2033360386309 -50 5789;2082776510505 -49 5788;-3004472210207 -50 5787;229\
    5366574775 -49 5786;-5052603956369 -49 5785;2959605912761 -50 5784;6887313769319 -51 5783;-411\
    4582813171 -50 5775;-6238209523509 -51 5774;-199062969077 -48 5771;34188800733437 -52 5769"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2082776510505 -49 266337389;-30044722\
    10207 -50 266337388;-12481158700967 -51 266337385;-4472703393895 -51 266337384;-5052603956\
    369 -49 266337380;2959605912761 -50 266337379;-2033360386309 -50 266337320;6887313769319 -\
    51 266337315;2295366574775 -49 266337283;-12379218285289 -51 266206313;-8359928668909 -50 \
    266206312;-2033360386309 -50 266206310;-5052603956369 -49 266206308;46027224384481 -52 266\
    206307;14476276315803 -51 266206211;-4114582813171 -50 266140684;-6238209523509 -51 266140\
    680;-199062969077 -48 266140675;34188800733437 -52 266140672"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 322 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (322 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (322 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (322 : Fin 339)) 4503599627370496 true 322 17 (by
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

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows322Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows323Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 323 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "24935536837751 -52 5792;-31037\
    8890817 -46 5794;-11358411831319 -51 5794;-16013997640587 -51 5794;1389458536841 -50 5798;1333\
    496344735 -51 5801;-6915424265215 -51 5801;-1750135113153 -51 5801;-5955003936437 -51 5802;485\
    1011382759 -51 5799;6602409305447 -50 5799;457600832379 -50 5799;-6223808314107 -50 5800;-2743\
    970778127 -51 5803;4899686249663 -51 5803;2924088244343 -51 5803"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "5079803715879 -51 5803;-59550\
    03936437 -51 5802;-7332063033633 -51 5801;-6223808314107 -50 5800;18971031658411 -51 5799;1389\
    458536841 -50 5798;-18652266989025 -50 5794;24935536837751 -52 5792"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-7332063033633 -51 266337327;50798037\
    15879 -51 266337320;-5955003936437 -51 266337319;18971031658411 -51 266337315;138945853684\
    1 -50 266337314;-6223808314107 -50 266337281;-1126129658877 -50 266206280;-5955003936437 -\
    51 266206278;18971031658411 -51 266206275;-18652266989025 -50 266206220;-2417174888633 -4\
    9 266206210;24935536837751 -52 266206209;-18652266989025 -50 266140684;24935536837751 -52 \
    266140673"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 323 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (323 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (323 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (323 : Fin 339)) 4503599627370496 true 323 16 (by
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

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows323Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0161



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows322Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows323Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2082776510505 -49 266337389;-30044722\
    10207 -50 266337388;-12481158700967 -51 266337385;-4472703393895 -51 266337384;-5052603956\
    369 -49 266337380;2959605912761 -50 266337379;-7332063033633 -51 266337327;1013082943261 -\
    51 266337320;-5955003936437 -51 266337319;12929172713865 -50 266337315;1389458536841 -50 2\
    66337314;2295366574775 -49 266337283;-6223808314107 -50 266337281;-12379218285289 -51 2662\
    06313;-8359928668909 -50 266206312;-2033360386309 -50 266206310;-5052603956369 -49 2662063\
    08;46027224384481 -52 266206307;-1126129658877 -50 266206280;-5955003936437 -51 266206278;\
    18971031658411 -51 266206275;-18652266989025 -50 266206220;14476276315803 -51 266206211;-2\
    417174888633 -49 266206210;24935536837751 -52 266206209;-5691712450549 -48 266140684;-6238\
    209523509 -51 266140680;-199062969077 -48 266140675;24935536837751 -52 266140673;341888007\
    33437 -52 266140672"

theorem rowsMatch : ReplayPlan326337.merge 33 74667078746476544
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows322Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows323Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows322Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows323Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows322Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows323Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows322Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows323Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows322Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows323Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0161
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0080



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0160.source ++
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0161.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "7498217740145 -50 266337389;-202645471425\
    3 -51 266337388;-7391184783693 -51 266337385;533372732407 -47 266337384;-43840018421563 -51 26\
    6337380;4603166659593 -51 266337379;-7332063033633 -51 266337327;-457398460109 -47 266337320;-\
    5955003936437 -51 266337319;17233464690253 -50 266337315;1389458536841 -50 266337314;-79446329\
    1943 -51 266337283;-6223808314107 -50 266337281;8399386758507 -51 266206313;-2000299814757 -5\
    1 266206312;-12398179077623 -51 266206310;-42152324283537 -51 266206308;88641185383313 -52 266\
    206307;-1126129658877 -50 266206280;-5955003936437 -51 266206278;18971031658411 -51 266206275;\
    -18652266989025 -50 266206220;125591598959 -50 266206211;-2417174888633 -49 266206210;24935536\
    837751 -52 266206209;-9127599479035 -49 266140684;-1063476102377 -48 266140680;-7225125616117 \
    -50 266140675;28310925113803 -52 266140673;79434852064127 -52 266140672"

theorem rowsMatch : ReplayPlan326337.merge 50 768256651510258346
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0160.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0161.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0160.checked.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0161.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0160.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0161.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0160.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0161.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0160.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0161.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0080
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows324Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 324 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "22023724798711 -51 5821;914479\
    82495 -45 5822;952452171659 -51 5822;-7995631603067 -50 5825;225860067769 -51 5829;-2187182132\
    723 -49 5830;2119860985955 -50 5830;901164707673 -49 5831;-881345738511 -49 5826;-589712922359\
    3 -51 5827;-8747322762899 -50 5827;492422085603 -49 5828;1532897979983 -48 5832;-215878908308\
    5 -50 5833;11157250423523 -51 5833"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "6839672257353 -51 5833;153289\
    7979983 -48 5832;901164707673 -49 5831;-2254503279491 -50 5830;225860067769 -51 5829;492422085\
    603 -49 5828;-23391774749391 -51 5827;-881345738511 -49 5826;-7995631603067 -50 5825;680512305\
    1339 -51 5822;22023724798711 -51 5821"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-2254503279491 -50 266337680;22586006776\
    9 -51 266337679;-8276051246019 -50 266337389;2184450221455 -49 266337388;-6193302187721 -50 26\
    6337327;492422085603 -49 266337292;2330665698371 -51 266206480;12489043907633 -51 266206479;68\
    05123051339 -51 266206477;22023724798711 -51 266206476;901164707673 -49 266206415;-23391774749\
    391 -51 266206320;-881345738511 -49 266206319;-7010787431861 -50 266206223;6805123051339 -51 2\
    66140941;22023724798711 -51 266140937"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 324 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (324 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (324 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (324 : Fin 339)) 4503599627370496 true 324 15 (by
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
    expand_routedSlice 324 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 324 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows324Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows325Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 325 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "25482760039399 -52 5821;183174\
    1002843 -49 5822;-5066122565585 -51 5825;-326113366995 -51 5830;268661277355 -47 5829;-1400507\
    145141 -50 5830;-745841880223 -50 5831;-20068653081 -47 5827;-5090198893973 -49 5826;493578366\
    1407 -51 5827;2093787947493 -49 5828;-2072698211167 -50 5833;1639800088973 -50 5832;405917977\
    7 -46 5833"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-2007751334735 -50 5833;16398\
    00088973 -50 5832;-745841880223 -50 5831;-3127127657277 -51 5830;268661277355 -47 5829;2093787\
    947493 -49 5828;4614685212111 -51 5827;-5090198893973 -49 5826;-5066122565585 -51 5825;1831741\
    002843 -49 5822;25482760039399 -52 5821"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-3127127657277 -51 266337680;26866127735\
    5 -47 266337679;599182542641 -51 266337389;-8540597698973 -50 266337388;-6557806326031 -51 266\
    337327;2093787947493 -49 266337292;-7142630326747 -51 266206480;3789090307813 -50 266206479;18\
    31741002843 -49 266206477;25482760039399 -52 266206476;-745841880223 -50 266206415;46146852121\
    11 -51 266206320;-5090198893973 -49 266206319;3309029224387 -51 266206223;1831741002843 -49 26\
    6140941;25482760039399 -52 266140937"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 325 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (325 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (325 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (325 : Fin 339)) 4503599627370496 true 325 14 (by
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
    expand_routedSlice 325 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 325 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows325Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0162



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows324Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows325Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-7636134216259 -51 266337680;452444050544\
    9 -51 266337679;-15952919949397 -51 266337389;-4171697256063 -50 266337388;-18944410701473 -5\
    1 266337327;323276254137 -46 266337292;-601495578547 -48 266206480;20067224523259 -51 26620647\
    9;14132087062711 -51 266206477;69530209636821 -52 266206476;1056487535123 -50 266206415;-73348\
    006005 -43 266206320;-1492886158121 -47 266206319;-10712545639335 -51 266206223;1413208706271\
    1 -51 266140941;69530209636821 -52 266140937"

theorem rowsMatch : ReplayPlan326337.merge 32 2863311530
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows324Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows325Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows324Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows325Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows324Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows325Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows324Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows325Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows324Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows325Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0162
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows326Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 326 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "24076588094489 -51 5821;208356\
    9833335 -51 5825;-1158863861171 -51 5830;-2898279279403 -51 5830;6432357861285 -50 5829;-59937\
    3311739 -48 5831;-88201626903 -49 5827;-7835688392797 -51 5827;7740138707689 -51 5826;12227865\
    777149 -50 5828;-7322618729283 -51 5833;-6030764416097 -51 5833;-28414694599 -51 5832"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-3338345786345 -49 5833;-2841\
    4694599 -51 5832;-599373311739 -48 5831;-2028571570287 -50 5830;6432357861285 -50 5829;1222786\
    5777149 -50 5828;-8188494900409 -51 5827;7740138707689 -51 5826;2083569833335 -51 5825;2407658\
    8094489 -51 5821"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-2028571570287 -50 266337680;643235786128\
    5 -50 266337679;-21541878045789 -51 266337389;3855862006545 -50 266337388;-2711416660577 -51 2\
    66337327;12227865777149 -50 266337292;-8705263142977 -50 266206480;12836301027971 -51 26620647\
    9;24076588094489 -51 266206476;-599373311739 -48 266206415;-8188494900409 -51 266206320;774013\
    8707689 -51 266206319;26539301387633 -51 266206223;24076588094489 -51 266140937"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 326 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (326 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (326 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (326 : Fin 339)) 4503599627370496 true 326 13 (by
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

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows326Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows327Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 327 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "15876757395417 -51 5834;-79958\
    41299011 -50 5835;-1894767990735 -51 5835;-3633011568035 -50 5835;-4190251314089 -50 5836;-108\
    0152545687 -48 5835;169010877561 -48 5835;8469859610899 -51 5835;5797287021063 -51 5836;-51040\
    34145689 -51 5837;-8605181678883 -51 5837;2576881156455 -51 5837"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-11132334668117 -51 5837;-258\
    3215607115 -51 5836;-2996468432367 -48 5835;15876757395417 -51 5834"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-11132334668117 -51 268434444;-2996468432\
    367 -48 268434435;-2583215607115 -51 268434433;15876757395417 -51 268434432;-11132334668117 -5\
    1 266337292;-2996468432367 -48 266337283;-2583215607115 -51 266337281;15876757395417 -51 26633\
    7280"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 327 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (327 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (327 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (327 : Fin 339)) 4503599627370496 true 327 12 (by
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
    expand_routedSlice 327 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 327 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows327Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0163



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows326Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows327Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-11132334668117 -51 268434444;-2996468432\
    367 -48 268434435;-2583215607115 -51 268434433;15876757395417 -51 268434432;-2028571570287 -5\
    0 266337680;6432357861285 -50 266337679;-21541878045789 -51 266337389;3855862006545 -50 266337\
    388;-2711416660577 -51 266337327;13323396886181 -51 266337292;-2996468432367 -48 266337283;-25\
    83215607115 -51 266337281;15876757395417 -51 266337280;-8705263142977 -50 266206480;1283630102\
    7971 -51 266206479;24076588094489 -51 266206476;-599373311739 -48 266206415;-8188494900409 -5\
    1 266206320;7740138707689 -51 266206319;26539301387633 -51 266206223;24076588094489 -51 266140\
    937"

theorem rowsMatch : ReplayPlan326337.merge 22 22544469
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows326Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows327Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows326Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows327Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows326Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows327Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows326Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows327Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows326Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows327Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0163
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0081



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0162.source ++
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0163.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-11132334668117 -51 268434444;-2996468432\
    367 -48 268434435;-2583215607115 -51 268434433;15876757395417 -51 268434432;-11693277356833 -5\
    1 266337680;17389156228019 -51 266337679;-18747398997593 -50 266337389;-157917624759 -49 26633\
    7388;-10827913681025 -50 266337327;23668237018565 -51 266337292;-2996468432367 -48 266337283;-\
    2583215607115 -51 266337281;15876757395417 -51 266337280;-11111245457165 -50 266206480;1645176\
    2775615 -50 266206479;14132087062711 -51 266206477;117683385825799 -52 266206476;-134100571183\
    3 -50 266206415;-26965584437689 -51 266206320;-16146039822247 -51 266206319;7913377874149 -50 \
    266206223;14132087062711 -51 266140941;117683385825799 -52 266140937"

theorem rowsMatch : ReplayPlan326337.merge 37 38114233592405
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0162.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0163.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0162.checked.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0163.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0162.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0163.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0162.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0163.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0162.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0163.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0081
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge02Part0040



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0080.source ++
    EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0081.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-11132334668117 -51 268434444;-2996468432\
    367 -48 268434435;-2583215607115 -51 268434433;15876757395417 -51 268434432;-11693277356833 -5\
    1 266337680;17389156228019 -51 266337679;-1406147657181 -47 266337389;-2658125213289 -51 26633\
    7388;-7391184783693 -51 266337385;533372732407 -47 266337384;-43840018421563 -51 266337380;460\
    3166659593 -51 266337379;-28987890395683 -51 266337327;-457398460109 -47 266337320;-5955003936\
    437 -51 266337319;17233464690253 -50 266337315;1389458536841 -50 266337314;23668237018565 -51 \
    266337292;-24766210750879 -51 266337283;-15030832235329 -51 266337281;15876757395417 -51 26633\
    7280;-11111245457165 -50 266206480;16451762775615 -50 266206479;14132087062711 -51 266206477;1\
    17683385825799 -52 266206476;-1341005711833 -50 266206415;-26965584437689 -51 266206320;-16146\
    039822247 -51 266206319;8399386758507 -51 266206313;-2000299814757 -51 266206312;-123981790776\
    23 -51 266206310;-42152324283537 -51 266206308;88641185383313 -52 266206307;-1126129658877 -5\
    0 266206280;-5955003936437 -51 266206278;18971031658411 -51 266206275;7913377874149 -50 266206\
    223;-18652266989025 -50 266206220;125591598959 -50 266206211;-2417174888633 -49 266206210;2493\
    5536837751 -52 266206209;14132087062711 -51 266140941;117683385825799 -52 266140937;-912759947\
    9035 -49 266140684;-1063476102377 -48 266140680;-7225125616117 -50 266140675;28310925113803 -5\
    2 266140673;79434852064127 -52 266140672"

theorem rowsMatch : ReplayPlan326337.merge 53 24183238782794989056337237
    EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0080.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0081.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0080.checked.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0081.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0080.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0081.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0080.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0081.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0080.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0081.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge02Part0040
end
end

section
section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows328Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 328 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "18722452216383 -51 5838;715121\
    979903 -50 5839;-999600192461 -49 5839;4266836637545 -51 5840;-672351917059 -50 5841;-13007304\
    093595 -51 5842;-4003636544295 -49 5842;-2970113367745 -50 5843;6397444500429 -50 5844;7050507\
    65967 -47 5845;-5857036208089 -50 5845"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-216630080353 -50 5845;639744\
    4500429 -50 5844;-2970113367745 -50 5843;-29021850270775 -51 5842;-672351917059 -50 5841;42668\
    36637545 -51 5840;-1284078405019 -50 5839;18722452216383 -51 5838"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-29455110431481 -51 268434537;28625462916\
    85 -49 268434536;-1284078405019 -50 268434532;18722452216383 -51 268434531;-2970113367745 -50 \
    268434444;4266836637545 -51 268434435;-216630080353 -50 266337389;6397444500429 -50 266337388;\
    -29021850270775 -51 266337385;-672351917059 -50 266337384;-1284078405019 -50 266337380;1872245\
    2216383 -51 266337379;-2970113367745 -50 266337320;4266836637545 -51 266337315"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 328 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (328 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (328 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (328 : Fin 339)) 4503599627370496 true 328 11 (by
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
    expand_routedSlice 328 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 328 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows328Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows329Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 329 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "30672545471669 -52 5838;343549\
    4338271 -51 5839;750634957915 -51 5840;-1189907626505 -50 5842;-492133280787 -47 5841;30912372\
    43851 -51 5842;-622719776579 -48 5843;-2675917088435 -51 5845;2067192070717 -51 5844;-58394257\
    21557 -50 5845"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-14354768531549 -51 5845;2067\
    192070717 -51 5844;-622719776579 -48 5843;711421990841 -51 5842;-492133280787 -47 5841;7506349\
    57915 -51 5840;3435494338271 -51 5839;30672545471669 -52 5838"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-3410836635177 -49 268434537;-58069404218\
    75 -51 268434536;3435494338271 -51 268434532;30672545471669 -52 268434531;-622719776579 -48 26\
    8434444;750634957915 -51 268434435;-14354768531549 -51 266337389;2067192070717 -51 266337388;7\
    11421990841 -51 266337385;-492133280787 -47 266337384;3435494338271 -51 266337380;306725454716\
    69 -52 266337379;-622719776579 -48 266337320;750634957915 -51 266337315"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 329 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (329 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (329 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (329 : Fin 339)) 4503599627370496 true 329 10 (by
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

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows329Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0164



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows328Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows329Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-43098456972189 -51 268434537;5643244\
    744865 -51 268434536;867337528233 -51 268434532;68117449904435 -52 268434531;-546099247406\
    1 -50 268434444;1254367898865 -49 268434435;-14788028692255 -51 266337389;14862081071575 -\
    51 266337388;-14155214139967 -50 266337385;-4609418163355 -50 266337384;867337528233 -51 2\
    66337380;68117449904435 -52 266337379;-5460992474061 -50 266337320;1254367898865 -49 26633\
    7315"

theorem rowsMatch : ReplayPlan326337.merge 28 178956970
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows328Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows329Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows328Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows329Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows328Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows329Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows328Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows329Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows328Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows329Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0164
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows330Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 330 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "29557861217205 -52 5838;-10738\
    775796651 -51 5840;1848021993923 -48 5842;-171833994321 -49 5842;5238841210919 -50 5841;-51706\
    7520447 -51 5843;219959699207 -49 5845;-1316873256327 -51 5845;456506447851 -51 5844"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-437034459499 -51 5845;456506\
    447851 -51 5844;-517067520447 -51 5843;3524209993525 -49 5842;5238841210919 -50 5841;-10738775\
    796651 -51 5840;29557861217205 -52 5838"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "13659805514601 -51 268434537;109341888696\
    89 -51 268434536;29557861217205 -52 268434531;-517067520447 -51 268434444;-10738775796651 -51 \
    268434435;-437034459499 -51 266337389;456506447851 -51 266337388;3524209993525 -49 266337385;5\
    238841210919 -50 266337384;29557861217205 -52 266337379;-517067520447 -51 266337320;-107387757\
    96651 -51 266337315"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 330 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (330 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (330 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (330 : Fin 339)) 4503599627370496 true 330 9 (by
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

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows330Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows331Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 331 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "67421480369031 -52 5846;249297\
    212853 -46 5843;549100593023 -51 5843;-4485535452973 -50 5843;-738479718059 -50 5847;166715522\
    4125 -51 5848;-2787982987807 -48 5848;-3551436712853 -50 5848"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-27739582104037 -51 5848;-738\
    479718059 -50 5847;67421480369031 -52 5846;-444459501627 -51 5843"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-880751300177 -46 268434444;-73847971805\
    9 -50 268434443;67421480369031 -52 268434433;-27739582104037 -51 266337327;-444459501627 -51 2\
    66337320;-738479718059 -50 266337319;67421480369031 -52 266337314"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 331 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (331 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (331 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (331 : Fin 339)) 4503599627370496 true 331 8 (by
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
    expand_routedSlice 331 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 331 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows331Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0165



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows330Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows331Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "13659805514601 -51 268434537;109341888696\
    89 -51 268434536;29557861217205 -52 268434531;-28701109126111 -51 268434444;-738479718059 -50 \
    268434443;-10738775796651 -51 268434435;67421480369031 -52 268434433;-437034459499 -51 2663373\
    89;456506447851 -51 266337388;3524209993525 -49 266337385;5238841210919 -50 266337384;29557861\
    217205 -52 266337379;-27739582104037 -51 266337327;-480763511037 -50 266337320;-738479718059 -\
    50 266337319;-10738775796651 -51 266337315;67421480369031 -52 266337314"

theorem rowsMatch : ReplayPlan326337.merge 19 419434880
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows330Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows331Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows330Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows331Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows330Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows331Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows330Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows331Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows330Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows331Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0165
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0082



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0164.source ++
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0165.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-7359662864397 -49 268434537;828871680727\
    7 -50 268434536;867337528233 -51 268434532;12209413890205 -49 268434531;-39623094074233 -51 26\
    8434444;-738479718059 -50 268434443;-5721304201191 -51 268434435;67421480369031 -52 268434433;\
    -7612531575877 -50 266337389;7659293759713 -50 266337388;-7106794152917 -50 266337385;15735576\
    1891 -48 266337384;867337528233 -51 266337380;12209413890205 -49 266337379;-27739582104037 -5\
    1 266337327;-2970877992549 -49 266337320;-738479718059 -50 266337319;-5721304201191 -51 266337\
    315;67421480369031 -52 266337314"

theorem rowsMatch : ReplayPlan326337.merge 31 41216009866
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0164.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0165.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0164.checked.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0165.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0164.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0165.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0164.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0165.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0164.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0165.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0082
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows332Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 332 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "36060822110001 -52 5838;652943\
    968557 -51 5839;188353051985 -46 5839;-19725806397233 -51 5840;3765533982797 -51 5844;79493850\
    5257 -50 5845;-2316537940441 -50 5845"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-95099964699 -46 5845;3765533\
    982797 -51 5844;-19725806397233 -51 5840;6680241632077 -51 5839;36060822110001 -52 5838"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-95099964699 -46 268434537;3765533982797 \
    -51 268434536;6680241632077 -51 268434532;36060822110001 -52 268434531;-19725806397233 -51 268\
    434435;-95099964699 -46 266337389;3765533982797 -51 266337388;6680241632077 -51 266337380;3606\
    0822110001 -52 266337379;-19725806397233 -51 266337315"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 332 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (332 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (332 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (332 : Fin 339)) 4503599627370496 true 332 7 (by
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
    expand_routedSlice 332 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 332 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows332Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows333Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 333 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "2469764519693 -48 5838;5393836\
    380877 -51 5839;-1143961838571 -50 5840;-7451241676377 -51 5845;-595243074737 -49 5844;2677571\
    809461 -50 5845"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-2096098057455 -51 5845;-5952\
    43074737 -49 5844;-1143961838571 -50 5840;5393836380877 -51 5839;2469764519693 -48 5838"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-2096098057455 -51 268434537;-59524307473\
    7 -49 268434536;5393836380877 -51 268434532;2469764519693 -48 268434531;-1143961838571 -50 268\
    434435;-2096098057455 -51 266337389;-595243074737 -49 266337388;5393836380877 -51 266337380;24\
    69764519693 -48 266337379;-1143961838571 -50 266337315"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 333 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (333 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (333 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (333 : Fin 339)) 4503599627370496 true 333 6 (by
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

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows333Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0166



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows332Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows333Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-5139296927823 -51 268434537;138456168384\
    9 -51 268434536;6037039006477 -50 268434532;75577054425089 -52 268434531;-22013730074375 -51 2\
    68434435;-5139296927823 -51 266337389;1384561683849 -51 266337388;6037039006477 -50 266337380;\
    75577054425089 -52 266337379;-22013730074375 -51 266337315"

theorem rowsMatch : ReplayPlan326337.merge 20 699050
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows332Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows333Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows332Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows333Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows332Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows333Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows332Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows333Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows332Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows333Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0166
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows334Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 334 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "18393150460133 -51 5838;984105\
    092667 -48 5840;-682336904763 -47 5845;-928542101771 -49 5845;-3783717393525 -51 5844"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-3657889720823 -49 5845;-3783\
    717393525 -51 5844;984105092667 -48 5840;18393150460133 -51 5838"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-3657889720823 -49 268434537;-37837173935\
    25 -51 268434536;18393150460133 -51 268434531;984105092667 -48 268434435;-3657889720823 -49 26\
    6337389;-3783717393525 -51 266337388;18393150460133 -51 266337379;984105092667 -48 266337315"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 334 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (334 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (334 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (334 : Fin 339)) 4503599627370496 true 334 5 (by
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

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows334Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows335Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 335 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "5393730947621 -49 5846;-103344\
    96998401 -51 5848;-2318457540467 -49 5848;1640720917223 -49 5848"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-13045443491377 -51 5848;5393\
    730947621 -49 5846"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-13045443491377 -51 268434444;53937309476\
    21 -49 268434433;-13045443491377 -51 266337327;5393730947621 -49 266337314"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 335 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (335 : Fin
    339)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (335 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (335 : Fin 339)) 4503599627370496 true 335 4 (by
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

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows335Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0167



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows334Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows335Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-3657889720823 -49 268434537;-3783717\
    393525 -51 268434536;18393150460133 -51 268434531;-13045443491377 -51 268434444;9841050926\
    67 -48 268434435;5393730947621 -49 268434433;-3657889720823 -49 266337389;-3783717393525 -\
    51 266337388;18393150460133 -51 266337379;-13045443491377 -51 266337327;984105092667 -48 2\
    66337315;5393730947621 -49 266337314"

theorem rowsMatch : ReplayPlan326337.merge 12 263232
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows334Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows335Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows334Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows335Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows334Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows335Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource334UpperRows334Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource334UpperRows335Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows334Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource334UpperRows335Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0167
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0083



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0166.source ++
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0167.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-19770855811115 -51 268434537;-5997889274\
    19 -49 268434536;6037039006477 -50 268434532;112363355345355 -52 268434531;-13045443491377 -5\
    1 268434444;-14140889333039 -51 268434435;5393730947621 -49 268434433;-19770855811115 -51 2663\
    37389;-599788927419 -49 266337388;6037039006477 -50 266337380;112363355345355 -52 266337379;-1\
    3045443491377 -51 266337327;-14140889333039 -51 266337315;5393730947621 -49 266337314"

theorem rowsMatch : ReplayPlan326337.merge 22 40016266
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0166.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0167.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0166.checked.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0167.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0166.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0167.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0166.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0167.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0166.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge00Part0167.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0083
end

section
namespace EN.Certificate.ReplayResidualRows.Block334UpperMerge02Part0041



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0082.source ++
    EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0083.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-49209507268703 -51 268434537;70891389524\
    39 -50 268434536;12941415541187 -51 268434532;210038666466995 -52 268434531;-26334268782805 -5\
    0 268434444;-738479718059 -50 268434443;-9931096767115 -50 268434435;110571327949999 -52 26843\
    4433;-34995918962869 -51 266337389;6459715904875 -50 266337388;-7106794152917 -50 266337385;15\
    7355761891 -48 266337384;12941415541187 -51 266337380;210038666466995 -52 266337379;-203925127\
    97707 -50 266337327;-2970877992549 -49 266337320;-738479718059 -50 266337319;-9931096767115 -5\
    0 266337315;110571327949999 -52 266337314"

theorem rowsMatch : ReplayPlan326337.merge 33 172504031914
    EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0082.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0083.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0082.checked.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0083.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0082.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0083.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0082.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0083.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0082.rows
      EN.Certificate.ReplayResidualRows.Block334UpperMerge01Part0083.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block334UpperMerge02Part0041
end
end
end

/- ENReplay.Coefficients.BlockSource334UpperRows010Count001 -/
section
/- ENReplay.Coefficients.BlockSource334UpperRows010Count001 -/
section
section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows010Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 10 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "8860343525283 -50 667;41509392595\
    69 -51 469;-722483957523 -51 668;7864737396529 -51 469;-5913253981167 -50 668;18958099675903 -\
    51 669;-615190469005 -51 670;-378629119285 -47 671;-6557608958593 -50 672;1408950661315 -51 67\
    3;-5605558215 -46 672;-2178967417905 -51 673;-3975758589105 -50 280;-3257508917497 -50 378;113\
    18806644869 -50 674;671200313151 -48 675;14598374712469 -51 676;4757455158749 -51 677;-8761264\
    33017 -50 676;-206611948927 -51 677;-15490636050009 -51 480;-3934081732373 -50 678;75664900601\
    75 -51 482;-37135872057 -50 679;-2472651764083 -50 482;2035157467027 -51 679;-1034691253319 -4\
    9 680;-4945032455205 -51 681;5776808899793 -50 682;958989136339 -49 683;3574720467437 -51 683;\
    -2078078235713 -51 684;-549726222675 -47 685;-453027933597 -51 686;5857984292225 -50 686;-2382\
    27807231 -47 687;1138800946833 -49 688;-5448318409393 -51 689;388722959289 -49 690;-3774728605\
    155 -51 691;-11774700200063 -51 692;4189045118105 -51 693;9489203993949 -51 692;1261842770301\
    5 -51 693;-2125318128685 -49 694;3434036688665 -51 695;5224249767093 -51 696;-13549155709547 -\
    51 697;141129522083 -47 696;7133862179573 -51 697;733794962241 -51 698;1774902523359 -51 699;-\
    125957646939 -51 700;-9804862015659 -50 701;-3321157776879 -50 701;-749420153051 -51 702;70409\
    42700089 -51 703;-11598494065785 -51 704;-82329669575 -48 704;-4326084698441 -51 705;223758850\
    0639 -50 706;3392853207025 -49 707;1932189027437 -49 708;-1681130206677 -49 708"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (10 : Fin 339) 10 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (10 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (10 : Fin 339)) 4503599627370496 true 10 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "5748496848001 -51 709;3167408\
    78829 -49 710;-17067681159 -43 710;-854189020203 -51 711;407925625623 -48 712;-26417319486\
    89 -51 713;-4089954362409 -50 714;1803810142537 -48 715;6747895638327 -50 715;282072011901\
    7 -51 716;682474296849 -47 717;-1610589449373 -51 718;-3847529442821 -51 718;-996808279730\
    1 -51 719;-352105304909 -51 720;-3612789192877 -50 721;3046292730991 -50 722;890621267991 \
    -49 723;1183959946647 -51 724;-7110893590559 -50 725;1526377391861 -51 726;-987033421737 -\
    49 727;2966064879693 -51 728;2153362319999 -50 729;-5824523422573 -50 730;-3419108147375 -\
    50 731;8532727413463 -51 732;-6724381085621 -50 733;-1752364340603 -49 734;-1300963918637\
    5 -51 735;-3213151422753 -49 736;20041351657 -43 737;-258951935049 -49 738;1743285058451 -\
    49 739;-1078788378165 -50 740;5869729654837 -50 741;-7744251930515 -51 742;1104904154261 -\
    51 743;-347218829647 -49 744;-17797060884011 -51 745;-8712365694343 -51 746;1837524969874\
    5 -51 747;-2808061044595 -49 748;5952846734185 -50 749;2624737713599 -51 750;-125225207339\
    47 -51 751;-2144207403539 -50 752;-3941782987777 -50 753;202645672019 -50 754;-41123643698\
    49 -51 755;1369825697715 -49 756;-3790591201699 -51 757;9608170286403 -51 758;-43813876028\
    19 -50 759;-2700605104097 -51 760;-10742006143343 -51 761;-5575278430977 -50 762;473661559\
    6471 -51 763;1488287794053 -51 764;2314439724755 -50 765;1542917395039 -49 766;-5003603502\
    941 -51 767;-15684145939667 -51 768;5984601002993 -50 769"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (10 : Fin 339) 74 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (10 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (10 : Fin 339)) 4503599627370496 true 74 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-1773199892915 -48 770;5260170651\
    11 -51 771;-1514062474115 -50 772;9624058752635 -51 773;-7477156483553 -51 774;1418490424139 -\
    49 775;114829630863 -46 776;10091443816469 -51 777;6970712320419 -51 778;-5881111221313 -51 77\
    9;-544646897263 -51 780;4180390461583 -51 781;-2948797695989 -50 782;-648514217007 -51 783;-22\
    09796368323 -51 784;-4319911298737 -51 785;-10187928962009 -51 786;10272756901915 -51 787;-313\
    2129410611 -51 788;-2775576606121 -49 789;16433867838801 -51 790;121254466795 -51 791;-3058966\
    295417 -51 792;464240009261 -51 793;-8160559411761 -51 794;2775094008253 -50 795;40735522997 -\
    50 796;8697821126561 -51 797;4258201252517 -51 798;3999981687311 -51 799;813147904215 -48 800;\
    12346738801709 -51 801;-1088289010249 -50 802;3531346750277 -51 803;12485398800569 -51 721;383\
    0651715439 -51 722;1329934428669 -49 723;1089677458401 -50 724;-971678825655 -50 727;-11595505\
    53141 -50 728;-18692266711055 -51 725;-111243316415 -47 726;-73056853155 -50 729;-231129833773\
    1 -51 730;280818807403 -49 733;-17398401619421 -51 734;-5098787248985 -51 731;2065981362195 -5\
    0 732;12627438178941 -51 735;8495595176227 -51 736;3864473189029 -51 737;-1662142949389 -50 73\
    9;-800046605035 -51 738;49178279735 -46 740;-7201276302679 -50 741;65303475053 -44 743;-183285\
    016633 -47 742;-906502800111 -51 744;-2946846342479 -51 745;4308628332481 -50 746;388289924898\
    7 -50 748;-1076291671555 -51 747;-486371519357 -48 749;-3139973545585 -50 751"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (10 : Fin 339) 138 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (10 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (10 : Fin 339)) 4503599627370496 true 138 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-1620914171173 -50 750;-27896\
    59177087 -50 752;-5900771934423 -51 753;4154677374645 -51 754;362775123235 -51 755;1008074\
    2409971 -51 757;-11715348144145 -51 756;-1515802943935 -50 758;8193966145735 -51 759;10828\
    52090003 -50 761;-2343993954405 -50 760;654925102359 -49 762;2856638959937 -50 763;-707060\
    4720945 -51 764;2914554330519 -49 765;3867958480709 -50 767;9666062840785 -51 766;-5904925\
    45273 -49 768;-2983494344937 -49 770;-3855932229921 -51 769;130669699593 -48 771;625429651\
    31 -45 772;-361281417547 -48 773;-4078892262367 -51 774;6920714683971 -51 776;-39011962135\
    5 -50 775;-912642220619 -51 777;781594637243 -50 778;376138289867 -51 780;-22455997838617 \
    -51 779;9755599845057 -51 781;-1902224330795 -48 782;3454537047947 -51 783;-1187778424735 \
    -49 784;-15046115936841 -51 786;-3571749201655 -51 785;3825355704407 -50 787;212266542271\
    7 -51 789;5897973039239 -51 788;-246776684065 -45 790;-7427422683629 -51 791;142544682482\
    1 -48 792;6932785311579 -51 793;13875665985557 -51 794;2642020648455 -49 796;506935804291\
    7 -51 795;27944796295 -42 797;-7713760993925 -51 798;-5978934205893 -50 800;-1323333535312\
    1 -51 799;5890872007061 -51 801;4661790575951 -51 802;1838102140121 -51 803;3436907883553 \
    -50 804;384298461911 -51 805;-2813227310319 -51 806;-3301950205597 -50 806;-1114997161419 \
    -49 807;-115658334741 -51 808;5627685693541 -51 808;-2657245573251 -51 809;-5009523680947 \
    -50 809;682043172085 -48 810;7996965956695 -51 811"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (10 : Fin 339) 202 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (10 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (10 : Fin 339)) 4503599627370496 true 202 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-7697167007157 -51 812;-16040\
    91785109 -49 812;-7143846369001 -51 813;-4125272995189 -50 814;61625451119 -51 815;7630058\
    213673 -51 815;2023176544907 -50 816;43994415515 -44 816;1715484780427 -51 817;27315370714\
    89 -50 818;-6483274050341 -51 819;-106914927189 -47 819;13294354770327 -51 820;-3855493295\
    477 -50 821;782798769291 -48 821;1202711974483 -50 822;2245686994553 -51 823;-453267504449\
    3 -51 823;2641135715027 -51 824;-2977679153321 -51 825;5578996515369 -49 826;391306227128\
    5 -50 826;1632226317321 -49 827;-7689574724217 -51 828;-19458530213389 -51 829;68865032547\
    99 -50 829;-174812212669 -48 830;-730420955749 -50 831;-19021324568089 -51 831;-7375993497\
    343 -51 832;-573197675585 -49 833;-1760991258075 -51 834;3553848655405 -49 834;70992475205\
    29 -50 835;-174298591203 -46 836;955648328465 -49 836;3048831046945 -51 837;-824662333969\
    7 -51 838;-758946405119 -51 838;-3219166054911 -50 839;-361469459261 -47 840;-264541221563\
    1 -50 841;-11675824422591 -51 841;-8963879999215 -51 842;-256324850901 -46 843;-6075074826\
    375 -51 844;339493466861 -50 844;693046201887 -49 845;2648117402251 -49 846;1058361645723 \
    -49 846;961437227383 -50 847;881703206455 -50 848;1253782169945 -51 849;-1428873953109 -4\
    9 849;-2066742485229 -50 850;6202320691461 -51 851;10970385546993 -51 851;-258177124841 -5\
    1 852;-658793698733 -51 853;5301503192201 -51 854;-1398087581221 -49 854;1846005831417 -5\
    1 855;-496539958879 -48 856;-4678251804131 -51 857"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (10 : Fin 339) 266 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (10 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (10 : Fin 339)) 4503599627370496 true 266 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "-597901664447 -50 857;2197384675\
    3 -42 858;1358486889461 -49 859;-10327055938775 -51 860;3045263072181 -50 860;-494096127347 -5\
    0 861;369394379271 -50 862;1027066194603 -50 863;-1288852672229 -48 863"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (10 : Fin 339) 330 9 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (10 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (10 : Fin 339)) 4503599627370496 true 330 9 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-4128344494313 -50 863;36\
    9394379271 -50 862;-494096127347 -50 861;-4236529794413 -51 860;1358486889461 -49 859;2197\
    3846753 -42 858;-5874055133025 -51 857;-496539958879 -48 856;1846005831417 -51 855;-290847\
    132683 -51 854;-658793698733 -51 853;-258177124841 -51 852;8586353119227 -50 851;-20667424\
    85229 -50 850;-4461713642491 -51 849;881703206455 -50 848;961437227383 -50 847;18532395239\
    87 -48 846;693046201887 -49 845;-5396087892653 -51 844;-256324850901 -46 843;-896387999921\
    5 -51 842;-16966648853853 -51 841;-361469459261 -47 840;-3219166054911 -50 839;-5628481090\
    51 -47 838;3048831046945 -51 837;-438740401159 -49 836;7099247520529 -50 835;1245440336354\
    5 -51 834;-573197675585 -49 833;-7375993497343 -51 832;-20482166479587 -51 831;-1748122126\
    69 -48 830;-5685523703791 -51 829;-7689574724217 -51 828;1632226317321 -49 827;15071055302\
    023 -50 826;-2977679153321 -51 825;2641135715027 -51 824;-571747012485 -49 823;12027119744\
    83 -50 822;-724298218313 -50 821;13294354770327 -51 820;-8193912885365 -51 819;27315370714\
    89 -50 818;1715484780427 -51 817;4838819137867 -50 816;961460458099 -48 815;-412527299518\
    9 -50 814;-7143846369001 -51 813;-14113534147593 -51 812;7996965956695 -51 811;68204317208\
    5 -48 810;-12676292935145 -51 809;344501709925 -47 808;-1114997161419 -49 807;-94171277215\
    13 -51 806;384298461911 -51 805;3436907883553 -50 804;2684724445199 -50 803;2485212555453 \
    -51 802;9118805404385 -50 801;-2726342589033 -50 800;-4616676832905 -50 799;-107986241919 \
    -46 798;23005556829601 -51 797;5324776819907 -50 796;10619546059423 -51 795;1428776643449 \
    -49 794;924628165105 -48 793;8344608303151 -51 792;-3653084108417 -50 791;640160058641 -5\
    1 790;-8979641001767 -51 789;691460907157 -49 788;17923468310729 -51 787;-12617022449425 -\
    50 786;-986457562549 -48 785;-6960910067263 -51 784;701505707735 -49 783;-10557695019169 -\
    50 782;870999394165 -47 781;-42127151849 -49 780;-14168554529965 -50 779;8533901594905 -5\
    1 778;4589400797925 -50 777;10595262871587 -51 776;2446861226923 -50 775;-180563261655 -4\
    5 774;6733807412259 -51 773;487312410077 -50 772;1571374661855 -51 771;-6529894130767 -49 \
    770;8113269776065 -51 769;-18046116120759 -51 768;2732313458477 -51 767;15837732420941 -5\
    1 766;8143548385793 -50 765;-1395579231723 -49 764;10449893516345 -51 763;-4265428226259 -\
    50 762;-8576301963337 -51 761;-7388593012907 -51 760;-568809059903 -51 759;6576564398533 -\
    51 758;393134450517 -47 757;-6236045353285 -51 756;-1874794623307 -50 755;4559968718683 -5\
    1 754;-13784337909977 -51 753;-2466933290313 -49 752;-18802467825117 -51 751;-61709062874\
    7 -51 750;4007360656757 -50 749;-1733222840203 -50 748;8649479013595 -50 747;-95109029381 \
    -51 746;-10371953613245 -50 745;-2295378118699 -51 744;9463748961045 -51 743;-106768121966\
    43 -51 742;-665773323921 -49 741;-291935902405 -50 740;1824427167513 -50 739;-183585434523\
    1 -51 738;8995059213221 -51 737;-4357010514785 -51 736;-191100503717 -50 735;-244078589818\
    33 -51 734;-6162743470815 -50 733;12664690137853 -51 732;-11937003543735 -51 731;-13960345\
    182877 -51 730;520076366711 -48 729;646963773411 -51 728;-2945745669129 -50 727;-253515670\
    779 -51 726;-32914053892173 -51 725;3363314863449 -51 724;555138924165 -47 723;99232371774\
    21 -51 722;5259820414815 -51 721;-352105304909 -51 720;-9968082797301 -51 719;-27290594460\
    97 -50 718;682474296849 -47 717;2820720119017 -51 716;13963136208475 -50 715;-408995436240\
    9 -50 714;-2641731948689 -51 713;407925625623 -48 712;-854189020203 -51 711;-775590715347 \
    -49 710;5748496848001 -51 709;31382352595 -46 708;3392853207025 -49 707;2237588500639 -50 \
    706;-4326084698441 -51 705;-12257131422385 -51 704;7040942700089 -51 703;-749420153051 -5\
    1 702;-6563009896269 -49 701;-125957646939 -51 700;1774902523359 -51 699;733794962241 -51 \
    698;-3207646764987 -50 697;7482322120421 -51 696;3434036688665 -51 695;-2125318128685 -49 \
    694;131308381415 -44 693;-1142748103057 -50 692;-3774728605155 -51 691;388722959289 -49 69\
    0;-5448318409393 -51 689;1138800946833 -49 688;-238227807231 -47 687;11262940650853 -51 68\
    6;-549726222675 -47 685;-2078078235713 -51 684;7410677012793 -51 683;5776808899793 -50 682\
    \x3b-4945032455205 -51 681;-1034691253319 -49 680;1960885722913 -51 679;-3934081732373 -5\
    0 678;2275421604911 -50 677;12846121846435 -51 676;671200313151 -48 675;11318806644869 -5\
    0 674;-385008378295 -50 673;-6647297890033 -50 672;-378629119285 -47 671;-615190469005 -5\
    1 670;18958099675903 -51 669;-12548991919857 -51 668;8860343525283 -50 667;2621186532009 -\
    51 482;-15490636050009 -51 480;6007838328049 -50 469;-3257508917497 -50 378;-397575858910\
    5 -50 280"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-4236529794413 -51 16776268;135848688\
    9461 -49 16776267;-4128344494313 -50 16776264;369394379271 -50 16776263;-5874055133025 -5\
    1 16776259;-496539958879 -48 16776258;-494096127347 -50 16776231;1846005831417 -51 1677622\
    6;21973846753 -42 16776194;8586353119227 -50 16775244;-2066742485229 -50 16775243;-2908471\
    32683 -51 16775240;-658793698733 -51 16775239;-4461713642491 -51 16775235;881703206455 -5\
    0 16775234;-258177124841 -51 16775207;961437227383 -50 16775202;-5396087892653 -51 1671073\
    2;-256324850901 -46 16710731;1853239523987 -48 16710728;693046201887 -49 16710727;-1696664\
    8853853 -51 16710723;-361469459261 -47 16710722;-3219166054911 -50 16710690;-896387999921\
    5 -51 16710658;-438740401159 -49 16709708;7099247520529 -50 16709707;-562848109051 -47 167\
    09704;3048831046945 -51 16709703;12454403363545 -51 16709699;-573197675585 -49 16709698;-7\
    375993497343 -51 16709666;-7689574724217 -51 16252045;-5685523703791 -51 16252043;-2048216\
    6479587 -51 16252039;-174812212669 -48 16252038;-2977679153321 -51 16252036;-272634258903\
    3 -50 16251978;-965976193853 -49 16251976;-970347185955 -51 16251975;9118805404385 -50 162\
    51974;10197916060965 -49 16251972;10619546059423 -51 16251971;1428776643449 -49 16251970;2\
    641135715027 -51 16251909;1632226317321 -49 16251908;30402582150441 -51 16251906;-57174701\
    2485 -49 16250027;13294354770327 -51 16250026;-724298218313 -50 16250023;1202711974483 -5\
    0 16250022;2731537071489 -50 16250021;8344608303151 -51 16249932;-3653084108417 -50 162499\
    31;-8979641001767 -51 16249930;691460907157 -49 16249928;17923468310729 -51 16249927;64016\
    0058641 -51 16249926;-33427957784215 -51 16249925;-986457562549 -48 16249923;-696091006726\
    3 -51 16249922;1715484780427 -51 16249861;701505707735 -49 16249858;-4125272995189 -50 161\
    86509;961460458099 -48 16186507;4838819137867 -50 16186503;7996965956695 -51 16186500;-421\
    27151849 -49 16186442;-12363124774567 -49 16186440;22469891901545 -51 16186439;-1759135638\
    003 -50 16186436;2446861226923 -50 16186435;-180563261655 -45 16186434;682043172085 -48 16\
    186373;-7143846369001 -51 16186372;15912609008109 -51 16186370;-12676292935145 -51 1618449\
    1;-1114997161419 -49 16184490;344501709925 -47 16184487;384298461911 -51 16184485;48731241\
    0077 -50 16184396;1571374661855 -51 16184395;-6529894130767 -49 16184394;8113269776065 -5\
    1 16184392;-18046116120759 -51 16184391;-1671203565759 -49 16184389;15837732420941 -51 161\
    84387;8143548385793 -50 16184386;3436907883553 -50 16184325;-1395579231723 -49 16184322;-1\
    2493218783039 -51 15727688;3086368158193 -50 15727687;-494096127347 -50 15727686;-58740551\
    33025 -51 15727683;-496539958879 -48 15727682;13096615368953 -51 15727618;-290847132683 -5\
    1 15725644;-658793698733 -51 15725643;8586353119227 -50 15725640;-2066742485229 -50 157256\
    39;-258177124841 -51 15725638;-4461713642491 -51 15725635;881703206455 -50 15725634;961437\
    227383 -50 15725570;9429828299243 -51 15662152;-1357552605321 -49 15662151;-1696664885385\
    3 -51 15662147;-361469459261 -47 15662146;-15402212109037 -51 15662082;-562848109051 -47 1\
    5660108;3048831046945 -51 15660107;-438740401159 -49 15660104;7099247520529 -50 15660103;1\
    2454403363545 -51 15660099;-573197675585 -49 15660098;-7375993497343 -51 15660034;10449893\
    516345 -51 8125579;-8576301963337 -51 8125578;-568809059903 -51 8125577;-7388593012907 -5\
    1 8125575;-4265428226259 -50 8125574;393134450517 -47 8125573;-1874794623307 -50 8125572;-\
    352105304909 -51 8125515;-2729059446097 -50 8125513;682474296849 -47 8125511;-996808279730\
    1 -51 8125510;21690227063665 -51 8125508;-4089954362409 -50 8125506;6576564398533 -51 8125\
    476;2820720119017 -51 8125474;4559968718683 -51 8125444;-2641731948689 -51 8125442;-137843\
    37909977 -51 8123531;-18802467825117 -51 8123530;4007360656757 -50 8123529;-617090628747 -\
    51 8123527;-2466933290313 -49 8123526;-1733222840203 -50 8123525;-95109029381 -51 8123524;\
    407925625623 -48 8123467;-775590715347 -49 8123465;5748496848001 -51 8123463;-85418902020\
    3 -51 8123462;9151596655115 -50 8123460;3392853207025 -49 8123458;-10371953613245 -50 8123\
    396;2237588500639 -50 8123394;-2295378118699 -51 8060043;9463748961045 -51 8060042;-665773\
    323921 -49 8060041;-10676812196643 -51 8060039;1824427167513 -50 8060037;8995059213221 -5\
    1 8060036;-4326084698441 -51 8059979;-12257131422385 -51 8059977;7040942700089 -51 8059975\
    \x3b-28087893930307 -51 8059972;-125957646939 -51 8059970;-291935902405 -50 8059940;-74942\
    0153051 -51 8059938;-4357010514785 -51 8059908;1774902523359 -51 8059906;-191100503717 -5\
    0 8057995;-24407858981833 -51 8057994;-13960345182877 -51 8057993;12664690137853 -51 80579\
    91;646963773411 -51 8057989;3363314863449 -51 8057988;733794962241 -51 8057931;-3207646764\
    987 -50 8057929;3434036688665 -51 8057927;16553957150341 -51 8057924;-3774728605155 -51 80\
    57922;9923237177421 -51 8057860;-5448318409393 -51 8057858;-20482166479587 -51 7339147;-76\
    89574724217 -51 7339145;-5685523703791 -51 7339143;-174812212669 -48 7339142;-297767915332\
    1 -51 7339140;2684724445199 -50 7339084;2485212555453 -51 7339083;-2726342589033 -50 73390\
    81;-4616676832905 -50 7339080;-107986241919 -46 7339079;9118805404385 -50 7339078;10197916\
    060965 -49 7339076;10619546059423 -51 7339075;1428776643449 -49 7339074;1632226317321 -49 \
    7339044;23005556829601 -51 7339042;2641135715027 -51 7339012;924628165105 -48 7339010;-571\
    747012485 -49 7337099;13294354770327 -51 7337097;-724298218313 -50 7337095;1202711974483 -\
    50 7337094;2731537071489 -50 7337092;8344608303151 -51 7337036;-3653084108417 -50 7337035;\
    -8979641001767 -51 7337033;691460907157 -49 7337032;17923468310729 -51 7337031;64016005864\
    1 -51 7337030;-33427957784215 -51 7337028;-986457562549 -48 7337027;-6960910067263 -51 733\
    7026;1715484780427 -51 7336964;701505707735 -49 7336962;4838819137867 -50 7273611;-4125272\
    995189 -50 7273609;961460458099 -48 7273607;7996965956695 -51 7273604;-10557695019169 -50 \
    7273548;870999394165 -47 7273547;-42127151849 -49 7273545;-14168554529965 -50 7273544;8533\
    901594905 -51 7273543;-1759135638003 -50 7273540;2446861226923 -50 7273539;-180563261655 -\
    45 7273538;-7143846369001 -51 7273508;4589400797925 -50 7273506;682043172085 -48 7273476;6\
    733807412259 -51 7273474;-12676292935145 -51 7271563;-1114997161419 -49 7271561;3445017099\
    25 -47 7271559;384298461911 -51 7271556;487312410077 -50 7271500;1571374661855 -51 7271499\
    \x3b-6529894130767 -49 7271497;8113269776065 -51 7271496;-18046116120759 -51 7271495;-1671\
    203565759 -49 7271492;15837732420941 -51 7271491;8143548385793 -50 7271490;3436907883553 -\
    50 7271428;-1395579231723 -49 7271426;11262940650853 -51 4062313;-549726222675 -47 4062312\
    \x3b-238227807231 -47 4062310;7410677012793 -51 4062308;5776808899793 -50 4062307;-2078078\
    235713 -51 4062243;-4945032455205 -51 4062211;1960885722913 -51 4060265;-3934081732373 -5\
    0 4060264;2275421604911 -50 4060260;671200313151 -48 4060259;-1034691253319 -49 4060232;-3\
    257508917497 -50 4060163;-385008378295 -50 3996777;-378629119285 -47 3996776;-125489919198\
    57 -51 3996772;8860343525283 -50 3996771;18958099675903 -51 3996707;10449893516345 -51 314\
    4811;-8576301963337 -51 3144809;-568809059903 -51 3144808;-15919449465425 -51 3144806;3931\
    34450517 -47 3144804;-1874794623307 -50 3144803;-352105304909 -51 3144747;-2729059446097 -\
    50 3144744;-9968082797301 -51 3144743;682474296849 -47 3144742;14133395731099 -50 3144739;\
    2820720119017 -51 3144738;-4089954362409 -50 3144737;4559968718683 -51 3144707;-2641731948\
    689 -51 3144705;-13784337909977 -51 3140715;-18802467825117 -51 3140713;4007360656757 -50 \
    3140712;-2466933290313 -49 3140711;-617090628747 -51 3140710;-1733222840203 -50 3140708;-9\
    5109029381 -51 3140707;407925625623 -48 3140651;-775590715347 -49 3140648;-854189020203 -5\
    1 3140647;5748496848001 -51 3140646;9151596655115 -50 3140643;3392853207025 -49 3140641;-1\
    0371953613245 -50 3140611;2237588500639 -50 3140609;-2295378118699 -51 3013739;94637489610\
    45 -51 3013737;-665773323921 -49 3013736;-10676812196643 -51 3013734;1824427167513 -50 301\
    3732;8995059213221 -51 3013731;-291935902405 -50 3013699;-4326084698441 -51 3013675;-12257\
    131422385 -51 3013672;7040942700089 -51 3013670;-28087893930307 -51 3013667;-749420153051 \
    -51 3013666;-125957646939 -51 3013665;-4357010514785 -51 3013635;1774902523359 -51 3013633\
    \x3b-191100503717 -50 3009643;-24407858981833 -51 3009641;-13960345182877 -51 3009640;1266\
    4690137853 -51 3009638;646963773411 -51 3009636;3363314863449 -51 3009635;733794962241 -5\
    1 3009579;-3207646764987 -50 3009576;3434036688665 -51 3009574;16553957150341 -51 3009571;\
    -3774728605155 -51 3009569;9923237177421 -51 3009539;-5448318409393 -51 3009537;7451295735\
    157 -51 1047591;-549726222675 -47 1047590;666574847135 -48 1047586;5776808899793 -50 10475\
    85;-4945032455205 -51 1047553;-1034691253319 -49 1031209;1960885722913 -51 1031207;-393408\
    1732373 -50 1031206;2275421604911 -50 1031202;671200313151 -48 1031201;-3257508917497 -50 \
    1031169;-385008378295 -50 523303;-378629119285 -47 523302;18958099675903 -51 523300;-12548\
    991919857 -51 523298;8860343525283 -50 523297;-6647297890033 -50 27022145452277760;2621186\
    532009 -51 27022145452249088;7482322120421 -51 27022145452245504;-11937003543735 -51 27022\
    145452245056;-6162743470815 -50 27022145452245000;-615190469005 -51 27022145450180608;-154\
    90636050009 -51 27022145450151936;-2125318128685 -49 27022145450148352;520076366711 -48 27\
    022145450147848;6007838328049 -50 27022145443889152;12846121846435 -51 27022145443860480;-\
    35199550098287 -51 27022145443856448;-2945745669129 -50 27022145443856392;11318806644869 -\
    50 27022145441763328;388722959289 -49 27022145441759744;555138924165 -47 27022145441759240\
    \x3b-3975758589105 -50 27022145374654464;1138800946833 -49 27022145374650880;525982041481\
    5 -51 27022145374650376"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 10 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ)
    orbit (10 : Fin 339) 10 329 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (10 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (10 : Fin 339) 10 64 265 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (10 : Fin
      339) 74 64 201 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (10 : Fin
      339) 138 64 137 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (10 : Fin
      339) 202 64 73 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (10 : Fin
      339) 266 64 9 (by decide)]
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
    expand_routedSlice 10 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 10 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows010Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows011Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 11 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "2474661083207 -49 466;6443516\
    28501 -50 467;1189749161189 -49 468;-5501939173591 -50 469;10853083084043 -51 470;73396531\
    4485 -49 473;121950467487 -51 474;-10346520073727 -51 471;1733268030689 -49 472;-257917481\
    317 -51 473;-4276431067623 -50 474;8898980112189 -51 279;-786919862159 -50 377;55641963115\
    95 -51 477;-1161187735979 -48 478;2683284637751 -51 475;7914362123801 -51 476;-16435137205\
    83 -51 477;-1923450343393 -51 478;-11080601956861 -51 481;4213267707895 -51 482;4589090237\
    779 -50 479;1103706112133 -48 480;4559777985479 -51 481;-4628808349889 -51 482;-1319032172\
    767 -50 483;-6849228204495 -51 484;1616430745769 -51 486;4793784752035 -50 485;77893501257\
    31 -50 486;931227531 -47 487;-2029749037647 -49 489;-1019458517075 -50 488;67099119741 -4\
    8 489;-4838503659615 -51 490;564751476193 -51 524;-38482258787 -48 525;570334419129 -49 52\
    8;-803713437803 -49 529;-58823787727 -50 526;93190097169 -48 527;6481924735597 -51 530;-38\
    648112147 -47 531;-7318266949847 -51 534;341536822459 -51 535;-5315690825185 -50 532;-4334\
    041772359 -49 533;-6036753035851 -51 536;-4589308482789 -51 537;-11672134685545 -51 538;-4\
    114597661331 -51 539;-954145227469 -48 541;-4515641011525 -50 540;-4272426314949 -51 542;1\
    258087467043 -50 543;4935775324899 -51 545;-2495925731829 -51 544;201649464563 -48 546;429\
    2899492349 -51 547;7238098050287 -51 548;2232955299649 -51 550;6572322368551 -51 549;52045\
    47982185 -51 551;5529675874159 -51 553"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (11 : Fin 339) 11 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (11 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (11 : Fin 339)) 4503599627370496 true 11 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "7257858485479 -51 552;9791197\
    062323 -51 554;-785806353371 -49 555;2138967031855 -50 556;-934467847331 -50 557;328972178\
    1953 -51 559;447473242949 -47 558;-740259842043 -50 560;-3635185840359 -50 561;47377811225\
    71 -50 563;-2031669482591 -51 562;-264406707265 -48 564;2279081587611 -51 565;-73100693136\
    95 -50 566;6206185027389 -51 491;9674481663859 -51 492;-828121278179 -50 495;-530362092994\
    9 -50 496;-1162099562167 -50 493;476364166855 -47 494;3907432870421 -50 495;217238053377 -\
    47 496;-727150373391 -50 499;502582895211 -49 500;-3624972993695 -51 497;-1334375296227 -5\
    0 498;-227357197067 -50 499;75324714741 -48 500;-11218094080995 -51 501;-113071905291 -47 \
    502;159396384599 -49 504;2332016004873 -49 503;-299264150715 -51 504;10014307088133 -51 50\
    5;8670621960059 -51 507;2773044636561 -49 506;-6218218199645 -51 507;-1170437600567 -50 50\
    8;-2404867503291 -50 509;893984968535 -50 511;1379078183153 -49 510;-2323121263369 -51 511\
    \x3b-2159882733187 -50 513;-3806386223683 -51 512;5529645815309 -51 513;-211779854647 -49 \
    514;-7067417671055 -51 515;6213086473709 -51 516;-949123086059 -48 518;-5095026695795 -50 \
    517;-1282226164553 -51 518;-824968266575 -50 519;-676800270555 -49 521;-6114162041223 -51 \
    520;3509830261893 -51 521;-3459513195021 -50 522;3931170328655 -50 523;2604892815 -48 567;\
    729216433963 -48 569;1253847863 -41 568;-6463069022959 -51 570;-746058693535 -49 572;67560\
    12430955 -51 571;-2542793249055 -48 573"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (11 : Fin 339) 75 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (11 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (11 : Fin 339)) 4503599627370496 true 75 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-6928536440241 -51 575;-13168\
    49931037 -50 574;2658100749441 -51 576;7410535684409 -51 578;2496510246673 -50 577;3827367\
    096209 -51 579;489132994119 -47 580;-497906244281 -51 582;-1110182248851 -51 581;881805270\
    0913 -51 583;-859896726347 -49 585;-187199388311 -47 584;-6314974478731 -51 586;1559799246\
    513 -50 588;4665940443725 -51 587;-4642753581895 -51 589;2996831374945 -51 591;-3374501435\
    069 -51 590;330668145285 -49 592;2579700174431 -51 593;-294188095703 -51 595;-816219631565\
    7 -51 594;-5392048591515 -50 596;666674494037 -51 598;554759779005 -50 597;1542533228565 -\
    49 599;2659121956395 -51 600;1061330371681 -51 602;-7471705093459 -50 601;964905505957 -4\
    9 603;-2471576010243 -51 604;-11930093902749 -51 606;275342951737 -51 605;-2594956063929 -\
    51 524;-2769814755457 -51 525;-2004281268403 -51 530;-9800498246943 -51 531;-1015877166339\
    9 -51 526;-2156562751145 -51 527;1038353175791 -50 528;1534132921205 -50 529;844040980755 \
    -50 536;-106698621847 -51 537;-2160616440525 -50 532;-7494253175889 -50 533;340461148623 -\
    48 534;-1142400094649 -51 535;-1014679793473 -48 538;-760172032445 -51 539;3180886076935 -\
    50 542;16537066548963 -51 540;-1315096385527 -51 541;2927713373513 -50 543;8865460350491 -\
    51 546;838870256315 -50 544;-132633222941 -48 545;6349181534885 -51 547;3850747135677 -51 \
    548;2099678769385 -49 551;-515915540165 -49 549;843007978825 -48 550;4297113093377 -50 554\
    \x3b3410876098023 -51 552;-2382337639425 -51 553"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (11 : Fin 339) 139 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (11 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (11 : Fin 339)) 4503599627370496 true 139 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-4514845036069 -50 555;712418\
    446781 -48 556;5754736438455 -51 557;1313994848489 -51 560;3347980315345 -51 558;-41518597\
    09119 -51 559;2637519712877 -51 561;2034537845507 -51 564;-1261240711527 -48 562;182593024\
    85 -51 563;-5133609988865 -51 565;-913187198295 -50 566;9832252849339 -51 607;45974641878\
    7 -50 609;-11142193547 -44 608;410115791287 -51 609;-1365414711043 -49 611;-3443083425395 \
    -50 610;-4825652817759 -50 611;-14202338670419 -51 612;-11899849517393 -51 612;9362914470\
    9 -47 613;-3071925287981 -51 615;-946556153563 -51 614;135262097635 -48 615;-292672736766\
    7 -49 616;-990345461941 -51 618;694739283489 -51 617;2273387963763 -51 618;5523124068721 -\
    51 619;3876427230591 -51 619;7413196158489 -51 620;-1143046419397 -50 622;2439136435009 -5\
    1 621;6282145072837 -51 622;856022575749 -49 624;2797203993 -51 623;-10357225269481 -51 62\
    4;-1335102691015 -48 625;-654643288271 -49 626;1744990580065 -51 626;7155523122869 -51 627\
    \x3b2865324121385 -50 629;-972444634425 -49 628;559211973531 -49 629;75868546875 -47 630;-\
    1356248909655 -50 632;-4080494825595 -50 631;-9762250583873 -51 632;8915865172005 -51 633;\
    4922724675179 -50 634;-102785192315 -45 634;5237055584505 -51 567;-4176381057329 -50 570;-\
    2046750290835 -50 568;128990940965 -46 569;1545776377663 -49 573;-1395643280395 -50 571;61\
    10785762201 -51 572;3419393234205 -51 574;-13627080541767 -51 575;1157315442305 -50 576;-3\
    022045947561 -49 579;-661414144759 -48 577"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (11 : Fin 339) 203 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (11 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (11 : Fin 339)) 4503599627370496 true 203 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-12935753113977 -51 578;71091\
    2473913 -47 580;-558263689579 -50 583;-132191147343 -48 581;-899370686447 -50 582;50628437\
    96829 -50 584;-4363136548635 -50 585;-606246372427 -50 586;-5542283310823 -51 589;-1717053\
    683881 -51 587;880614772373 -49 588;-3007734490031 -50 592;905750269805 -50 590;-218802447\
    625 -50 591;1476203855909 -50 593;-2949054265295 -51 594;652135253747 -50 595;-98597736003\
    3 -49 596;821546296543 -49 599;654312808441 -51 597;1628319319299 -50 598;165958505429 -4\
    6 600;1495521429751 -51 603;-807958313533 -50 601;970567532381 -50 602;-10928040019733 -5\
    1 604;-1918517942041 -49 605;-4659098936641 -50 606;-2564695749301 -51 635;331008239641 -5\
    1 637;1986034183043 -50 636;-1923878708859 -51 637;892906203009 -49 639;3316500051803 -51 \
    638;9879405510785 -51 639;2308980047865 -49 641;-1560876197927 -50 640;1150562321815 -50 6\
    41;598005279279 -51 642;1474772598273 -51 644;376170702585 -51 643;-1559961197455 -51 644;\
    -99778884911 -45 645;1901905951123 -49 647;6826005984093 -51 646;-151332766605 -51 647;-21\
    31829346323 -50 649;5290146969081 -51 648;1279876128227 -49 649;124085239511 -51 650;-3284\
    969136679 -51 652;-3918558877 -47 651;-2272245903619 -49 652;5213245589181 -51 654;1544499\
    98819 -51 653;1755604469525 -50 654;-5869971611933 -51 655;-4301593438085 -50 657;17911551\
    78551 -50 656;2102137717479 -49 657;139353553929 -46 658;-713024675885 -51 660;-4514195722\
    597 -51 659;-2377292506397 -50 660"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (11 : Fin 339) 267 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (11 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (11 : Fin 339)) 4503599627370496 true 267 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "-2851926796899 -50 661;-494147140\
    3229 -51 663;-1789168293427 -50 662;2745953762023 -51 663;13274404823151 -51 664;-180349025674\
    5 -51 666;4336389663651 -51 665;947852035853 -50 666"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (11 : Fin 339) 331 8 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (11 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (11 : Fin 339)) 4503599627370496 true 331 8 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "92213814961 -51 666;433638966\
    3651 -51 665;13274404823151 -51 664;-1097758820603 -50 663;-1789168293427 -50 662;-28519267968\
    99 -50 661;-5467609688679 -51 660;-4514195722597 -51 659;139353553929 -46 658;-97318003127 -5\
    0 657;1791155178551 -50 656;-5869971611933 -51 655;8724454528231 -51 654;154449998819 -51 653;\
    -12373952751155 -51 652;-3918558877 -47 651;124085239511 -51 650;427922910131 -50 649;52901469\
    69081 -51 648;7456291037887 -51 647;6826005984093 -51 646;-99778884911 -45 645;-42594299591 -5\
    0 644;376170702585 -51 643;598005279279 -51 642;5768522417545 -50 641;-1560876197927 -50 640;1\
    3451030322821 -51 639;3316500051803 -51 638;-796435234609 -50 637;1986034183043 -50 636;-25646\
    95749301 -51 635;1633598521099 -50 634;8915865172005 -51 633;-12474748403183 -51 632;-40804948\
    25595 -50 631;75868546875 -47 630;3983748068447 -50 629;-972444634425 -49 628;7155523122869 -5\
    1 627;-873582573019 -51 626;-1335102691015 -48 625;-6933134966485 -51 624;2797203993 -51 623;3\
    996052234043 -51 622;2439136435009 -51 621;7413196158489 -51 620;587471956207 -47 619;64152125\
    0911 -50 618;694739283489 -51 617;-2926727367667 -49 616;-1989828506901 -51 615;-946556153563 \
    -51 614;93629144709 -47 613;-6525547046953 -49 612;-7556482239845 -50 611;-3443083425395 -50 6\
    10;1329608628861 -51 609;-11142193547 -44 608;9832252849339 -51 607;-21248291776031 -51 606;-7\
    398728816427 -51 605;-1674952003747 -48 604;5355143453579 -51 603;3002465436443 -51 602;-51747\
    8962937 -46 601;7969794130123 -51 600;591019881277 -47 599;3923313132635 -51 598;176383236645\
    1 -51 597;-7364003311581 -50 596;1010082411791 -51 595;-1388906322619 -48 594;5532107886249 -5\
    1 593;-2346398199461 -50 592;2559226479695 -51 591;-1563000895459 -51 590;-5092518446359 -50 5\
    89;3321028791259 -50 588;737221689961 -49 587;-7527467223585 -51 586;-6082930001329 -50 585;35\
    65248690341 -50 584;7701525321755 -51 583;-2296647617175 -51 582;-2167711427595 -51 581;937535\
    5219 -40 580;-8260816694035 -51 579;-86331522337 -45 578;-149146332363 -50 577;4972731634051 -\
    51 576;-2569452122751 -48 575;785693372131 -51 574;-3539810120447 -49 573;3126550988061 -51 57\
    2;3964725870165 -51 571;-14815831137617 -51 570;1245180197823 -48 569;-1404780184979 -50 568;5\
    257894727025 -51 567;-4111628255995 -49 566;-1427264200627 -50 565;-80715812613 -51 564;949382\
    1547627 -51 563;-12121595174807 -51 562;-4632851967841 -51 561;-166524835597 -51 560;-43106896\
    3583 -50 559;10507552202529 -51 558;3885800743793 -51 557;4988640818979 -50 556;-608645774281\
    1 -50 555;18385423249077 -51 554;1573669117367 -50 553;5334367291751 -50 552;13603263059725 -5\
    1 551;8977019130249 -51 550;4508660207891 -51 549;2772211296491 -49 548;5321040513617 -50 547;\
    10478656066995 -51 546;3874709541371 -51 545;-818185219199 -51 544;1046450210139 -48 543;20893\
    45838921 -51 542;-8948258205279 -51 541;7505784525913 -51 540;-304673105861 -47 539;-197895730\
    33329 -51 538;-1174001776159 -49 537;-4348671074341 -51 536;-400431636095 -50 535;-45945777608\
    63 -51 534;-16162336720607 -50 533;-3738153632855 -49 532;-10418868041295 -51 531;223882173359\
    7 -50 530;-73293954401 -50 529;2179022014049 -50 528;-1411041973793 -51 527;-10276419238853 -5\
    1 526;-3077672825753 -51 525;-253775573467 -48 524;3931170328655 -50 523;-3459513195021 -50 52\
    2;802629179673 -51 521;-6114162041223 -51 520;-824968266575 -50 519;-8875210853025 -51 518;-50\
    95026695795 -50 517;6213086473709 -51 516;-7067417671055 -51 515;-211779854647 -49 514;1209880\
    348935 -51 513;-3806386223683 -51 512;-535151326299 -51 511;1379078183153 -49 510;-24048675032\
    91 -50 509;-1170437600567 -50 508;1226201880207 -50 507;2773044636561 -49 506;10014307088133 -\
    51 505;338321387681 -51 504;2332016004873 -49 503;-113071905291 -47 502;-11218094080995 -51 50\
    1;653232324693 -49 500;-477253785229 -49 499;-1334375296227 -50 498;-3624972993695 -51 497;-35\
    65716502933 -50 496;1539655796121 -49 495;476364166855 -47 494;-1162099562167 -50 493;96744816\
    63859 -51 492;6206185027389 -51 491;-4838503659615 -51 490;-1895550798165 -49 489;-10194585170\
    75 -50 488;931227531 -47 487;17195130997231 -51 486;4793784752035 -50 485;-6849228204495 -51 4\
    84;-1319032172767 -50 483;-207770320997 -50 482;-3260411985691 -50 481;1103706112133 -48 480;4\
    589090237779 -50 479;-11212952231225 -51 478;980170647753 -49 477;7914362123801 -51 476;268328\
    4637751 -51 475;-8430911667759 -51 474;2677943776623 -51 473;1733268030689 -49 472;-1034652007\
    3727 -51 471;10853083084043 -51 470;-5501939173591 -50 469;1189749161189 -49 468;644351628501 \
    -50 467;2474661083207 -49 466;-786919862159 -50 377;8898980112189 -51 279"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-2103303826245 -51 27030391858663424;\
    758053076797 -51 27030391856566272;-5467609688679 -51 27030391850303488;-4514195722597 -5\
    1 27030391848206336;13274404823151 -51 27030391728636416;-622269934035 -50 270303917139886\
    08;-97318003127 -50 27030323413910016;1791155178551 -50 27030323411812864;-12373952751155 \
    -51 27030323407622144;-3918558877 -47 27030323405524992;8312136858149 -51 2703032313921536\
    0;8724454528231 -51 27030323139186688;6058076476587 -50 27030323137118208;154449998819 -5\
    1 27030323137089536;-42594299591 -50 27030323130826752;376170702585 -51 27030323128729600;\
    -5869971611933 -51 27030323009159680;124085239511 -51 27030323002871808;-5787843355025 -5\
    1 27030322994511872;5768522417545 -50 27030318850539520;-1560876197927 -50 270303188484423\
    68;13451030322821 -51 27030318844219392;3316500051803 -51 27030318842122240;-796435234609 \
    -50 27030318835859456;1986034183043 -50 27030318833762304;-2564695749301 -51 2703031869954\
    4576;1633598521099 -50 27025993950593024;-4080494825595 -50 27025993948467200;-97244463442\
    5 -49 27025993940107264;-21248291776031 -51 27025993818472448;-7398728816427 -51 270259938\
    16375296;5355143453579 -51 27025993814278144;-12474748403183 -51 27025993814249472;3002465\
    436443 -51 27025993812152320;-517478962937 -46 27025993810055168;8711907118663 -50 2702599\
    3805889536;3923313132635 -51 27025993803792384;1763832366451 -51 27025993801695232;8915865\
    172005 -51 27025993747140608;-1674952003747 -48 27025993742946304;75868546875 -47 27025993\
    738780672;7969794130123 -51 27025993734586368;7155523122869 -51 27025993671671808;-7364003\
    311581 -50 27025993667477504;-873582573019 -51 27025925499523072;2439136435009 -51 2702592\
    5497425920;1010082411791 -51 27025925367402496;-1388906322619 -48 27025925365305344;-61889\
    84658675 -51 27025925363208192;3321028791259 -50 27025925361111040;737221689961 -49 270259\
    25359013888;587471956207 -47 27025925231116288;694739283489 -51 27025925229019136;27972039\
    93 -51 27025925228990464;641521250911 -50 27025925224824832;-2346398199461 -50 27025925224\
    796160;-946556153563 -51 27025925220630528;-6082930001329 -50 27025925098995712;3565248690\
    341 -50 27025925096898560;7701525321755 -51 27025925094801408;-6933134966485 -51 270259250\
    94772736;-2296647617175 -51 27025925092704256;2559226479695 -51 27025925092675584;-2167711\
    427595 -51 27025925090607104;-1563000895459 -51 27025925090578432;-1281330650117 -48 27025\
    925086412800;-86331522337 -45 27025925084315648;-149146332363 -50 27025925082218496;-13351\
    02691015 -48 27025925027663872;5532107886249 -51 27025925023469568;-2926727367667 -49 2702\
    5925019303936;9375355219 -40 27025925015109632;7413196158489 -51 27025924960555008;-752746\
    7223585 -51 27025924956360704;93629144709 -47 27025924952195072;4972731634051 -51 27025924\
    948000768;-6525547046953 -49 27025920936148992;-3443083425395 -50 27025920934023168;-11142\
    193547 -44 27025920925663232;-2569452122751 -48 27025920804028416;785693372131 -51 2702592\
    0801931264;-3539810120447 -49 27025920799834112;-7556482239845 -50 27025920799805440;31265\
    50988061 -51 27025920797708288;3964725870165 -51 27025920795611136;-3371555627189 -49 2702\
    5920791445504;1245180197823 -48 27025920789348352;-1404780184979 -50 27025920787251200;983\
    2252849339 -51 27025920657227776;5257894727025 -51 27025920653033472;-4111628255995 -49 27\
    023794860228608;-80715812613 -51 27023794858102784;-12121595174807 -51 27023794856005632;-\
    166524835597 -51 27023794849742848;10507552202529 -51 27023794847645696;3931170328655 -50 \
    27023794726010880;802629179673 -51 27023794721816576;6639293146373 -51 27023794721787904;-\
    3459513195021 -50 27023794719690752;-6114162041223 -51 27023794717593600;-109635931 -34 27\
    023794713427968;-824968266575 -50 27023794711330816;-5095026695795 -50 27023794709233664;3\
    885800743793 -51 27023794646319104;6213086473709 -51 27023794642124800;4988640818979 -50 2\
    7023657689681920;13603263059725 -51 27023657687584768;4508660207891 -51 27023657685487616;\
    -7067417671055 -51 27023657555464192;4220933901975 -50 27023657551269888;1379078183153 -4\
    9 27023657547075584;5321040513617 -50 27023657421275136;10478656066995 -51 270236574191779\
    84;18385423249077 -51 27023657419149312;-818185219199 -51 27023657417080832;5334367291751 \
    -50 27023657417052160;3874709541371 -51 27023657412886528;1209880348935 -51 27023657412857\
    856;2089345838921 -51 27023657410789376;7505784525913 -51 27023657408692224;-608645774281\
    1 -50 27023657349943296;-211779854647 -49 27023657345748992;1046450210139 -48 270236573415\
    83360;-1170437600567 -50 27023657287057408;1226201880207 -50 27023657282863104;15736691173\
    67 -50 27023657282834432;2773044636561 -49 27023657278668800;-3806386223683 -51 2702365727\
    8640128;-4304968408799 -50 27023657274474496;10014307088133 -51 27023657272377344;23320160\
    04873 -49 27023657270280192;2772211296491 -49 27023657215725568;-2404867503291 -50 2702365\
    7211531264;-304673105861 -47 27023657207365632;-113071905291 -47 27023657203171328;-197895\
    73033329 -51 27023648831340544;-1174001776159 -49 27023648829214720;-16162336720607 -50 27\
    023648827117568;-10418868041295 -51 27023648820854784;-1411041973793 -51 27023648818757632\
    \x3b-11218094080995 -51 27023648697122816;653232324693 -49 27023648692928512;-40043163609\
    5 -50 27023648692899840;-1334375296227 -50 27023648688705536;-1819505228667 -49 2702364868\
    4539904;476364166855 -47 27023648680345600;-3077672825753 -51 27023648617431040;9674481663\
    859 -51 27023648613236736;-12420706852275 -51 27022695208062976;-1019458517075 -50 2702269\
    5205965824;17210030637727 -51 27022695199703040;4793784752035 -50 27022695197605888;-68492\
    28204495 -51 27022695130497024;-11212952231225 -51 27022145720684544;7914362123801 -51 270\
    22145718587392;-1319032172767 -50 27022145651478528;-8430911667759 -51 27022145452277760;-\
    207770320997 -50 27022145452249088;1733268030689 -49 27022145450180608;1103706112133 -48 2\
    7022145450151936;10853083084043 -51 27022145448083456;-5501939173591 -50 27022145443889152\
    \x3b644351628501 -50 27022145441792000;-786919862159 -50 27022145383043072;-3260411985691 \
    -50 22518270944875008;2677943776623 -51 22518270944871424;-4594577760863 -51 2251827094487\
    0976;-477253785229 -49 22518270944870920;-4348671074341 -51 22518270944870913;458909023777\
    9 -50 22518270942777856;-10346520073727 -51 22518270942774272;-3624972993695 -51 225182709\
    42773824;-3738153632855 -49 22518270942773761;1189749161189 -49 22518270938587136;98017064\
    7753 -49 22518270938583552;5258333606291 -50 22518270938583048;2238821733597 -50 225182709\
    38583041;2474661083207 -49 22518270936489984;2683284637751 -51 22518270936486400;-11620995\
    62167 -50 22518270936485952;-10276419238853 -51 22518270936485889;8898980112189 -51 225182\
    70869377536;6206185027389 -51 22518270869377088;-253775573467 -48 22518270869377025"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 11 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ)
    orbit (11 : Fin 339) 11 328 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (11 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (11 : Fin 339) 11 64 264 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (11 : Fin
      339) 75 64 200 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (11 : Fin
      339) 139 64 136 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (11 : Fin
      339) 203 64 72 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (11 : Fin
      339) 267 64 8 (by decide)]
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

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows011Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows012Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 12 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "39642502743305 -52 667;238659\
    5874899 -51 469;-4327454431143 -51 668;3793134436951 -50 669;5058350958521 -51 672;-442640\
    5423565 -49 673;-12264754718533 -51 670;1209225592867 -51 671;-1485803027349 -50 672;59419\
    86263995 -51 673;948098684649 -50 280;-2373178399921 -50 378;5802945570205 -50 676;5619225\
    767955 -51 677;3063353986673 -49 674;2029860903153 -50 675;-3271896360985 -51 676;35591747\
    0365 -51 677;-4799664350019 -51 482;509101558377 -48 679;693647389201 -49 480;-58798306093\
    03 -50 678;-393965031857 -47 482;90446910273 -51 679;1332550929179 -51 680;-6157609854505 \
    -51 681;3570120654467 -50 683;-5602729936429 -51 682;5898588990861 -50 683;-2144872029805 \
    -49 684;187834792165 -47 686;6153316566487 -51 685;11878184836881 -51 686;-945988848139 -4\
    9 687;-2300769942193 -51 721;1192722564381 -51 722;-1715367174507 -50 725;-12482167533201 \
    -51 726;-7415926925833 -50 723;-420991611221 -49 724;16550265766719 -51 727;161769443667 -\
    45 728;-517160913405 -48 731;6157572763825 -51 732;-15199833884563 -51 729;9026092879223 -\
    51 730;2181078820291 -51 733;5054931356981 -49 734;-8094149781753 -50 735;-6690108787629 -\
    51 736;-1832756939115 -50 738;3100251227329 -48 737;-4032237377759 -50 739;11751567299979 \
    -51 740;5821761985841 -50 742;7386208009591 -51 741;-13977937861741 -51 743;-816216089733\
    3 -51 744;-27537913247 -50 745;2079266908535 -49 747;503126695651 -47 746;2561553712467 -4\
    9 748;-472247727839 -50 750;6698366341047 -50 749"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (12 : Fin 339) 12 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (12 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (12 : Fin 339)) 4503599627370496 true 12 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-7942282619303 -50 751;1161167548\
    779 -50 752;1230078573877 -50 753;-3493123081785 -50 754;2326802475175 -49 756;2210815523375 -\
    51 755;4486197665457 -51 757;142288461971 -49 758;-195775810323 -47 760;-18048590591911 -51 75\
    9;-2092929174609 -49 761;-5079597717333 -50 762;-1303967019431 -48 763;794477639109 -50 688;11\
    212400284965 -51 689;10972217119361 -51 692;7228271762733 -51 693;-2249142655447 -49 690;-5348\
    192675775 -51 691;-395608227203 -47 692;-1864996764583 -48 693;11170792949039 -51 696;-2645009\
    108197 -50 697;-136455940957 -46 694;-6131759989707 -51 695;-3969365687727 -50 696;10417694267\
    17 -47 697;-1147922703575 -51 698;4677343230631 -50 699;409951942131 -48 701;2402101963409 -4\
    9 700;-6812788434159 -50 701;2046317403761 -49 702;-839669548899 -48 704;-1688618269903 -49 70\
    3;974093138995 -47 704;-2798589436787 -51 705;-17257291661 -48 706;-1572837931731 -51 708;9481\
    46771393 -49 707;-590283555401 -49 708;-3946336166611 -51 710;10840866393137 -51 709;139658488\
    8167 -49 710;-1870870350427 -49 711;-6994521874855 -50 712;-1372190567867 -51 713;186920466427\
    55 -51 715;-808903452403 -48 714;147698414055 -44 715;-18381294029999 -51 716;-2689632238679 -\
    51 718;4117168166299 -51 717;-13008757104319 -51 718;-9329131071571 -51 719;-7944647661837 -5\
    1 720;1307053886995 -51 764;77215344761 -47 766;-8528373588323 -51 765;3488330313769 -49 767;3\
    721880029355 -51 769;-149669016137 -50 768;-3436643384971 -50 770;-8214901218987 -51 772"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (12 : Fin 339) 76 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (12 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (12 : Fin 339)) 4503599627370496 true 76 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-4315475076197 -51 771;556469\
    5589391 -51 773;-378770519623 -49 775;-1164245187769 -51 774;-2657069772605 -51 776;-86875\
    80888683 -51 777;75455669455 -50 779;-10318521063235 -51 778;-2706734452799 -51 780;-17035\
    54164973 -50 782;-5719024965405 -51 781;-4110703643141 -51 783;-9912989332111 -51 785;6981\
    660914231 -50 784;-6567901910463 -51 786;-9247071222063 -51 788;-1198966617061 -50 787;-77\
    7890888401 -51 789;-2654591608281 -49 790;-1463908349865 -50 792;-3066579842389 -49 791;52\
    22723556033 -51 793;4557503982815 -51 795;3573138469651 -51 794;-4670751521093 -51 796;203\
    3103752733 -48 797;-107083767687 -50 799;6439667879449 -51 798;2463156722633 -49 800;-6057\
    434569163 -50 801;1210067071355 -49 803;837557602483 -49 802;-5736723966159 -51 721;-17709\
    00810915 -49 722;-6521015972971 -51 727;12651133964989 -51 728;-852992849087 -48 723;98650\
    23974535 -51 724;3420506336161 -49 725;-11341089930779 -51 726;12515741098599 -51 733;1353\
    6734464087 -51 734;-2614423895603 -50 729;-3698186883901 -51 730;-1645879511895 -51 731;-3\
    444705293783 -49 732;-6103137597325 -51 735;370413696187 -47 736;-6462735389723 -51 739;-8\
    8948121383 -49 737;9587373657671 -51 738;-3915759614403 -50 740;7407900871401 -51 743;-229\
    1987661 -40 741;274863520729 -48 742;-15440659025029 -51 744;459069989383 -51 745;-6308877\
    520065 -50 748;6255439946257 -51 746;-5467806511581 -50 747;1557469301193 -48 751;-6789268\
    968043 -51 749;-3468639891643 -49 750;-3758262475457 -51 752"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (12 : Fin 339) 140 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (12 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (12 : Fin 339)) 4503599627370496 true 140 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-42685007371 -45 753;47517823\
    44145 -50 754;-1418963391431 -50 757;-6200932552285 -50 755;23630216417 -47 756;-173379704\
    395 -47 758;-3208960388259 -50 761;-697010671533 -50 759;954089825621 -48 760;391203186023\
    1 -50 762;2561914665739 -50 763;5034951385181 -51 804;2199355012443 -48 806;-660379827743\
    9 -51 805;1363689940335 -51 806;558520253339 -50 808;12099889257839 -51 807;-1557424177079\
    7 -51 808;2132977422903 -51 809;-9145027128617 -51 809;-423697279211 -49 810;-691264317133\
    7 -51 812;-5882985369405 -51 811;16190881678543 -51 812;4598496934381 -51 813;-44772654172\
    57 -51 815;3362221152469 -50 814;4200654320087 -50 815;-9101619029905 -51 816;280489935823\
    5 -51 816;-18022734218571 -51 817;8107938946039 -51 819;1178384405003 -51 818;-79755369068\
    3 -49 819;1861168701145 -48 821;-2387483439143 -49 820;-13961167768547 -51 821;-6710336668\
    01 -49 822;-21488657080557 -51 823;123300869717 -49 823;-14890544405101 -51 824;4181519712\
    131 -51 826;3717327499469 -51 825;-2718975064725 -50 826;-192525390443 -47 827;-1208728424\
    825 -49 829;-4248728523641 -51 828;-3171370621927 -49 829;-2534945591313 -51 830;-14251712\
    91137 -51 831;12272474399189 -51 831;-482601415749 -51 764;10888922855223 -51 767;81312650\
    20099 -51 765;3708967591675 -51 766;-8466828904459 -50 770;-21235816294701 -51 768;2738511\
    284809 -50 769;-9133919538711 -50 771;-2586364750855 -50 772;-9722114488387 -51 773;105206\
    48975677 -51 776;-8217416122217 -50 774;8344091148789 -51 775"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (12 : Fin 339) 204 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (12 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (12 : Fin 339)) 4503599627370496 true 204 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "108422647353 -51 777;436399031375\
    7 -50 780;1703366412207 -49 778;-2120950109193 -51 779;847002768951 -49 781;5801754012451 -51 \
    782;17254349629269 -51 783;400668365139 -48 786;-1604266159515 -50 784;6397874145885 -51 785;-\
    586519221271 -49 789;1071655345177 -50 787;-219575864819 -48 788;842124259249 -48 790;-4087383\
    992835 -50 791;-14108351391253 -51 792;13702696261533 -51 793;-1495079482351 -49 796;-48272428\
    34513 -51 794;1530326937257 -50 795;-3387064694685 -51 797;8442026122501 -51 800;152707992835\
    1 -48 798;1730992493517 -51 799;-11457490513389 -51 801;4488173625689 -51 802;-5316427483969 -\
    50 803;6599631131149 -51 832;-817876376025 -49 834;-12591780771989 -51 833;321389891279 -51 83\
    4;-1097228750947 -51 836;-11291749621969 -51 835;712541671973 -48 836;2944245414845 -51 838;90\
    08802031597 -51 837;13282835786651 -51 838;-1826323256773 -51 839;5679779725415 -50 841;138437\
    79796573 -51 840;3213153398735 -51 841;-3263219068751 -50 842;101727593437 -47 844;22517943926\
    601 -51 843;6448808000287 -51 844;-2002264413 -49 846;657536252795 -48 845;228495013373 -48 84\
    6;-4947966892861 -50 847;2623586381457 -50 849;-18560025538581 -51 848;956343745945 -51 849;-1\
    70284843155 -50 851;-314418944477 -49 850;-5423974261607 -50 851;52557740717 -50 852;800460993\
    2331 -51 854;12720730111135 -51 853;19673273850689 -51 854;-923480653749 -50 855;-490916622254\
    7 -50 857;-1027391532379 -48 856;249625144497 -46 857;-17788501043541 -51 858"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (12 : Fin 339) 268 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (12 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (12 : Fin 339)) 4503599627370496 true 268 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "8748747301757 -51 860;-5808130881\
    43 -48 859;8728175159697 -51 860;2524514008781 -50 861;-1025388419979 -48 863;7999866325223 -5\
    1 862;12921530526175 -51 863"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (12 : Fin 339) 332 7 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (12 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (12 : Fin 339)) 4503599627370496 true 332 7 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "4718423166343 -51 863;799\
    9866325223 -51 862;2524514008781 -50 861;8738461230727 -50 860;-580813088143 -48 859;-1778\
    8501043541 -51 858;-915163910595 -50 857;-1027391532379 -48 856;-923480653749 -50 855;6919\
    470945755 -49 854;12720730111135 -51 853;52557740717 -50 852;-2797129552381 -49 851;-31441\
    8944477 -49 850;6203516508859 -51 849;-18560025538581 -51 848;-4947966892861 -50 847;45498\
    7762333 -49 846;657536252795 -48 845;8076449495279 -51 844;22517943926601 -51 843;-3263219\
    068751 -50 842;14572712849565 -51 841;13843779796573 -51 840;-1826323256773 -51 839;202838\
    5150187 -48 838;9008802031597 -51 837;4603104624837 -51 836;-11291749621969 -51 835;-29501\
    15612821 -51 834;-12591780771989 -51 833;6599631131149 -51 832;2711825777013 -49 831;-2534\
    945591313 -51 830;-136878095211 -44 829;-4248728523641 -51 828;-192525390443 -47 827;-1256\
    430417319 -51 826;3717327499469 -51 825;-14890544405101 -51 824;-20995453601689 -51 823;-6\
    71033666801 -49 822;928181840613 -51 821;-2387483439143 -49 820;4917724183307 -51 819;1178\
    384405003 -51 818;-18022734218571 -51 817;-3148359835835 -50 816;3924043222917 -51 815;336\
    2221152469 -50 814;4598496934381 -51 813;4639119253603 -50 812;-5882985369405 -51 811;-423\
    697279211 -49 810;-3506024852857 -50 809;-14457201264119 -51 808;12099889257839 -51 807;18\
    958530039879 -51 806;-6603798277439 -51 805;5034951385181 -51 804;-2896293341259 -50 803;7\
    838404035621 -51 802;-23572359651715 -51 801;18294653013033 -51 800;1516824958143 -51 799;\
    18656307306257 -51 798;12877765327179 -51 797;-10651069450497 -51 796;7618157857329 -51 79\
    5;-627052182431 -50 794;9462709908783 -50 793;-17036168090983 -51 792;-10220543677613 -50 \
    791;-970343089783 -49 790;-3123967773485 -51 789;-11003678140615 -51 788;-31827817971 -48 \
    787;-3362554989351 -51 786;-1757557593113 -50 785;1344348688679 -48 784;821477874133 -47 7\
    83;2394645682505 -51 782;-2331013889601 -51 781;6021246174715 -51 780;-1970038770283 -51 7\
    79;-3505055414407 -51 778;-4289579120665 -50 777;15358553131 -42 776;6829009070297 -51 775\
    \x3b-17599077432203 -51 774;-1039354724749 -49 773;-13387630720697 -51 772;-2258331415361\
    9 -51 771;-5951736144715 -49 770;9198902598973 -51 769;-21535154326975 -51 768;24842244110\
    299 -51 767;4944413107851 -51 766;-12409642757 -46 765;412226235623 -50 764;-265395341198\
    5 -50 763;-583782928551 -49 762;-7394818737477 -50 761;562538204975 -48 760;-1944261193497\
    7 -51 759;-551230355609 -49 758;1648270882595 -51 757;2421323340843 -49 756;-1019104958119\
    5 -51 755;157332407795 -47 754;-135841661995 -50 753;-1435927377899 -51 752;-171240541453\
    1 -50 751;-7409527511125 -50 750;6607463714051 -51 749;-1185770095131 -50 748;-13092726945\
    11 -50 747;14305467076673 -51 746;403994162889 -51 745;-11801409961181 -50 744;-1642509247\
    585 -49 743;6921216068757 -50 742;2692217279863 -51 741;3920048071173 -51 740;-14527210145\
    241 -51 739;5921859779441 -51 738;6111554333275 -49 737;-763489648637 -51 736;-22291437160\
    831 -51 735;33756459892011 -51 734;7348409959445 -50 733;-7621248411307 -51 732;-578316681\
    9135 -51 731;2663952997661 -50 730;-20428681675769 -51 729;23004378359677 -51 728;25073124\
    48437 -49 727;-5955814365995 -49 726;5125645497815 -50 725;8181057529651 -51 724;-10827898\
    322181 -50 723;-5890880679279 -51 722;-62792921159 -44 721;-7944647661837 -51 720;-9329131\
    071571 -51 719;-7849194671499 -50 718;4117168166299 -51 717;-18381294029999 -51 716;375974\
    43641795 -51 715;-808903452403 -48 714;-1372190567867 -51 713;-6994521874855 -50 712;-1870\
    870350427 -49 711;1640003386057 -51 710;10840866393137 -51 709;-3933972153335 -51 708;9481\
    46771393 -49 707;-17257291661 -48 706;-2798589436787 -51 705;1108516729091 -48 704;-168861\
    8269903 -49 703;2046317403761 -49 702;-5172980665635 -50 701;2402101963409 -49 700;4677343\
    230631 -50 699;-1147922703575 -51 698;5689146305539 -50 697;3232061573585 -51 696;-6131759\
    989707 -51 695;-136455940957 -46 694;-7691702353931 -51 693;4642485484113 -51 692;-5348192\
    675775 -51 691;-2249142655447 -49 690;11212400284965 -51 689;794477639109 -50 688;-9459888\
    48139 -49 687;14883541511521 -51 686;6153316566487 -51 685;-2144872029805 -49 684;59179435\
    2833 -46 683;-5602729936429 -51 682;-6157609854505 -51 681;1332550929179 -51 680;416325937\
    7289 -51 679;-5879830609303 -50 678;373446452395 -47 677;8333994779425 -51 676;20298609031\
    53 -50 675;3063353986673 -49 674;-11763635430265 -51 673;2086744903823 -51 672;12092255928\
    67 -51 671;-12264754718533 -51 670;3793134436951 -50 669;-4327454431143 -51 668;3964250274\
    3305 -52 667;-11103104859731 -51 482;693647389201 -49 480;2386595874899 -51 469;-237317839\
    9921 -50 378;948098684649 -50 280"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "8738461230727 -50 16776268;-580813088\
    143 -48 16776267;4718423166343 -51 16776264;7999866325223 -51 16776263;-915163910595 -50 1\
    6776259;-1027391532379 -48 16776258;2524514008781 -50 16776231;-923480653749 -50 16776226;\
    -17788501043541 -51 16776194;-2797129552381 -49 16775244;-314418944477 -49 16775243;691947\
    0945755 -49 16775240;12720730111135 -51 16775239;6203516508859 -51 16775235;-1856002553858\
    1 -51 16775234;52557740717 -50 16775207;-4947966892861 -50 16775202;8076449495279 -51 1671\
    0732;22517943926601 -51 16710731;454987762333 -49 16710728;657536252795 -48 16710727;14572\
    712849565 -51 16710723;13843779796573 -51 16710722;-1826323256773 -51 16710690;-3263219068\
    751 -50 16710658;4603104624837 -51 16709708;-11291749621969 -51 16709707;2028385150187 -4\
    8 16709704;9008802031597 -51 16709703;-2950115612821 -51 16709699;-12591780771989 -51 1670\
    9698;6599631131149 -51 16709666;-4248728523641 -51 16252045;-136878095211 -44 16252043;271\
    1825777013 -49 16252039;-2534945591313 -51 16252038;3717327499469 -51 16252036;18294653013\
    033 -51 16251978;-4275761724375 -51 16251976;13247355670939 -50 16251975;-23572359651715 -\
    51 16251974;-1488437483477 -48 16251972;7618157857329 -51 16251971;-627052182431 -50 16251\
    970;-14890544405101 -51 16251909;-192525390443 -47 16251908;31803185144745 -51 16251906;-2\
    0995453601689 -51 16250027;-2387483439143 -49 16250026;928181840613 -51 16250023;-67103366\
    6801 -49 16250022;1178384405003 -51 16250021;-17036168090983 -51 16249932;-10220543677613 \
    -50 16249931;-3123967773485 -51 16249930;-11003678140615 -51 16249928;-31827817971 -48 162\
    49927;-970343089783 -49 16249926;388792298489 -49 16249925;-1757557593113 -50 16249923;134\
    4348688679 -48 16249922;-18022734218571 -51 16249861;821477874133 -47 16249858;33622211524\
    69 -50 16186509;3924043222917 -51 16186507;-3148359835835 -50 16186503;-5882985369405 -51 \
    16186500;6021246174715 -51 16186442;212303456111 -50 16186440;-729508663001 -48 16186439;8\
    570908855139 -50 16186436;6829009070297 -51 16186435;-17599077432203 -51 16186434;-4236972\
    79211 -49 16186373;4598496934381 -51 16186372;-6368288570163 -50 16186370;-3506024852857 -\
    50 16184491;12099889257839 -51 16184490;-14457201264119 -51 16184487;-6603798277439 -51 16\
    184485;-13387630720697 -51 16184396;-22583314153619 -51 16184395;-5951736144715 -49 161843\
    94;9198902598973 -51 16184392;-21535154326975 -51 16184391;21900387075089 -50 16184389;494\
    4413107851 -51 16184387;-12409642757 -46 16184386;5034951385181 -51 16184325;412226235623 \
    -50 16184322;22195345627797 -51 15727688;3353361620079 -51 15727687;2524514008781 -50 1572\
    7686;-915163910595 -50 15727683;-1027391532379 -48 15727682;-19635462351039 -51 15727618;6\
    919470945755 -49 15725644;12720730111135 -51 15725643;-2797129552381 -49 15725640;-3144189\
    44477 -49 15725639;52557740717 -50 15725638;6203516508859 -51 15725635;-18560025538581 -5\
    1 15725634;-4947966892861 -50 15725570;9896400544611 -51 15662152;27778233948961 -51 15662\
    151;14572712849565 -51 15662147;13843779796573 -51 15662146;-8352761394275 -51 15662082;20\
    28385150187 -48 15660108;9008802031597 -51 15660107;4603104624837 -51 15660104;-1129174962\
    1969 -51 15660103;-2950115612821 -51 15660099;-12591780771989 -51 15660098;6599631131149 -\
    51 15660034;-2653953411985 -50 8125579;-7394818737477 -50 8125578;-19442611934977 -51 8125\
    577;562538204975 -48 8125575;-583782928551 -49 8125574;1648270882595 -51 8125573;-10191049\
    581195 -51 8125572;-7944647661837 -51 8125515;-7849194671499 -50 8125513;4117168166299 -5\
    1 8125511;-9329131071571 -51 8125510;47282737005167 -51 8125508;-808903452403 -48 8125506;\
    -551230355609 -49 8125476;-18381294029999 -51 8125474;157332407795 -47 8125444;-1372190567\
    867 -51 8125442;-135841661995 -50 8123531;-1712405414531 -50 8123530;6607463714051 -51 812\
    3529;-7409527511125 -50 8123527;-1435927377899 -51 8123526;-1185770095131 -50 8123525;1430\
    5467076673 -51 8123524;-6994521874855 -50 8123467;1640003386057 -51 8123465;1084086639313\
    7 -51 8123463;-1870870350427 -49 8123462;-6552517542357 -51 8123460;948146771393 -49 81234\
    58;403994162889 -51 8123396;-17257291661 -48 8123394;-11801409961181 -50 8060043;-16425092\
    47585 -49 8060042;2692217279863 -51 8060041;6921216068757 -50 8060039;-14527210145241 -51 \
    8060037;6111554333275 -49 8060036;-2798589436787 -51 8059979;1108516729091 -48 8059977;-16\
    88618269903 -49 8059975;-4424101551829 -51 8059972;2402101963409 -49 8059970;392004807117\
    3 -51 8059940;2046317403761 -49 8059938;-763489648637 -51 8059908;4677343230631 -50 805990\
    6;-22291437160831 -51 8057995;33756459892011 -51 8057994;2663952997661 -50 8057993;-762124\
    8411307 -51 8057991;23004378359677 -51 8057989;8181057529651 -51 8057988;-1147922703575 -5\
    1 8057931;5689146305539 -50 8057929;-6131759989707 -51 8057927;-31514959817911 -51 8057924\
    \x3b-5348192675775 -51 8057922;-5890880679279 -51 8057860;11212400284965 -51 8057858;27118\
    25777013 -49 7339147;-4248728523641 -51 7339145;-136878095211 -44 7339143;-2534945591313 -\
    51 7339142;3717327499469 -51 7339140;-2896293341259 -50 7339084;7838404035621 -51 7339083;\
    18294653013033 -51 7339081;1516824958143 -51 7339080;18656307306257 -51 7339079;-235723596\
    51715 -51 7339078;-1488437483477 -48 7339076;7618157857329 -51 7339075;-627052182431 -50 7\
    339074;-192525390443 -47 7339044;12877765327179 -51 7339042;-14890544405101 -51 7339012;94\
    62709908783 -50 7339010;-20995453601689 -51 7337099;-2387483439143 -49 7337097;92818184061\
    3 -51 7337095;-671033666801 -49 7337094;1178384405003 -51 7337092;-17036168090983 -51 7337\
    036;-10220543677613 -50 7337035;-3123967773485 -51 7337033;-11003678140615 -51 7337032;-31\
    827817971 -48 7337031;-970343089783 -49 7337030;388792298489 -49 7337028;-1757557593113 -5\
    0 7337027;1344348688679 -48 7337026;-18022734218571 -51 7336964;821477874133 -47 7336962;-\
    3148359835835 -50 7273611;3362221152469 -50 7273609;3924043222917 -51 7273607;-58829853694\
    05 -51 7273604;2394645682505 -51 7273548;-2331013889601 -51 7273547;6021246174715 -51 7273\
    545;-1970038770283 -51 7273544;-3505055414407 -51 7273543;8570908855139 -50 7273540;682900\
    9070297 -51 7273539;-17599077432203 -51 7273538;4598496934381 -51 7273508;-4289579120665 -\
    50 7273506;-423697279211 -49 7273476;-1039354724749 -49 7273474;-3506024852857 -50 7271563\
    \x3b12099889257839 -51 7271561;-14457201264119 -51 7271559;-6603798277439 -51 7271556;-133\
    87630720697 -51 7271500;-22583314153619 -51 7271499;-5951736144715 -49 7271497;91989025989\
    73 -51 7271496;-21535154326975 -51 7271495;21900387075089 -50 7271492;4944413107851 -51 72\
    71491;-12409642757 -46 7271490;5034951385181 -51 7271428;412226235623 -50 7271426;14883541\
    511521 -51 4062313;6153316566487 -51 4062312;-945988848139 -49 4062310;591794352833 -46 40\
    62308;-5602729936429 -51 4062307;-2144872029805 -49 4062243;-6157609854505 -51 4062211;416\
    3259377289 -51 4060265;-5879830609303 -50 4060264;373446452395 -47 4060260;2029860903153 -\
    50 4060259;1332550929179 -51 4060232;-2373178399921 -50 4060163;-11763635430265 -51 399677\
    7;1209225592867 -51 3996776;-4327454431143 -51 3996772;39642502743305 -52 3996771;37931344\
    36951 -50 3996707;-2653953411985 -50 3144811;-7394818737477 -50 3144809;-19442611934977 -5\
    1 3144808;541293481399 -49 3144806;1648270882595 -51 3144804;-10191049581195 -51 3144803;-\
    7944647661837 -51 3144747;-7849194671499 -50 3144744;-9329131071571 -51 3144743;4117168166\
    299 -51 3144742;45077815582731 -51 3144739;-18381294029999 -51 3144738;-808903452403 -48 3\
    144737;157332407795 -47 3144707;-1372190567867 -51 3144705;-135841661995 -50 3140715;-1712\
    405414531 -50 3140713;6607463714051 -51 3140712;-1435927377899 -51 3140711;-7409527511125 \
    -50 3140710;-1185770095131 -50 3140708;14305467076673 -51 3140707;-6994521874855 -50 31406\
    51;1640003386057 -51 3140648;-1870870350427 -49 3140647;10840866393137 -51 3140646;-655251\
    7542357 -51 3140643;948146771393 -49 3140641;403994162889 -51 3140611;-17257291661 -48 314\
    0609;-11801409961181 -50 3013739;-1642509247585 -49 3013737;2692217279863 -51 3013736;6921\
    216068757 -50 3013734;-14527210145241 -51 3013732;6111554333275 -49 3013731;3920048071173 \
    -51 3013699;-2798589436787 -51 3013675;1108516729091 -48 3013672;-1688618269903 -49 301367\
    0;-4424101551829 -51 3013667;2046317403761 -49 3013666;2402101963409 -49 3013665;-76348964\
    8637 -51 3013635;4677343230631 -50 3013633;-22291437160831 -51 3009643;33756459892011 -51 \
    3009641;2663952997661 -50 3009640;-7621248411307 -51 3009638;23004378359677 -51 3009636;81\
    81057529651 -51 3009635;-1147922703575 -51 3009579;5689146305539 -50 3009576;-613175998970\
    7 -51 3009574;-31514959817911 -51 3009571;-5348192675775 -51 3009569;-5890880679279 -51 30\
    09539;11212400284965 -51 3009537;11099586118965 -51 1047591;6153316566487 -51 1047590;2589\
    482792859 -49 1047586;-5602729936429 -51 1047585;-6157609854505 -51 1047553;1332550929179 \
    -51 1031209;4163259377289 -51 1031207;-5879830609303 -50 1031206;373446452395 -47 1031202;\
    2029860903153 -50 1031201;-2373178399921 -50 1031169;-11763635430265 -51 523303;1209225592\
    867 -51 523302;3793134436951 -50 523300;-4327454431143 -51 523298;39642502743305 -52 52329\
    7;2086744903823 -51 27022145452277760;-11103104859731 -51 27022145452249088;3232061573585 \
    -51 27022145452245504;-5783166819135 -51 27022145452245056;7348409959445 -50 2702214545224\
    5000;-12264754718533 -51 27022145450180608;693647389201 -49 27022145450151936;-13645594095\
    7 -46 27022145450148352;-20428681675769 -51 27022145450147848;2386595874899 -51 2702214544\
    3889152;8333994779425 -51 27022145443860480;14893776479743 -51 27022145443856448;250731244\
    8437 -49 27022145443856392;3063353986673 -49 27022145441763328;-2249142655447 -49 27022145\
    441759744;-10827898322181 -50 27022145441759240;948098684649 -50 27022145374654464;7944776\
    39109 -50 27022145374650880;-62792921159 -44 27022145374650376"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 12 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ)
    orbit (12 : Fin 339) 12 327 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (12 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (12 : Fin 339) 12 64 263 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (12 : Fin
      339) 76 64 199 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (12 : Fin
      339) 140 64 135 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (12 : Fin
      339) 204 64 71 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (12 : Fin
      339) 268 64 7 (by decide)]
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

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows012Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows013Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 13 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "15460728926037 -51 466;-10976\
    501413621 -51 467;128574683591 -46 470;-457016903507 -49 473;1677345354117 -51 474;-503908\
    7776189 -51 473;316642318369 -50 474;-817657633913 -49 471;-2071748945067 -49 472;-3790687\
    207473 -51 279;-2006510396623 -51 377;1715657810473 -50 477;-3746782556695 -51 478;-364645\
    634905 -49 477;-3302901886527 -51 478;-412560284189 -49 475;-857461819045 -49 476;20534475\
    27037 -50 481;-10316287300169 -51 482;2949918586385 -51 481;5853813466715 -50 482;-1591773\
    492629 -51 479;-4814423323355 -51 480;1802264207761 -51 483;-1731111018515 -51 484;5043471\
    559473 -51 486;-1310763599763 -48 486;2508113805443 -50 485;-1670982611803 -49 487;-204377\
    05103117 -51 489;-3424120143253 -50 489;14219822880989 -51 488;1758291252285 -51 490;16150\
    28484157 -50 524;-1516661114847 -50 525;2441779174725 -51 528;4386943643 -41 529;-67845188\
    76485 -51 530;14824747381365 -51 531;103514798807 -45 526;11170823389423 -51 527;-18533560\
    35191 -51 534;4351256795063 -51 535;185343449755 -50 536;2792359255513 -50 537;-6698675677\
    35 -51 532;1612668803667 -49 533;746241920541 -48 538;2324885172473 -50 539;-376241787759 \
    -50 541;-9713322579161 -51 542;-208427558391 -49 540;-6628075628869 -51 543;-182175030071\
    5 -50 545;770384795233 -49 546;550242178371 -47 544;5685368646635 -51 547;-1798306581037 -\
    51 548;2722587668107 -51 550;-4009219119673 -51 551;797106664937 -51 549;13281445639809 -5\
    1 553;5800157971651 -51 554;8480625782605 -51 552"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (13 : Fin 339) 13 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (13 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (13 : Fin 339)) 4503599627370496 true 13 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-252815441027 -47 555;-423358\
    9914639 -51 556;-7131205377631 -51 557;2173520113295 -50 559;2077213694173 -51 560;1065029\
    0956103 -51 558;-1169444731319 -51 561;-1941766230217 -51 563;2895980000613 -51 564;-43781\
    08828623 -51 562;-238303927573 -46 565;-7167738561817 -51 566;-283620871389 -47 524;296124\
    6598601 -50 525;-1451360582307 -51 530;-6979796692153 -51 531;-410424377991 -51 528;-14979\
    649458203 -51 529;8926891835441 -51 526;946423291127 -50 527;-368876164585 -51 536;4458795\
    2901 -48 537;7805148418937 -51 534;5945969150881 -51 535;-13091623629927 -51 532;585521571\
    2325 -51 533;9171772636605 -51 538;-3111843667323 -51 539;259380967831 -51 542;21786037966\
    87 -49 541;-3134089398007 -50 540;-2344530723851 -51 543;-5714100725209 -51 546;3394480353\
    53 -50 545;-55651327813 -48 544;-6541991702151 -51 547;-243430709351 -50 548;-228582628326\
    1 -49 551;1513687257221 -51 550;-2110164067697 -50 549;11362164186055 -51 554;-13513599735\
    81 -50 553;-289004984599 -50 552;4618841595151 -51 555;-22406808543 -47 556;-613545028370\
    5 -51 557;-1035113840027 -51 560;49152425847 -47 559;1724897414549 -50 558;-7516051361711 \
    -51 561;-73426459765 -45 564;-3653956941419 -51 563;-8254310854313 -51 562;-6663113665331 \
    -50 565;13878392736741 -51 566;-1219959583275 -50 607;256427955865 -47 609;1086098610457 -\
    49 609;-5914368013069 -51 608;2715335611111 -50 611;9903356645723 -51 611;1066529835667 -5\
    0 610;-275282665857 -51 612;-131301177935 -48 612"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (13 : Fin 339) 77 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (13 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (13 : Fin 339)) 4503599627370496 true 77 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-43621013599 -44 613;-1956625\
    144189 -49 615;2336082427 -44 615;1687722759017 -49 614;-1572442686415 -50 616;-2692307160\
    111 -50 618;-3515373090141 -49 618;-11396067350153 -51 617;-8166258180123 -51 619;-4501515\
    513585 -51 619;-644352344279 -50 620;5866935411469 -51 622;-2979245361279 -51 622;-1132159\
    3858653 -51 621;10468918128335 -51 624;-4660677595841 -51 624;-2305205439353 -49 623;10289\
    490015723 -51 625;503712356847 -50 626;-1079992134371 -50 626;2788465013033 -49 627;-25584\
    83826163 -51 629;3001246863093 -50 629;-5581680733717 -50 628;-3974921019901 -51 630;48381\
    94698695 -51 632;1360195169355 -49 632;-1830010259015 -51 631;3031641803877 -50 633;205318\
    141371 -47 634;-670655799089 -49 634;348879669479 -46 491;-1549658446299 -50 492;394596145\
    8409 -51 495;7142048303551 -50 496;5954262853209 -51 495;-867016221 -40 496;-951015291862\
    7 -51 493;3216436384381 -50 494;6817830330933 -51 499;2390725367853 -50 500;-989573098354\
    1 -51 499;-363940868417 -51 500;-90189543149 -47 497;880229410107 -51 498;-4461569241381 -\
    49 501;4131743531543 -51 502;805950126719 -49 504;-816877461777 -50 504;-4509187324901 -5\
    0 503;602093636193 -48 505;413565794383 -51 507;3720650622713 -51 507;10856448138735 -51 5\
    06;1566435561097 -51 508;8019240049913 -51 509;1936090421353 -51 511;-4100438388601 -50 51\
    1;3786710119569 -51 510;-175816424865 -48 513;-493223746359 -49 513;-701361332149 -51 512;\
    -5660269336875 -51 514;457041673777 -48 515"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (13 : Fin 339) 141 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (13 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (13 : Fin 339)) 4503599627370496 true 141 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "9848342936129 -51 516;13755054707\
    7 -51 518;-84462565301 -46 518;-4975905193139 -51 517;-394449400065 -47 519;4951593196523 -50 \
    521;-867316899527 -51 521;-15953746917 -51 520;851867382003 -51 522;9481222292747 -51 523;6078\
    519376617 -51 567;-1435607186017 -50 569;-597313907261 -47 570;-93456816855 -49 568;2266792160\
    545 -50 572;87669407599 -43 573;739113369933 -51 571;-166119964127 -46 575;2581462552183 -51 5\
    74;1005203261019 -50 576;-613003430097 -51 578;439506168077 -48 579;-36286605339 -49 577;87701\
    49075035 -51 580;-1010830563023 -49 582;2532681983877 -50 583;710662284337 -49 581;59894515100\
    43 -51 585;6262811597437 -50 584;-4181908678209 -50 586;-2022473760563 -49 588;1483359282253 -\
    49 589;-721781207431 -48 587;3623680120623 -50 591;4137656670291 -50 592;413948002811 -51 590;\
    -8485766819543 -50 593;655202916865 -50 595;2019229186973 -49 594;3276828058559 -49 596;207731\
    8611699 -50 598;5711181381 -50 599;157830572091 -50 597;7382440402489 -51 600;-17333480642055 \
    -51 602;223502793041 -51 603;-1791936989113 -51 601;-1771446410975 -50 604;-1430545402889 -50 \
    606;-624414120285 -49 605;3618737522663 -51 567;-7180939897705 -51 570;-1087673606383 -50 569;\
    -1410811740415 -49 568;-1868743212235 -48 573;-1558007841317 -50 572;527777191119 -49 571;6795\
    279962047 -51 575;-9577733914027 -51 574;8386757936009 -51 576;-521280564431 -50 579;217011148\
    2855 -51 578;-7024869819067 -51 577;10845273265225 -51 580"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (13 : Fin 339) 205 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (13 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (13 : Fin 339)) 4503599627370496 true 205 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "370779648663 -49 583;10089889\
    226171 -51 582;-13628749225743 -51 581;-231160181557 -50 585;-7405224379731 -51 584;-86760\
    85582201 -51 586;2054106667443 -49 589;28249572531 -51 588;-300430942343 -48 587;444481594\
    0607 -51 592;387643726799 -48 591;1285680442067 -49 590;6504183947559 -51 593;89059953232\
    9 -51 595;-246767196315 -49 594;7829882778669 -51 596;-2220058615619 -51 599;188843543280\
    5 -51 598;1911816530337 -49 597;315973451073 -48 600;-11933339428657 -51 603;945843497431 \
    -50 602;5792940706561 -51 601;-14694511579651 -51 604;2015906474173 -50 606;-574725254277\
    5 -51 605;335197672351 -48 635;-5635120538251 -51 637;1579154978545 -49 637;-867005200518\
    7 -51 636;743675266745 -49 639;-13612860607857 -51 639;209299150489 -50 638;2396542831741 \
    -50 641;10401547769017 -51 641;-5019595152233 -50 640;21685227549123 -51 642;-155985926585\
    5 -51 644;-3102035066843 -51 644;-5501213836945 -51 643;-1155768464551 -51 645;10946238682\
    773 -51 647;-2086980304457 -51 647;-4676490009515 -51 646;4114313142447 -50 649;-689673590\
    569 -50 649;68214666661 -44 648;5056147752481 -50 650;-3150142352199 -51 652;103169542593\
    3 -49 652;-2331379416151 -51 651;11558518457845 -51 654;-809627922569 -49 654;176495119481\
    5 -50 653;-1675972088415 -48 655;7852194516487 -51 657;5591477353009 -51 657;294246089587\
    1 -50 656;-3312735249385 -51 658;-1145356333991 -50 660;-279340467301 -51 660;96083535672\
    9 -48 659;-7885079493793 -51 661;-931588332903 -49 663"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (13 : Fin 339) 269 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (13 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (13 : Fin 339)) 4503599627370496 true 269 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "-635261273131 -47 663;50701613954\
    9 -48 662;1066663211045 -49 664;3907880021901 -51 666;-190938229769 -50 666;423483473981 -50 6\
    65"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (13 : Fin 339) 333 6 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (13 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (13 : Fin 339)) 4503599627370496 true 333 6 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "3526003562363 -51 666;423\
    483473981 -50 665;1066663211045 -49 664;-3472633425427 -49 663;507016139549 -48 662;-78850\
    79493793 -51 661;-2570053135283 -51 660;960835356729 -48 659;-3312735249385 -51 658;168045\
    8983687 -48 657;2942460895871 -50 656;-1675972088415 -48 655;8320006767569 -51 654;1764951\
    194815 -50 653;976639351533 -51 652;-2331379416151 -51 651;5056147752481 -50 650;171231977\
    5939 -49 649;68214666661 -44 648;2214814594579 -49 647;-4676490009515 -51 646;-11557684645\
    51 -51 645;-2330947166349 -50 644;-5501213836945 -51 643;21685227549123 -51 642;1519463343\
    2499 -51 641;-5019595152233 -50 640;-10638159540877 -51 639;209299150489 -50 638;681499375\
    929 -51 637;-8670052005187 -51 636;335197672351 -48 635;150616766395 -49 634;303164180387\
    7 -50 633;10278975376115 -51 632;-1830010259015 -51 631;-3974921019901 -51 630;34440099000\
    23 -51 629;-5581680733717 -50 628;2788465013033 -49 627;-144069944381 -48 626;102894900157\
    23 -51 625;2904120266247 -50 624;-2305205439353 -49 623;1443845025095 -50 622;-11321593858\
    653 -51 621;-644352344279 -50 620;-3166943423427 -49 619;-9723053340393 -50 618;-113960673\
    50153 -51 617;-1572442686415 -50 616;-1881870506525 -49 615;1687722759017 -49 614;-4362101\
    3599 -44 613;-1325692089337 -51 612;15334027867945 -51 611;1066529835667 -50 610;211181043\
    3917 -49 609;-5914368013069 -51 608;-1219959583275 -50 607;146340267821 -48 606;-824490902\
    3915 -51 605;-18237404401601 -51 604;-365932394863 -46 603;-15441793647193 -51 602;5001254\
    64681 -48 601;9910228011073 -51 600;-2208636252857 -51 599;6043072656203 -51 598;398146363\
    2765 -50 597;20937195012905 -51 596;2201005366059 -51 595;886230995329 -48 594;-1046734969\
    1527 -51 593;12720129281189 -51 592;5174255027819 -50 591;5556669771079 -51 590;690911318\
    3 -40 589;-8061645469721 -51 588;-511106074887 -47 587;-17039902938619 -51 586;55271311469\
    29 -51 585;5120398815143 -51 584;3274241281203 -50 583;6046566974079 -51 582;-107861000883\
    95 -51 581;4903855585065 -49 580;1236744107877 -50 579;778554026379 -50 578;-717001624042\
    3 -51 577;10397164458047 -51 576;1479441109983 -51 575;-1749067840461 -49 574;93667783093\
    3 -48 573;177196079807 -48 572;2850222134409 -51 571;-16737962413881 -51 570;-15770504952\
    5 -46 569;-752134278635 -48 568;606078556205 -47 567;1677663543731 -49 566;-1047597650649\
    9 -50 565;-1803313424347 -51 564;-1398930792909 -49 563;-1579052460367 -48 562;-4342748046\
    515 -50 561;521049927073 -50 560;2566739520071 -50 559;14100085785201 -51 558;-16583319576\
    67 -48 557;-4592098851327 -51 556;573794538719 -51 555;8581161078853 -50 554;1057872569264\
    7 -51 553;7902615813407 -51 552;-13152524252717 -51 551;264767182833 -47 550;-342322147045\
    7 -51 549;-2285167999739 -51 548;-214155763879 -49 547;-2632561544277 -51 546;-74115113268\
    1 -49 545;1044833028929 -48 544;-560787897045 -47 543;-4726970805665 -50 542;398096580561\
    5 -50 541;-3550944514789 -50 540;1537926677623 -51 539;15141708000933 -51 538;297071106711\
    7 -50 537;1810734925 -51 536;1287153243243 -48 535;2975896191873 -50 534;12305890926993 -5\
    1 533;-6880745598831 -50 532;1961237672303 -49 531;-1029484932349 -48 530;-10487419167771 \
    -51 529;1015677398367 -50 528;13063669971677 -51 527;15551838959089 -51 526;722292741877 -\
    49 525;-653938486955 -50 524;9481222292747 -51 523;851867382003 -51 522;9035869493519 -51 \
    521;-15953746917 -51 520;-394449400065 -47 519;-2565251542555 -51 518;-4975905193139 -51 5\
    17;9848342936129 -51 516;457041673777 -48 515;-5660269336875 -51 514;-844856596089 -49 513\
    \x3b-701361332149 -51 512;-6264786355849 -51 511;3786710119569 -51 510;8019240049913 -51 5\
    09;1566435561097 -51 508;516777052137 -48 507;10856448138735 -51 506;602093636193 -48 505;\
    795022791661 -50 504;-4509187324901 -50 503;4131743531543 -51 502;-4461569241381 -49 501;4\
    417509867289 -51 500;-48092197697 -45 499;880229410107 -51 498;-90189543149 -47 497;625422\
    3693247 -50 496;4950112155809 -50 495;3216436384381 -50 494;-9510152918627 -51 493;-154965\
    8446299 -50 492;348879669479 -46 491;1758291252285 -51 490;-27285945389623 -51 489;1421982\
    2880989 -51 488;-1670982611803 -49 487;-5442637238631 -51 486;2508113805443 -50 485;-17311\
    11018515 -51 484;1802264207761 -51 483;1391339633261 -51 482;7056813640459 -51 481;-481442\
    3323355 -51 480;-1591773492629 -51 479;-3524842221611 -50 478;986366540663 -50 477;-857461\
    819045 -49 476;-412560284189 -49 475;2310629990855 -51 474;-6867155390217 -51 473;-2071748\
    945067 -49 472;-817657633913 -49 471;128574683591 -46 470;-10976501413621 -51 467;15460728\
    926037 -51 466;-2006510396623 -51 377;-3790687207473 -51 279"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-10364530139345 -51 27030391858663424\
    \x3b2451548032177 -50 27030391856566272;-2570053135283 -51 27030391850303488;960835356729 \
    -48 27030391848206336;1066663211045 -49 27030391728636416;-5598907371589 -50 2703039171398\
    8608;1680458983687 -48 27030323413910016;2942460895871 -50 27030323411812864;976639351533 \
    -51 27030323407622144;-2331379416151 -51 27030323405524992;1963567185259 -48 2703032313921\
    5360;8320006767569 -51 27030323139186688;4054987323093 -51 27030323137118208;176495119481\
    5 -50 27030323137089536;-2330947166349 -50 27030323130826752;-5501213836945 -51 2703032312\
    8729600;-1675972088415 -48 27030323009159680;5056147752481 -50 27030323002871808;513236477\
    1143 -49 27030322994511872;15194633432499 -51 27030318850539520;-5019595152233 -50 2703031\
    8848442368;-10638159540877 -51 27030318844219392;209299150489 -50 27030318842122240;681499\
    375929 -51 27030318835859456;-8670052005187 -51 27030318833762304;335197672351 -48 2703031\
    8699544576;150616766395 -49 27025993950593024;-1830010259015 -51 27025993948467200;-558168\
    0733717 -50 27025993940107264;146340267821 -48 27025993818472448;-8244909023915 -51 270259\
    93816375296;-365932394863 -46 27025993814278144;10278975376115 -51 27025993814249472;-1544\
    1793647193 -51 27025993812152320;500125464681 -48 27025993810055168;617686823583 -50 27025\
    993805889536;6043072656203 -51 27025993803792384;3981463632765 -50 27025993801695232;30316\
    41803877 -50 27025993747140608;-18237404401601 -51 27025993742946304;-3974921019901 -51 27\
    025993738780672;9910228011073 -51 27025993734586368;2788465013033 -49 27025993671671808;20\
    937195012905 -51 27025993667477504;-144069944381 -48 27025925499523072;-11321593858653 -5\
    1 27025925497425920;2201005366059 -51 27025925367402496;886230995329 -48 27025925365305344\
    \x3b8518776924487 -50 27025925363208192;-8061645469721 -51 27025925361111040;-51110607488\
    7 -47 27025925359013888;-3166943423427 -49 27025925231116288;-11396067350153 -51 270259252\
    29019136;-2305205439353 -49 27025925228990464;-9723053340393 -50 27025925224824832;1272012\
    9281189 -51 27025925224796160;1687722759017 -49 27025925220630528;5527131146929 -51 270259\
    25098995712;5120398815143 -51 27025925096898560;3274241281203 -50 27025925094801408;290412\
    0266247 -50 27025925094772736;6046566974079 -51 27025925092704256;5174255027819 -50 270259\
    25092675584;-10786100088395 -51 27025925090607104;5556669771079 -51 27025925090578432;-252\
    6996905173 -50 27025925086412800;778554026379 -50 27025925084315648;-7170016240423 -51 270\
    25925082218496;10289490015723 -51 27025925027663872;-10467349691527 -51 27025925023469568;\
    -1572442686415 -50 27025925019303936;4903855585065 -49 27025925015109632;-644352344279 -5\
    0 27025924960555008;-17039902938619 -51 27025924956360704;-43621013599 -44 270259249521950\
    72;10397164458047 -51 27025924948000768;-1325692089337 -51 27025920936148992;106652983566\
    7 -50 27025920934023168;-5914368013069 -51 27025920925663232;1479441109983 -51 27025920804\
    028416;-1749067840461 -49 27025920801931264;936677830933 -48 27025920799834112;15334027867\
    945 -51 27025920799805440;177196079807 -48 27025920797708288;2850222134409 -51 27025920795\
    611136;-8290720678213 -51 27025920791445504;-157705049525 -46 27025920789348352;-752134278\
    635 -48 27025920787251200;-1219959583275 -50 27025920657227776;606078556205 -47 2702592065\
    3033472;1677663543731 -49 27023794860228608;-1803313424347 -51 27023794858102784;-15790524\
    60367 -48 27023794856005632;521049927073 -50 27023794849742848;14100085785201 -51 27023794\
    847645696;9481222292747 -51 27023794726010880;9035869493519 -51 27023794721816576;-1327383\
    8092317 -50 27023794721787904;851867382003 -51 27023794719690752;-15953746917 -51 27023794\
    717593600;-6117268595443 -51 27023794713427968;-394449400065 -47 27023794711330816;-497590\
    5193139 -51 27023794709233664;-1658331957667 -48 27023794646319104;9848342936129 -51 27023\
    794642124800;-4592098851327 -51 27023657689681920;-13152524252717 -51 27023657687584768;-3\
    423221470457 -51 27023657685487616;457041673777 -48 27023657555464192;-2028511430521 -51 2\
    7023657551269888;3786710119569 -51 27023657547075584;-214155763879 -49 27023657421275136;-\
    2632561544277 -51 27023657419177984;8581161078853 -50 27023657419149312;1044833028929 -48 \
    27023657417080832;7902615813407 -51 27023657417052160;-741151132681 -49 27023657412886528;\
    -844856596089 -49 27023657412857856;-4726970805665 -50 27023657410789376;-3550944514789 -5\
    0 27023657408692224;573794538719 -51 27023657349943296;-5660269336875 -51 2702365734574899\
    2;-560787897045 -47 27023657341583360;1566435561097 -51 27023657287057408;516777052137 -4\
    8 27023657282863104;10578725692647 -51 27023657282834432;10856448138735 -51 27023657278668\
    800;-701361332149 -51 27023657278640128;1193997149319 -48 27023657274474496;602093636193 -\
    48 27023657272377344;-4509187324901 -50 27023657270280192;-2285167999739 -51 2702365721572\
    5568;8019240049913 -51 27023657211531264;1537926677623 -51 27023657207365632;413174353154\
    3 -51 27023657203171328;15141708000933 -51 27023648831340544;2970711067117 -50 27023648829\
    214720;12305890926993 -51 27023648827117568;1961237672303 -49 27023648820854784;1306366997\
    1677 -51 27023648818757632;-4461569241381 -49 27023648697122816;4417509867289 -51 27023648\
    692928512;1287153243243 -48 27023648692899840;880229410107 -51 27023648688705536;202102821\
    8723 -51 27023648684539904;3216436384381 -50 27023648680345600;722292741877 -49 2702364861\
    7431040;-1549658446299 -50 27023648613236736;-12763827068669 -50 27022695208062976;1421982\
    2880989 -51 27022695205965824;-12126567685843 -51 27022695199703040;2508113805443 -50 2702\
    2695197605888;-1731111018515 -51 27022695130497024;-3524842221611 -50 27022145720684544;-8\
    57461819045 -49 27022145718587392;1802264207761 -51 27022145651478528;2310629990855 -51 27\
    022145452277760;1391339633261 -51 27022145452249088;-2071748945067 -49 27022145450180608;-\
    4814423323355 -51 27022145450151936;128574683591 -46 27022145448083456;-10976501413621 -5\
    1 27022145441792000;-2006510396623 -51 27022145383043072;7056813640459 -51 225182709448750\
    08;-6867155390217 -51 22518270944871424;2975896191873 -50 22518270944870976;-48092197697 -\
    45 22518270944870920;1810734925 -51 22518270944870913;-1591773492629 -51 22518270942777856\
    \x3b-817657633913 -49 22518270942774272;-90189543149 -47 22518270942773824;-6880745598831 \
    -50 22518270942773761;986366540663 -50 22518270938583552;11651932723 -41 22518270938583048\
    \x3b-1029484932349 -48 22518270938583041;15460728926037 -51 22518270936489984;-41256028418\
    9 -49 22518270936486400;-9510152918627 -51 22518270936485952;15551838959089 -51 2251827093\
    6485889;-3790687207473 -51 22518270869377536;348879669479 -46 22518270869377088;-653938486\
    955 -50 22518270869377025"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 13 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ)
    orbit (13 : Fin 339) 13 326 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (13 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (13 : Fin 339) 13 64 262 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (13 : Fin
      339) 77 64 198 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (13 : Fin
      339) 141 64 134 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (13 : Fin
      339) 205 64 70 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (13 : Fin
      339) 269 64 6 (by decide)]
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

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows013Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows016Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 16 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "6027163713521 -50 956;-8168348474\
    183 -51 957;-12148858630785 -51 958;-640077589177 -47 959;-5577624833449 -50 958;-25499154185\
    3 -46 959;-6341239792491 -51 277;8588020614463 -51 375;1338500541639 -51 960;-4779654853533 -5\
    1 961;459087924493 -47 962;9832474200335 -51 963;-57589431701 -44 962;3974590587143 -51 963;22\
    64724136101 -51 475;2800750196245 -51 674;6044349523181 -51 477;1186951301751 -51 676;-2823297\
    098033 -50 477;718391207895 -49 676;17643899346907 -51 867;759699720685 -48 964;-20189647027 -\
    43 965;-3057594651253 -50 966;-336374737125 -48 966;2107749444173 -51 967;1056722900757 -50 96\
    8;345054219971 -46 969;94397741517 -48 969;-1072484599137 -50 970;-5953110153061 -51 971;-3854\
    752972991 -51 972;-48084793665 -45 973;-3411432007249 -49 974;639403846951 -48 975;-8752417877\
    81 -51 976;1053475514361 -49 975;2130873990093 -51 976;-2539404890823 -51 977;9541572435057 -5\
    0 978;-2409416830019 -50 979;750961891073 -48 980;375265264671 -49 979;1223295116921 -50 980;3\
    52591693 -39 981;1570258797511 -50 982;-4549314375955 -51 983;1198038122075 -51 984;-389913401\
    4693 -51 984;-256506929481 -50 985;1826909504535 -49 986;-2020945576773 -50 987;-262464291342\
    7 -51 987;-2065317748077 -48 988;428577682383 -48 989;-3903316971863 -51 990;5345794440901 -5\
    0 991;2532091066755 -49 991;1708060783337 -49 992;1174244603157 -50 993;-425433144335 -46 993;\
    -4370014878783 -51 994;2861747880769 -51 995;2072334648939 -51 996"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (16 : Fin 339) 16 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (16 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (16 : Fin 339)) 4503599627370496 true 16 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-92631487535 -45 997;27362648\
    76349 -51 998;965980955767 -49 998;-2081948857905 -51 999;8903733793751 -51 1000;-15177821\
    90943 -50 1001;-369900221227 -48 1001;-3512633893533 -51 1002;753144176183 -48 1003;472142\
    853155 -50 1004;-189887725053 -49 1005;-4026065498519 -51 1006;-14971693684845 -51 1007;-3\
    736869397431 -50 1008;4442130069543 -51 1009;-4788220382847 -51 1010;6198326002325 -51 101\
    1;4643831055121 -50 1012;1731370873785 -50 1013;1947864378819 -50 1014;3622637342163 -50 1\
    015;-169586963745 -50 1016;5989988595803 -51 1017;-8253156599965 -51 1018;2987560309331 -5\
    1 1019;2290031527843 -51 1020;-1792801835359 -51 1021;-6674521017263 -50 1022;-5485793649 \
    -47 1023;-400941793879 -50 1024;11971945713917 -51 1025;1961990389265 -50 1026;56226030785\
    75 -51 1027;-5401621354713 -51 1028;3436871394843 -51 1029;-3071310950645 -51 1030;3263742\
    152751 -50 1031;-639298600229 -50 1032;259932785543 -49 1033;-1058892875723 -50 1034;-2998\
    175032077 -50 1035;-2992861798217 -50 1036;858059908983 -49 1037;8197942318745 -51 1038;88\
    29142434901 -51 1039;1393070535239 -51 1040;-3759360406597 -50 1041;628480451571 -50 1042;\
    -1859055936617 -51 1043;3490830690419 -51 1044;17396903940801 -51 1045;-4737643295753 -49 \
    1046;1734179343615 -51 1047;10940996979331 -51 1048;13528009221783 -51 1049;-441085630521\
    9 -50 1050;850259309617 -51 1051;-6319607112569 -51 1052;1225033721387 -48 1053;6552925448\
    19 -50 1054;-5164839702083 -51 1055;-84748520239 -46 1056;-1815460643911 -49 1057;-1371609\
    105697 -51 1058"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (16 : Fin 339) 80 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (16 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (16 : Fin 339)) 4503599627370496 true 80 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-5665608872077 -51 1059;-17486240\
    94633 -51 1060;1822782773207 -49 1061;200428101811 -51 1062;-4603988071733 -51 1063;-759216551\
    573 -51 1064;8441753581369 -50 1065;201134520411 -51 1066;-5259865556177 -51 1067;329323139326\
    9 -50 1068;-16246384329145 -51 1069;-3427486279107 -51 1070;-539097119591 -49 1071;-8287538468\
    75 -50 1072;-2280743761673 -51 1073;121676652621 -46 1074;-4652743889817 -50 1075;-41945460250\
    81 -51 1076;145373392147 -49 1077;-5584894763155 -51 1078;193249919593 -47 1079;1135982190768\
    7 -51 1080;-5098973740347 -50 1081;-920940469543 -51 1082;-1592500129703 -50 1083;-28808961538\
    97 -50 1084;3030942736669 -50 1085;-1485780031501 -50 1086;-30658915409 -49 1004;168301276313\
    1 -49 1005;-3253894084825 -50 1006;895314413545 -50 1007;-625264619789 -48 1010;-175352000035 \
    -47 1011;1761427337269 -51 1008;-3482803798607 -49 1009;10853944937403 -51 1012;3704247368797 \
    -50 1013;-3792464189825 -50 1016;-2816055028815 -51 1017;189819312823 -48 1014;-5682325205739 \
    -51 1015;4557583664111 -50 1018;4152381982101 -50 1019;-943099038899 -50 1020;191849444639 -5\
    1 1022;-126483824275 -47 1021;-6431570276753 -51 1023;-7167358137083 -51 1024;-157259478697 -5\
    0 1026;-7238465656413 -51 1025;251125884445 -49 1027;4918684749255 -51 1028;2111671916153 -49 \
    1029;439188825125 -50 1031;-13436355011127 -51 1030;3917854616557 -50 1032;-5421809690239 -51 \
    1034;3936952228607 -51 1033;994552901279 -50 1035;6712040558533 -51 1036;-6537133471223 -51 10\
    37;1697624728937 -51 1038;3551746778249 -51 1040"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (16 : Fin 339) 144 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (16 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (16 : Fin 339)) 4503599627370496 true 144 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "2367641061539 -51 1039;-149920617\
    9851 -51 1041;646842691611 -51 1042;-1370074157095 -51 1044;-660822713809 -50 1043;13306968379\
    45 -50 1045;-417088792679 -50 1046;8051037512039 -51 1047;9994005496919 -51 1048;-128772626163\
    91 -51 1050;9076598833407 -51 1049;-6755127045835 -51 1051;1247917005147 -50 1053;-7169363422\
    5 -47 1052;-1579484066983 -51 1054;3450086235053 -50 1055;-8593934264205 -51 1056;97564075959\
    3 -51 1057;-2057085112555 -50 1059;122805114055 -47 1058;-3825973353465 -50 1060;-73572948650\
    5 -49 1061;8086331703967 -51 1063;-2995398558965 -51 1062;-1370978394607 -49 1064;-17671360399\
    19 -50 1065;-1062386451227 -49 1066;2529538861205 -51 1067;-875026478975 -51 1069;-61718545247\
    47 -50 1068;3382609023657 -51 1070;9348769432519 -51 1072;-4543120824465 -50 1071;145135612139\
    09 -51 1073;-7170445568441 -51 1074;-4700651447243 -51 1075;-2980882405661 -49 1076;154965226\
    3 -40 1077;-4603893605973 -51 1079;-1228584555 -49 1078;1144815253451 -50 1080;-2631022761083 \
    -49 1081;5682883387097 -51 1083;-2313115571047 -50 1082;-3498699586283 -51 1084;6650293882397 \
    -51 1085;588527368651 -50 1086;1345987724737 -49 1087;-497690214993 -51 1088;-4498087246715 -5\
    1 1089;-7849702812081 -51 1089;-2495789619363 -50 1090;3260653123209 -51 1091;211865582553 -4\
    7 1091;-500990141061 -51 1092;4545875769899 -51 1092;-3388616976413 -51 1093;-3053380601997 -5\
    1 1094;466581070667 -51 1095;2712662685371 -51 1095;-866894496641 -48 1096;-244999189505 -49 1\
    097;-7282087534041 -51 1098;270100243535 -49 1098"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (16 : Fin 339) 208 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (16 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (16 : Fin 339)) 4503599627370496 true 208 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "2146177264689 -51 1099;-958993622\
    01 -47 1099;-2835294356353 -50 1100;-362401607799 -51 1101;-10296913786553 -51 1102;4900751845\
    897 -50 1102;-1848086815049 -50 1103;14315281393 -44 1104;-3601118632123 -51 1104;579909942746\
    1 -51 1105;384892082381 -51 1106;-1557867657995 -48 1106;-1129844319269 -51 1107;152476478146\
    7 -50 1108;91084412885 -50 1109;-1112870142685 -51 1109;-1650754331507 -49 1110;1310839850829 \
    -50 1111;737254689031 -49 1112;-2112816269905 -51 1112;-906816895903 -48 1113;-2963203049507 -\
    50 1114;-4285173243577 -51 1114;668491271183 -50 1115;-2307338141689 -49 1116;4351954092137 -5\
    1 1117;3245144180451 -50 1117;5249999902785 -51 1118;-10046219453 -51 1119;4991564671107 -50 1\
    119;10545012613417 -51 1120;-421555831095 -47 1121;-2512108476339 -50 1121;233103581363 -47 11\
    22;2268737844513 -51 1123;7709755502063 -51 1124;187483153485 -47 1124;1940139226261 -50 1125;\
    2665833879863 -51 1126;8370769658935 -51 1127;1037989600697 -50 1127;2497971299973 -51 1128;-1\
    79446410225 -48 1129;779172880841 -50 1129;1449349843705 -50 1130;-1882905433195 -50 1131;-126\
    1526584477 -51 1132;-10994337872723 -51 1132;4968484072901 -50 1133;-4233719375933 -51 1134;-3\
    476342164121 -50 1134;-3849709085615 -51 1135;-528114354175 -50 1136;1438123134297 -51 1137;96\
    74055703485 -51 1137;-1283354807899 -50 1138;-921589901511 -51 1139;-1899282224025 -50 1140;-3\
    997579530941 -51 1140;12523852925969 -51 1141;437048923425 -49 1142;-2064414474913 -51 1143;-4\
    221592611965 -50 1143;107688576767 -51 1144"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (16 : Fin 339) 272 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (16 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (16 : Fin 339)) 4503599627370496 true 272 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "2006283569435 -51 1145;3065093786\
    141 -51 1146;4555400499307 -51 1146"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (16 : Fin 339) 336 3 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (16 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (16 : Fin 339)) 4503599627370496 true 336 3 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "952561785681 -48 1146;200\
    6283569435 -51 1145;107688576767 -51 1144;-10507599698843 -51 1143;437048923425 -49 1142;1\
    2523852925969 -51 1141;-7796143978991 -51 1140;-921589901511 -51 1139;-1283354807899 -50 1\
    138;5556089418891 -50 1137;-528114354175 -50 1136;-3849709085615 -51 1135;-11186403704175 \
    -51 1134;4968484072901 -50 1133;-765991528575 -47 1132;-1882905433195 -50 1131;14493498437\
    05 -50 1130;61387239941 -50 1129;2497971299973 -51 1128;10446748860329 -51 1127;2665833879\
    863 -51 1126;1940139226261 -50 1125;10709485957823 -51 1124;2268737844513 -51 1123;2331035\
    81363 -47 1122;-5884555125099 -50 1121;10545012613417 -51 1120;9973083122761 -51 1119;5249\
    999902785 -51 1118;10842242453039 -51 1117;-2307338141689 -49 1116;668491271183 -50 1115;-\
    10211579342591 -51 1114;-906816895903 -48 1113;836202486219 -51 1112;1310839850829 -50 111\
    1;-1650754331507 -49 1110;-930701316915 -51 1109;1524764781467 -50 1108;-1129844319269 -5\
    1 1107;-12078049181579 -51 1106;5799099427461 -51 1105;-1768762613819 -51 1104;-1848086815\
    049 -50 1103;-495410094759 -51 1102;-362401607799 -51 1101;-2835294356353 -50 1100;6117874\
    69473 -51 1099;-6201686559901 -51 1098;-244999189505 -49 1097;-866894496641 -48 1096;15896\
    21878019 -50 1095;-3053380601997 -51 1094;-3388616976413 -51 1093;2022442814419 -50 1092;6\
    650502444057 -51 1091;-2495789619363 -50 1090;-3086947514699 -49 1089;-497690214993 -51 10\
    88;1345987724737 -49 1087;-448626331425 -49 1086;12712179355735 -51 1085;-9260491894077 -5\
    1 1084;2497883127691 -51 1083;-5547171611637 -51 1082;-10361019262513 -50 1081;13649452414\
    589 -51 1080;-1511894892485 -51 1079;-5589809101375 -51 1078;938795350803 -49 1077;-161180\
    75647725 -51 1076;-14006139226877 -51 1075;-3276792684569 -51 1074;3058204363059 -49 1073;\
    7691261738769 -51 1072;-5621315063647 -50 1071;-22438627725 -50 1070;-2140176351015 -48 10\
    69;-1439311565739 -49 1068;-682581673743 -49 1067;-4048411284497 -51 1066;3337308770725 -4\
    9 1065;-6243130130001 -51 1064;1741171816117 -50 1063;-1397485228577 -50 1062;54352664335\
    1 -48 1061;-9400570801563 -51 1060;-9779779097187 -51 1059;593272719183 -51 1058;-62862018\
    16051 -51 1057;-11305886911853 -51 1056;1735332768023 -51 1055;-268898977345 -51 1054;6148\
    051890695 -50 1053;-7466705260169 -51 1052;-2952433868109 -50 1051;-21698975226829 -51 105\
    0;11302304027595 -50 1049;10467501238125 -50 1048;4892608427827 -50 1047;-9892375384185 -5\
    0 1046;20058297616691 -51 1045;530189133331 -49 1044;-3180701364235 -51 1043;190380359475\
    3 -51 1042;-9017926993045 -51 1041;309051082093 -47 1040;1399597937055 -48 1039;4947783523\
    841 -50 1038;-3104893835291 -51 1037;726316962099 -51 1036;-1001811065399 -49 1035;-753959\
    5441685 -51 1034;4976683370779 -51 1033;409819502041 -47 1032;925732744469 -48 1031;-41269\
    16490443 -49 1030;11883559059455 -51 1029;-241468302729 -50 1028;6627106616355 -51 1027;22\
    5591363821 -47 1026;147921251797 -46 1025;-7969241724841 -51 1024;-6519342975137 -51 1023;\
    -13157192589887 -51 1022;-3816543023759 -51 1021;403833450045 -51 1020;11292324273533 -51 \
    1019;862010728257 -51 1018;793483391747 -49 1017;-1981025576785 -49 1016;1562949478587 -5\
    1 1015;2707141630111 -50 1014;2717809121291 -49 1013;20141607047645 -51 1012;339269400176\
    5 -51 1011;-9790337341159 -51 1010;-9489085124885 -51 1009;-5712311457593 -51 1008;-131810\
    64857755 -51 1007;-10533853668169 -51 1006;746562519039 -48 1005;410825022337 -50 1004;753\
    144176183 -48 1003;-3512633893533 -51 1002;-2997383075851 -50 1001;8903733793751 -51 1000;\
    -2081948857905 -51 999;6600188699417 -51 998;-92631487535 -45 997;2072334648939 -51 996;28\
    61747880769 -51 995;-4370014878783 -51 994;-5632685706203 -50 993;1708060783337 -49 992;10\
    409976574411 -50 991;-3903316971863 -51 990;428577682383 -48 989;-2065317748077 -48 988;-6\
    666534066973 -51 987;1826909504535 -49 986;-256506929481 -50 985;-1350547946309 -50 984;-4\
    549314375955 -51 983;1570258797511 -50 982;352591693 -39 981;4227142681213 -50 980;-165888\
    6300677 -50 979;9541572435057 -50 978;-2539404890823 -51 977;156954025289 -48 976;23322832\
    08263 -49 975;-3411432007249 -49 974;-48084793665 -45 973;-3854752972991 -51 972;-59531101\
    53061 -51 971;-1072484599137 -50 970;1474614621401 -48 969;1056722900757 -50 968;210774944\
    4173 -51 967;-4403093599753 -50 966;-20189647027 -43 965;759699720685 -48 964;690353239373\
    9 -50 963;-1627529115 -47 962;-4779654853533 -51 961;1338500541639 -51 960;-1150060672883 \
    -47 959;-23304108297683 -51 958;-8168348474183 -51 957;6027163713521 -50 956;1764389934690\
    7 -51 867;4060516133331 -51 676;2800750196245 -51 674;397755327115 -51 477;2264724136101 -\
    51 475;8588020614463 -51 375;-6341239792491 -51 277"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-7796143978991 -51 27030391858663424;\
    952561785681 -48 27030391858659840;-921589901511 -51 27030391856566272;2006283569435 -51 2\
    7030391856562688;-10507599698843 -51 27030391850271232;437048923425 -49 27030391848174080;\
    12523852925969 -51 27030391728640000;-1283354807899 -50 27030391713959936;107688576767 -5\
    1 27030391713956352;61387239941 -50 27030323413942272;2497971299973 -51 27030323411845120;\
    10446748860329 -51 27030323407650816;2665833879863 -51 27030323405553664;10709485957823 -5\
    1 27030323139215360;-765991528575 -47 27030323139186688;5556089418891 -50 2703032313918310\
    4;2268737844513 -51 27030323137118208;-1882905433195 -50 27030323137089536;-528114354175 -\
    50 27030323137085952;-11186403704175 -51 27030323130794496;4968484072901 -50 2703032312869\
    7344;1940139226261 -50 27030323009191936;233103581363 -47 27030323002900480;1449349843705 \
    -50 27030322994483200;-3849709085615 -51 27030322994479616;-5884555125099 -50 270303188505\
    10848;10545012613417 -51 27030318848413696;10842242453039 -51 27030318844219392;-230733814\
    1689 -49 27030318842122240;9973083122761 -51 27030318835830784;5249999902785 -51 270303188\
    33733632;668491271183 -50 27030318699515904;-10211579342591 -51 27025993950564352;15247647\
    81467 -50 27025993948467200;1310839850829 -50 27025993940078592;-448626331425 -49 27025993\
    818443776;12712179355735 -51 27025993816346624;-930701316915 -51 27025993814278144;-151189\
    4892485 -51 27025993814249472;-5589809101375 -51 27025993812152320;938795350803 -49 270259\
    93810055168;1667042806955 -50 27025993805860864;-5547171611637 -51 27025993803763712;-1036\
    1019262513 -50 27025993801666560;-1650754331507 -49 27025993747169280;13649452414589 -51 2\
    7025993742974976;-906816895903 -48 27025993738752000;-9260491894077 -51 27025993734557696;\
    -1129844319269 -51 27025993671643136;-16118075647725 -51 27025993667448832;611787469473 -5\
    1 27025925499551744;-244999189505 -49 27025925497454592;3337308770725 -49 2702592536743116\
    8;-6243130130001 -51 27025925365334016;-2719342927667 -51 27025925363236864;-139748522857\
    7 -50 27025925361139712;543526643351 -48 27025925359042560;-12078049181579 -51 27025925231\
    087616;-3053380601997 -51 27025925229019136;-362401607799 -51 27025925228990464;-977977909\
    7187 -51 27025925224824832;-495410094759 -51 27025925224796160;-1848086815049 -50 27025925\
    220601856;-14006139226877 -51 27025925098967040;-3276792684569 -51 27025925096869888;15896\
    21878019 -50 27025925094801408;-2140176351015 -48 27025925094772736;593272719183 -51 27025\
    925092704256;-1439311565739 -49 27025925092675584;-6286201816051 -51 27025925090607104;-68\
    2581673743 -49 27025925090578432;2961249562475 -50 27025925086384128;-5621315063647 -50 27\
    025925084286976;-22438627725 -50 27025925082189824;-866894496641 -48 27025925027692544;-94\
    00570801563 -51 27025925023498240;5799099427461 -51 27025925019275264;3058204363059 -49 27\
    025925015080960;-3388616976413 -51 27025924960583680;-11305886911853 -51 27025924956389376\
    \x3b-2835294356353 -50 27025924952166400;-4048411284497 -51 27025924947972096;202244281441\
    9 -50 27025920936120320;-497690214993 -51 27025920934023168;-2495789619363 -50 27025920925\
    634560;1735332768023 -51 27025920803999744;-268898977345 -51 27025920801902592;-3086947514\
    699 -49 27025920799834112;-21698975226829 -51 27025920799805440;11302304027595 -50 2702592\
    0797708288;10467501238125 -50 27025920795611136;18946606225447 -51 27025920791416832;-7466\
    705260169 -51 27025920789319680;-2952433868109 -50 27025920787222528;1345987724737 -49 270\
    25920657199104;4892608427827 -50 27025920653004800;-9892375384185 -50 27023794860199936;30\
    9051082093 -47 27023794858102784;4947783523841 -50 27023794856005632;530189133331 -49 2702\
    3794849714176;1903803594753 -51 27023794847617024;753144176183 -48 27023794725982208;21788\
    56503395 -51 27023794721816576;6600188699417 -51 27023794721787904;-2081948857905 -51 2702\
    3794719690752;-92631487535 -45 27023794717593600;5441415050377 -50 27023794713399296;-3512\
    633893533 -51 27023794711302144;8903733793751 -51 27023794709204992;-3104893835291 -51 270\
    23794646290432;2072334648939 -51 27023794642096128;6627106616355 -51 27023657689710592;225\
    591363821 -47 27023657687613440;-7969241724841 -51 27023657685516288;-2065317748077 -48 27\
    023657555492864;-1933054009469 -51 27023657551298560;1826909504535 -49 27023657547104256;7\
    26316962099 -51 27023657421246464;-13157192589887 -51 27023657419177984;925732744469 -48 2\
    7023657419149312;403833450045 -51 27023657417080832;11883559059455 -51 27023657417052160;-\
    1350547946309 -50 27023657412886528;-4126916490443 -49 27023657412857856;-7539595441685 -5\
    1 27023657410760704;409819502041 -47 27023657408663552;-6519342975137 -51 2702365734997196\
    8;-256506929481 -50 27023657345777664;-1001811065399 -49 27023657341554688;2861747880769 -\
    51 27023657287028736;-3816543023759 -51 27023657282863104;10409976574411 -50 2702365728283\
    4432;-4549314375955 -51 27023657278668800;-3903316971863 -51 27023657278640128;-6288688041\
    627 -51 27023657274445824;-4370014878783 -51 27023657272348672;1708060783337 -49 270236572\
    70251520;11292324273533 -51 27023657215754240;1570258797511 -50 27023657211559936;-2414683\
    02729 -50 27023657207336960;428577682383 -48 27023657203142656;862010728257 -51 2702364883\
    1311872;3392694001765 -51 27023648829214720;-13181064857755 -51 27023648827117568;79348339\
    1747 -49 27023648820826112;2717809121291 -49 27023648818728960;352591693 -39 2702364869709\
    4144;-9489085124885 -51 27023648692928512;156954025289 -48 27023648692899840;-341143200724\
    9 -49 27023648688705536;10017234841013 -51 27023648684511232;9541572435057 -50 27023648680\
    316928;746562519039 -48 27023648617402368;-3854752972991 -51 27023648613208064;-6698437755\
    333 -51 27022695208062976;-20189647027 -43 27022695205965824;4825973886467 -50 27022695199\
    674368;1056722900757 -50 27022695197577216;759699720685 -48 27022695130468352;-11500606728\
    83 -47 27022145720713216;-8168348474183 -51 27022145718616064;6903532393739 -50 2702214545\
    2249088;-4779654853533 -51 27022145450151936;17643899346907 -51 27022145448054784;40605161\
    33331 -51 27022145443860480;2800750196245 -51 27022145441763328;8588020614463 -51 27022145\
    374654464;-1627529115 -47 22518270944875008;2332283208263 -49 22518270944870976;-571231145\
    7593 -51 22518270944870920;-9790337341159 -51 22518270944870913;1338500541639 -51 22518270\
    942777856;-48084793665 -45 22518270942773824;-10533853668169 -51 22518270942773761;3977553\
    27115 -51 22518270938583552;-23304108297683 -51 22518270938579968;524127664717 -49 2251827\
    0938579464;-1981025576785 -49 22518270938579457;2264724136101 -51 22518270936486400;602716\
    3713521 -50 22518270936482816;-2539404890823 -51 22518270936482368;20141607047645 -51 2251\
    8270936482305;-6341239792491 -51 22518270869377536;-5953110153061 -51 22518270869373504;41\
    0825022337 -50 22518270869373441"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 16 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ)
    orbit (16 : Fin 339) 16 323 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (16 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (16 : Fin 339) 16 64 259 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (16 : Fin
      339) 80 64 195 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (16 : Fin
      339) 144 64 131 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (16 : Fin
      339) 208 64 67 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (16 : Fin
      339) 272 64 3 (by decide)]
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

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows016Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows017Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 17 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "8925747649337 -50 1147;1951472828\
    2437 -51 959;2516451682943 -50 1148;3161686485581 -50 959;4272712144899 -51 1148;1266123190830\
    3 -51 278;1936373410983 -50 376;-5393901383687 -51 961;-4254430094003 -49 1149;-3940608737477 \
    -49 963;-7278031530347 -51 1150;7670193451207 -51 963;419560243765 -48 1150;-43295246557 -48 4\
    76;12221632428777 -51 675;-646356517141 -48 478;-3114125518947 -51 677;39160603435 -51 478;-17\
    11273812301 -49 677;-801453490083 -49 868;367354438125 -51 1151;-4634000509257 -50 1152;580851\
    69059 -49 1153;-19594375934523 -51 1153;5495132925885 -51 1154;-860427968701 -48 1155;31112417\
    03541 -51 1156;-4863269157585 -51 1156;452478400521 -51 1157;108909843625 -48 1158;48583407301\
    1 -50 1159;-5586134884047 -51 1160;11464214000959 -51 1161;9113023424781 -51 1162;804368148099\
    5 -51 1163;-767124847847 -48 1162;-5222838390091 -50 1163;-465794581975 -51 1164;-10876952492\
    3 -46 1165;1094978992259 -50 1166;-3661542149437 -51 1167;-10569697693933 -51 1166;-3030338293\
    479 -50 1167;6740300181239 -50 1168;633867427 -49 1169;10557889752725 -51 1170;228086635565 -4\
    7 1171;8567631967225 -51 1171;-11274805929181 -51 1172;-3137696419743 -50 1173;365894561757 -4\
    8 1174;10967412581119 -50 1174;3902750437791 -51 1175;-10340951233041 -51 1176;4929837518629 -\
    51 1177;-5575796886963 -50 1178;-431756079857 -51 1178;822812713475 -49 1179;-13699304138335 -\
    51 1180;5869337676389 -50 1180;-8741535070527 -51 1181;1436161559573 -49 1182;3471943016015 -5\
    1 1183;-4984217984849 -51 1184"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (17 : Fin 339) 17 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (17 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (17 : Fin 339)) 4503599627370496 true 17 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-3820194666255 -51 1185;-16792032\
    999681 -51 1185;-27814254301 -46 1186;10683273074803 -51 1187;545927420875 -47 1188;2383250984\
    855 -49 1188;916585875159 -48 1189;3085621786495 -50 1190;624274009539 -51 1191;-117634032518\
    3 -48 1192;-1363631711073 -50 1193;-7038709715345 -51 1194;1920221371673 -49 1195;5670553395 -\
    44 1196;36828407621 -50 1197;14784717928181 -51 1198;-23949829199477 -51 1199;562200983917 -4\
    7 1200;11072738385535 -51 1201;-7967296691591 -50 1202;13755547618533 -51 1203;-2196630666925 \
    -49 1204;1328739285359 -47 1205;-13518816693385 -51 1206;-1225642419427 -50 1207;-452234180142\
    9 -51 1208;-95127588603 -49 1209;-5428433988101 -50 1210;6795867727297 -51 1211;4875211887667 \
    -51 1212;-6249774216135 -50 1213;-9691840364985 -51 1214;858498551057 -51 1215;1362999669207 -\
    51 1216;-17279661242147 -51 1217;2017412641261 -49 1218;-3014027099995 -50 1219;-388372583003 \
    -50 1220;4469970693481 -49 1221;863599755585 -48 1222;8635911012379 -51 1223;-2564454036001 -5\
    0 1224;-6229929644347 -51 1225;-11993656038451 -51 1226;7566634988417 -51 1227;6709094326031 -\
    51 1228;3999525922785 -50 1229;5893220417219 -51 1230;7854972886277 -51 1231;3037886452327 -5\
    1 1232;12425311108085 -51 1233;6171170153579 -51 1234;659752302125 -51 1235;-2264871672971 -4\
    9 1236;355590941981 -50 1237;-195870435615 -49 1238;-6400057645445 -51 1239;3581894387547 -50 \
    1240;-2487893439913 -50 1241;-4092322493975 -51 1242;1189605595615 -50 1243;555090646151 -48 1\
    244;628468432583 -51 1245;-3581810379667 -50 1246"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (17 : Fin 339) 81 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (17 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (17 : Fin 339)) 4503599627370496 true 81 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "2535804160115 -50 1247;-163896006\
    1061 -49 1248;12340411618189 -51 1249;-8619408283861 -51 1250;677497802133 -49 1251;2589103442\
    41 -48 1252;-6377452435897 -50 1253;2641005207631 -49 1254;-2060258731005 -51 1255;17157902141\
    795 -51 1256;3139393773909 -51 1257;10414520797751 -51 1258;-2890190263653 -50 1259;-490976297\
    0629 -51 1260;12122515117359 -51 1261;1037972488205 -47 1262;-14878031111955 -51 1263;30418960\
    35249 -50 1264;-55254391357 -48 1265;3349082531629 -51 1266;-13831842449861 -51 1267;-63549835\
    17353 -50 1268;125338245331 -51 1269;2585727223169 -50 1270;863596875039 -49 1271;-15521933100\
    81 -50 1272;-1687377421929 -50 1273;242821965847 -51 1191;506156034765 -50 1192;3554522980357 \
    -51 1193;-5138999562299 -50 1194;1706111153427 -48 1197;-292621513013 -47 1198;-1443530181886\
    3 -51 1195;3707736995523 -49 1196;-3584844615097 -51 1199;-2572721665685 -51 1200;74496742066\
    5 -48 1203;-345402739487 -51 1204;2013876198085 -50 1201;12101100219795 -51 1202;373189414215 \
    -49 1205;-14397333717875 -51 1206;-690362412413 -50 1207;-1661788485305 -49 1209;365456106363\
    7 -51 1208;8940670508793 -50 1210;2148585119293 -51 1211;2552867271485 -51 1213;1598686565737 \
    -48 1212;4226055684567 -51 1214;-2961965737847 -50 1215;-547883900617 -51 1216;-3583829718929 \
    -51 1218;24768898953851 -51 1217;-2323229590167 -51 1219;14248254711813 -51 1221;257679433308\
    7 -49 1220;-737540254379 -50 1222;6968486584689 -50 1223;10425315599915 -51 1224;-195653203846\
    3 -49 1225;2212598291321 -50 1227;3491361778521 -50 1226"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (17 : Fin 339) 145 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (17 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (17 : Fin 339)) 4503599627370496 true 145 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "444051512967 -51 1228;53384274614\
    3 -49 1229;-2117450325851 -51 1231;-5047484691085 -51 1230;-6052518338917 -51 1232;-1445910104\
    111 -50 1233;1524581276595 -50 1234;-8767359812437 -50 1235;-9456484410085 -51 1237;-888806398\
    0567 -51 1236;17509163372969 -51 1238;11739567531183 -51 1240;52538615035 -43 1239;38668608830\
    1 -51 1241;2191261326489 -50 1242;2538644535029 -49 1243;4430804326867 -51 1244;5459265015077 \
    -50 1246;-8591703950037 -51 1245;-2720674030245 -50 1247;-5187552140113 -51 1248;1231789939719\
    5 -51 1250;882385834477 -49 1249;907244314329 -51 1251;2654460777377 -50 1252;2791870561623 -5\
    1 1253;-1285625073291 -51 1254;211540776933 -51 1256;111509853969 -50 1255;-94431724199 -46 12\
    57;-1218305538629 -49 1259;72285003739 -44 1258;180927777195 -51 1260;20474188400061 -51 1261;\
    7140846959361 -51 1262;371538346447 -46 1263;-1569180445903 -50 1264;-48664044261 -48 1266;-21\
    82700446251 -51 1265;4999651734539 -51 1267;49606335965 -44 1268;-3758627030227 -50 1270;64092\
    97493723 -51 1269;7560907932225 -51 1271;-6942834322453 -50 1272;594267907967 -51 1273;-364454\
    607087 -51 1274;1619229110769 -51 1275;-6961141585123 -51 1276;-11069704669711 -51 1276;674311\
    4050077 -50 1277;6262713141089 -50 1278;1274040963777 -51 1278;14755035025913 -51 1279;-595249\
    860531 -50 1279;-455125181579 -49 1280;-1711316423649 -51 1281;7375748145457 -50 1282;-4711516\
    160001 -50 1282;4277924422663 -51 1283;-1429449669419 -51 1284;1501773533883 -51 1285;56955248\
    66999 -50 1285;-14454256423449 -51 1286"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (17 : Fin 339) 209 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (17 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (17 : Fin 339)) 4503599627370496 true 209 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-3177000948509 -49 1286;-51714151\
    69383 -50 1287;-5950627867715 -51 1288;2244200324609 -50 1289;-499917907031 -48 1289;127575970\
    1569 -49 1290;1373993008467 -50 1291;-2591469422079 -51 1291;15291412597 -45 1292;-39613371232\
    5 -51 1293;15731889256329 -51 1293;-64457893995 -50 1294;654280578097 -48 1295;1271008108117 -\
    50 1296;1348704236895 -49 1296;411831908013 -49 1297;-3002042156775 -51 1298;-5096849478857 -5\
    1 1299;688139894815 -50 1299;-2301102445775 -49 1300;-1798238702723 -49 1301;9749717386803 -5\
    1 1301;1449944262393 -49 1302;13731613940795 -51 1303;3807964037 -45 1304;-3340935067131 -51 1\
    304;-4006152111179 -51 1305;2800412439975 -49 1306;-17745803412615 -51 1306;-5477777569633 -5\
    0 1307;-3284110823679 -51 1308;-19629048325365 -51 1308;9054370136727 -51 1309;-1247798406445 \
    -50 1310;-5921279636885 -50 1311;-1933569339083 -50 1311;2145742547435 -50 1312;-156337362670\
    9 -50 1313;-6840532071809 -50 1314;-2917552915409 -51 1314;83364126271 -50 1315;-291668214736\
    9 -48 1316;-1530661305085 -51 1316;4019886405187 -51 1317;-4870567477785 -51 1318;146942806232\
    5 -48 1319;3967940612095 -51 1319;-3250111727765 -51 1320;1286358985735 -49 1321;229850987727\
    3 -49 1321;1270354658303 -50 1322;-13660225028627 -51 1323;-715934158805 -50 1324;-28261814600\
    37 -49 1324;10865126954407 -51 1325;640724139447 -50 1326;589293943725 -47 1327;-1269123387667\
    3 -51 1327;-7978929432031 -51 1328;-20149522639631 -51 1329;277147723141 -47 1330;-8376512162\
    9 -46 1330;3302210185871 -51 1331;-2992213332859 -50 1332"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (17 : Fin 339) 273 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (17 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (17 : Fin 339)) 4503599627370496 true 273 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "1341325661951 -50 1333;-342030711\
    2771 -51 1333"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (17 : Fin 339) 337 2 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (17 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (17 : Fin 339)) 4503599627370496 true 337 2 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-737655788869 -51 1333;-2\
    992213332859 -50 1332;3302210185871 -51 1331;109617479883 -47 1330;-20149522639631 -51 132\
    9;-7978929432031 -51 1328;-3262530777073 -51 1327;640724139447 -50 1326;10865126954407 -5\
    1 1325;-6368297078879 -50 1324;-13660225028627 -51 1323;1270354658303 -50 1322;11202715196\
    9 -44 1321;-3250111727765 -51 1320;15723365110695 -51 1319;-4870567477785 -51 1318;4019886\
    405187 -51 1317;-24864118484037 -51 1316;83364126271 -50 1315;-16598617059027 -51 1314;-15\
    63373626709 -50 1313;2145742547435 -50 1312;-245464030499 -45 1311;-1247798406445 -50 1310\
    \x3b9054370136727 -51 1309;-5728289787261 -49 1308;-5477777569633 -50 1307;-6544153652715 \
    -51 1306;-4006152111179 -51 1305;-3097225368763 -51 1304;13731613940795 -51 1303;144994426\
    2393 -49 1302;2556762575911 -51 1301;-2301102445775 -49 1300;-3720569689227 -51 1299;-3002\
    042156775 -51 1298;411831908013 -49 1297;3968416581907 -50 1296;654280578097 -48 1295;-644\
    57893995 -50 1294;3833938886001 -49 1293;15291412597 -45 1292;156516594855 -51 1291;127575\
    9701569 -49 1290;244528696485 -50 1289;-5950627867715 -51 1288;-5171415169383 -50 1287;-27\
    162260217485 -51 1286;12892823267881 -51 1285;-1429449669419 -51 1284;4277924422663 -51 12\
    83;166514499091 -46 1282;-1711316423649 -51 1281;-455125181579 -49 1280;13564535304851 -5\
    1 1279;13799467245955 -51 1278;6743114050077 -50 1277;-9015423127417 -50 1276;161922911076\
    9 -51 1275;-364454607087 -51 1274;-2780486935891 -51 1273;-4247513816267 -49 1272;11015295\
    432381 -51 1271;-586449903529 -49 1270;3267317869527 -50 1269;-3180178015593 -50 1268;-441\
    6095357661 -50 1267;2959770177541 -51 1266;-2624735577107 -51 1265;736357794673 -49 1264;-\
    2988804025651 -51 1263;23748406770641 -51 1262;8149175879355 -49 1261;-2364417596717 -50 1\
    260;-5326801340911 -50 1259;19667001276343 -51 1258;117578599541 -51 1257;2171180364841 -4\
    8 1256;-1837239023067 -51 1255;9278395757233 -51 1254;-9963034310171 -51 1253;369010215434\
    1 -50 1252;3617235522861 -51 1251;1849245556667 -50 1250;15869954956097 -51 1249;-11743392\
    384357 -51 1248;-92434935065 -49 1247;938727317705 -49 1246;-3981617758727 -50 1245;887152\
    9496075 -51 1244;6266894665673 -50 1243;290200159003 -51 1242;-4589100791525 -51 1241;1890\
    3356306277 -51 1240;7049827803515 -51 1239;16725681630509 -51 1238;-8745302526123 -51 1237\
    \x3b-17947550672451 -51 1236;-16874967322749 -51 1235;9220332706769 -51 1234;953349089986\
    3 -51 1233;-1507315943295 -50 1232;2868761280213 -50 1231;422867863067 -50 1230;5067211415\
    071 -50 1229;3576572919499 -50 1228;11991831571059 -51 1227;-5010932481409 -51 1226;-14056\
    057798199 -51 1225;5296407527913 -51 1224;22572884181757 -51 1223;2716858767961 -50 1222;3\
    2128137485737 -51 1221;4765216083171 -50 1220;-8351283790157 -51 1219;4485820846115 -51 12\
    18;936154713963 -48 1217;407557884295 -50 1216;-5065432924637 -51 1215;-2732892340209 -50 \
    1214;-9946681160785 -51 1213;17664704413563 -51 1212;4472226423295 -50 1211;878059130173 -\
    48 1210;-439229018477 -47 1209;-3389768507 -43 1208;-59875150995 -45 1207;-6979037602815 -\
    49 1206;5688146555651 -49 1205;-9131925407187 -51 1204;19715286983853 -51 1203;-3833493163\
    387 -51 1202;15100490781705 -51 1201;6422494076987 -51 1200;-13767336907287 -50 1199;10102\
    773719973 -51 1198;6861273021329 -50 1197;3889194704163 -49 1196;-6754416332171 -51 1195;-\
    17316708839943 -51 1194;827259558211 -51 1193;-4199205265967 -50 1192;433547987693 -50 119\
    1;3085621786495 -50 1190;916585875159 -48 1189;4566960668355 -49 1188;10683273074803 -51 1\
    187;-27814254301 -46 1186;-1288264229121 -47 1185;-4984217984849 -51 1184;3471943016015 -5\
    1 1183;1436161559573 -49 1182;-8741535070527 -51 1181;-1960628785557 -51 1180;82281271347\
    5 -49 1179;-11583349853783 -51 1178;4929837518629 -51 1177;-10340951233041 -51 1176;390275\
    0437791 -51 1175;12430990828147 -50 1174;-3137696419743 -50 1173;-11274805929181 -51 1172;\
    12217018136265 -51 1171;10557889752725 -51 1170;633867427 -49 1169;6740300181239 -50 1168;\
    -9722218736395 -51 1167;-8379739709415 -51 1166;-108769524923 -46 1165;-465794581975 -51 1\
    164;-2401995299187 -51 1163;2976024642005 -51 1162;11464214000959 -51 1161;-5586134884047 \
    -51 1160;485834073011 -50 1159;108909843625 -48 1158;452478400521 -51 1157;-438006863511 -\
    49 1156;-860427968701 -48 1155;5495132925885 -51 1154;-19362035258287 -51 1153;-4634000509\
    257 -50 1152;367354438125 -51 1151;-3921549580227 -51 1150;-4254430094003 -49 1149;9305615\
    510785 -51 1148;8925747649337 -50 1147;-8092241498701 -51 963;-5393901383687 -51 961;25838\
    101253599 -51 959;-801453490083 -49 868;-9959220768151 -51 677;12221632428777 -51 675;-513\
    1691533693 -51 478;-43295246557 -48 476;1936373410983 -50 376;12661231908303 -51 278"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "109617479883 -47 16776556;-2014952263\
    9631 -51 16776555;-2000093282971 -50 16776268;-587872298353 -48 16776267;7083668570139 -5\
    0 16776235;-7978929432031 -51 16776203;112027151969 -44 16775532;-3250111727765 -51 167755\
    31;2986770952937 -51 16775244;-4632698126603 -49 16775243;6560595721793 -51 16775211;-1659\
    8617059027 -51 16711020;-1563373626709 -50 16711019;-24864118484037 -51 16710892;833641262\
    71 -50 16710891;-245464030499 -45 16710732;-1247798406445 -50 16710731;9054370136727 -51 1\
    6710699;2145742547435 -50 16710667;-6544153652715 -51 16709996;-4006152111179 -51 16709995\
    \x3b-5728289787261 -49 16709868;-5477777569633 -50 16709867;-3097225368763 -51 16709708;13\
    731613940795 -51 16709707;1449944262393 -49 16709675;-3002042156775 -51 16252234;255676257\
    5911 -51 16252141;-2780486935891 -51 16252140;-4247513816267 -49 16252139;-6066369303343 -\
    51 16252138;3267317869527 -50 16252136;-3180178015593 -50 16252135;-2301102445775 -49 1625\
    2106;11015295432381 -51 16252103;654280578097 -48 16252045;2959770177541 -51 16252043;3968\
    416581907 -50 16251978;-2624735577107 -51 16251976;736357794673 -49 16251975;411831908013 \
    -49 16251917;-4416095357661 -50 16251915;-64457893995 -50 16251914;-2988804025651 -51 1625\
    1911;3833938886001 -49 16250187;1275759701569 -49 16250186;23748406770641 -51 16250092;814\
    9175879355 -49 16250091;-10497086086967 -51 16250090;19667001276343 -51 16250088;117578599\
    541 -51 16250087;15291412597 -45 16250058;-2364417596717 -50 16250055;-5950627867715 -51 1\
    6250026;2171180364841 -48 16250023;244528696485 -50 16249930;-1837239023067 -51 16249928;9\
    278395757233 -51 16249927;-5171415169383 -50 16249866;-9963034310171 -51 16249863;-1429449\
    669419 -51 16186698;-27162260217485 -51 16186605;3690102154341 -50 16186604;3617235522861 \
    -51 16186603;16591314381215 -51 16186602;15869954956097 -51 16186600;-11743392384357 -51 1\
    6186599;-1711316423649 -51 16186509;938727317705 -49 16186507;166514499091 -46 16186442;-3\
    981617758727 -50 16186440;8871529496075 -51 16186439;4277924422663 -51 16186381;-924349350\
    65 -49 16186379;-455125181579 -49 16186378;6266894665673 -50 16186375;13564535304851 -51 1\
    6184651;6743114050077 -50 16184650;290200159003 -51 16184556;-4589100791525 -51 16184555;4\
    087852944029 -48 16184554;7049827803515 -51 16184552;16725681630509 -51 16184551;161922911\
    0769 -51 16184490;-8745302526123 -51 16184487;-9015423127417 -50 16184394;-17947550672451 \
    -51 16184392;-16874967322749 -51 16184391;-364454607087 -51 16184330;9220332706769 -51 161\
    84327;-737655788869 -51 15727852;-2992213332859 -50 15727851;109617479883 -47 15727848;-20\
    149522639631 -51 15727847;3302210185871 -51 15727815;-3262530777073 -51 15727688;640724139\
    447 -50 15727687;-7978929432031 -51 15727627;10865126954407 -51 15727623;-6368297078879 -5\
    0 15725804;-13660225028627 -51 15725803;112027151969 -44 15725800;-3250111727765 -51 15725\
    799;1270354658303 -50 15725767;15723365110695 -51 15725640;-4870567477785 -51 15725639;401\
    9886405187 -51 15725575;-24864118484037 -51 15662316;83364126271 -50 15662315;-16598617059\
    027 -51 15662312;-1563373626709 -50 15662311;-245464030499 -45 15662152;-1247798406445 -5\
    0 15662151;2145742547435 -50 15662091;9054370136727 -51 15662087;-5728289787261 -49 156602\
    68;-5477777569633 -50 15660267;-6544153652715 -51 15660264;-4006152111179 -51 15660263;-30\
    97225368763 -51 15660104;13731613940795 -51 15660103;1449944262393 -49 15660039;9533490899\
    863 -51 8125739;2868761280213 -50 8125738;5067211415071 -50 8125737;3085621786495 -50 8125\
    675;9556789199777 -50 8125673;10683273074803 -51 8125671;-1507315943295 -50 8125641;916585\
    875159 -48 8125639;11991831571059 -51 8125578;-14056057798199 -51 8125577;-1288264229121 -\
    47 8125575;-5010932481409 -51 8125513;-4984217984849 -51 8125511;3576572919499 -50 8125481\
    \x3b-27814254301 -46 8125479;5296407527913 -51 8125449;3471943016015 -51 8125447;225728841\
    81757 -51 8123691;32128137485737 -51 8123690;-8351283790157 -51 8123689;1436161559573 -49 \
    8123627;7569803380785 -51 8123625;822812713475 -49 8123623;2716858767961 -50 8123593;-8741\
    535070527 -51 8123591;4485820846115 -51 8123530;407557884295 -50 8123529;-11583349853783 -\
    51 8123527;936154713963 -48 8123465;4929837518629 -51 8123463;-5065432924637 -51 8123401;-\
    10340951233041 -51 8123399;-2732892340209 -50 8060203;-9946681160785 -51 8060202;447222642\
    3295 -50 8060201;3902750437791 -51 8060139;42526686069857 -51 8060137;-3137696419743 -50 8\
    060135;-439229018477 -47 8060042;-59875150995 -45 8060041;12217018136265 -51 8060039;-3389\
    768507 -43 8059977;10557889752725 -51 8059975;878059130173 -48 8059945;-11274805929181 -5\
    1 8059943;-6979037602815 -49 8059913;633867427 -49 8059911;5688146555651 -49 8058155;-9131\
    925407187 -51 8058154;6422494076987 -51 8058153;6740300181239 -50 8058091;-6777855949891 -\
    50 8058089;-108769524923 -46 8058087;10102773719973 -51 8057994;-17316708839943 -51 805799\
    3;-2401995299187 -51 8057991;3889194704163 -49 8057929;11464214000959 -51 8057927;-4199205\
    265967 -50 8057865;485834073011 -50 8057863;2556762575911 -51 7339307;-3002042156775 -51 7\
    339305;-2780486935891 -51 7339244;-4247513816267 -49 7339243;-6066369303343 -51 7339241;32\
    67317869527 -50 7339240;-3180178015593 -50 7339239;-2301102445775 -49 7339209;110152954323\
    81 -51 7339207;654280578097 -48 7339145;2959770177541 -51 7339143;3968416581907 -50 733908\
    1;-2624735577107 -51 7339080;736357794673 -49 7339079;411831908013 -49 7339049;-4416095357\
    661 -50 7339047;-64457893995 -50 7339017;-2988804025651 -51 7339015;3833938886001 -49 7337\
    259;1275759701569 -49 7337257;23748406770641 -51 7337196;8149175879355 -49 7337195;-104970\
    86086967 -51 7337193;19667001276343 -51 7337192;117578599541 -51 7337191;15291412597 -45 7\
    337161;-2364417596717 -50 7337159;-5950627867715 -51 7337097;2171180364841 -48 7337095;244\
    528696485 -50 7337033;-1837239023067 -51 7337032;9278395757233 -51 7337031;-5171415169383 \
    -50 7336969;-9963034310171 -51 7336967;-27162260217485 -51 7273771;-1429449669419 -51 7273\
    769;3690102154341 -50 7273708;3617235522861 -51 7273707;16591314381215 -51 7273705;1586995\
    4956097 -51 7273704;-11743392384357 -51 7273703;-1711316423649 -51 7273609;938727317705 -4\
    9 7273607;166514499091 -46 7273545;-3981617758727 -50 7273544;8871529496075 -51 7273543;42\
    77924422663 -51 7273513;-92434935065 -49 7273511;-455125181579 -49 7273481;6266894665673 -\
    50 7273479;13564535304851 -51 7271723;6743114050077 -50 7271721;290200159003 -51 7271660;-\
    4589100791525 -51 7271659;4087852944029 -48 7271657;7049827803515 -51 7271656;167256816305\
    09 -51 7271655;1619229110769 -51 7271561;-8745302526123 -51 7271559;-9015423127417 -50 727\
    1497;-17947550672451 -51 7271496;-16874967322749 -51 7271495;-364454607087 -51 7271433;922\
    0332706769 -51 7271431;-438006863511 -49 4062473;-860427968701 -48 4062472;452478400521 -5\
    1 4062408;-19362035258287 -51 4062313;-4634000509257 -50 4062312;5495132925885 -51 4062248\
    \x3b367354438125 -51 4062216;-3921549580227 -51 4060265;-4254430094003 -49 4060264;-995922\
    0768151 -51 4060260;12221632428777 -51 4060259;-801453490083 -49 4060227;1936373410983 -5\
    0 4060163;9305615510785 -51 3996937;8925747649337 -50 3996936;9533490899863 -51 3144971;28\
    68761280213 -50 3144969;5067211415071 -50 3144968;3085621786495 -50 3144907;4024736628241 \
    -49 3144904;916585875159 -48 3144903;10683273074803 -51 3144902;11991831571059 -51 3144809\
    \x3b-14056057798199 -51 3144808;-1288264229121 -47 3144806;2142213357589 -51 3144744;-2781\
    4254301 -46 3144743;-4984217984849 -51 3144742;5296407527913 -51 3144712;3471943016015 -5\
    1 3144710;22572884181757 -51 3140875;32128137485737 -51 3140873;-8351283790157 -51 3140872\
    \x3b2716858767961 -50 3140840;1436161559573 -49 3140811;7569803380785 -51 3140808;-8741535\
    070527 -51 3140807;822812713475 -49 3140806;4485820846115 -51 3140713;407557884295 -50 314\
    0712;-11583349853783 -51 3140710;936154713963 -48 3140648;4929837518629 -51 3140646;-50654\
    32924637 -51 3140616;-10340951233041 -51 3140614;-2732892340209 -50 3013899;-994668116078\
    5 -51 3013897;4472226423295 -50 3013896;3902750437791 -51 3013835;42526686069857 -51 30138\
    32;-3137696419743 -50 3013830;-439229018477 -47 3013737;-59875150995 -45 3013736;122170181\
    36265 -51 3013734;878059130173 -48 3013704;-11274805929181 -51 3013702;-3389768507 -43 301\
    3672;10557889752725 -51 3013670;-6979037602815 -49 3013640;633867427 -49 3013638;568814655\
    5651 -49 3009803;-9131925407187 -51 3009801;6422494076987 -51 3009800;6740300181239 -50 30\
    09739;-6777855949891 -50 3009736;-108769524923 -46 3009734;10102773719973 -51 3009641;-173\
    16708839943 -51 3009640;-2401995299187 -51 3009638;3889194704163 -49 3009576;1146421400095\
    9 -51 3009574;-4199205265967 -50 3009544;485834073011 -50 3009542;-1299549053523 -51 10477\
    51;-860427968701 -48 1047750;-6933451166201 -50 1047591;-4634000509257 -50 1047590;3673544\
    38125 -51 1047558;-3921549580227 -51 1031207;-4254430094003 -49 1031206;-801453490083 -49 \
    1031205;-9959220768151 -51 1031202;12221632428777 -51 1031201;1936373410983 -50 1031169;93\
    05615510785 -51 523463;8925747649337 -50 523462;25838101253599 -51 27022145720713216;-5131\
    691533693 -51 27022145720684544;3360375536145 -50 27022145720680512;19715286983853 -51 270\
    22145720680456;-43295246557 -48 27022145718587392;-465794581975 -51 27022145718583808;-137\
    67336907287 -50 27022145718583304;-8092241498701 -51 27022145452249088;-6754416332171 -51 \
    27022145452245504;2976024642005 -51 27022145452245056;6861273021329 -50 27022145452245000;\
    -5393901383687 -51 27022145450151936;-5586134884047 -51 27022145450148352;827259558211 -5\
    1 27022145450147848;12661231908303 -51 27022145383043072;108909843625 -48 2702214538303948\
    8;433547987693 -50 27022145383038984"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 17 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ)
    orbit (17 : Fin 339) 17 322 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (17 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (17 : Fin 339) 17 64 258 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (17 : Fin
      339) 81 64 194 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (17 : Fin
      339) 145 64 130 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (17 : Fin
      339) 209 64 66 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (17 : Fin
      339) 273 64 2 (by decide)]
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
    expand_routedSlice 17 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 17 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows017Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows018Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 18 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "4222599755341 -49 956;36151259401\
    01 -51 957;360024953749 -50 958;-230936046479 -50 959;1319329395819 -49 277;-1137890350897 -5\
    1 375;-797812502043 -47 962;2987250675575 -50 963;-1621099827559 -48 960;-6430412781831 -51 96\
    1;2267721302703 -51 962;679544338917 -51 963;5999123871733 -51 477;-141000945401 -49 676;-8756\
    095918015 -51 475;-12397515163911 -51 674;1499852927481 -49 477;-11347334375 -50 676;-37683951\
    58841 -50 867;477021492249 -51 964;-5162445161071 -51 966;-1820010758329 -50 965;-977577047796\
    5 -51 966;13414096208007 -51 967;3973265631613 -51 969;165868659113 -51 968;-1366660973705 -5\
    0 969;6847035745583 -51 970;-128663833155 -50 1004;2022012523331 -50 1005;4599324107749 -51 10\
    08;6392850464971 -50 1009;6429259281235 -50 1006;2560444723923 -51 1007;-5227628685499 -50 101\
    0;-369414869241 -48 1011;877516407125 -48 1014;-11536379953913 -51 1015;-2702278103689 -51 101\
    2;5831848100821 -50 1013;-10488220627949 -51 1016;-9425720547069 -51 1017;10401450064743 -51 1\
    018;1248797406267 -51 1019;3435549766913 -49 1021;3142919838175 -51 1020;11287279043879 -51 10\
    22;-324680600083 -50 1023;-25146193967 -48 1025;3875677719321 -50 1024;6743852916007 -50 1026;\
    10734361927977 -51 1027;-5618979773181 -50 1028;45943970077 -47 1030;-658376437067 -47 1029;-5\
    882162478305 -51 1031;1669333178163 -50 1033;-7429751338107 -50 1032;16917189110719 -51 1034;3\
    451903186055 -51 1035;-1455556393093 -50 1036;6454636013117 -50 1037;-3634776764385 -51 1039;-\
    1343631381095 -48 1038"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (18 : Fin 339) 18 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (18 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (18 : Fin 339)) 4503599627370496 true 18 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-9001519351185 -50 1040;144563355\
    001 -48 1041;-12662063156813 -51 1043;689977305527 -47 1042;4425471569813 -51 1044;58188787867\
    19 -50 1045;6848253651567 -51 1046;1418498249607 -50 971;-10388689166761 -51 972;525187105770\
    3 -51 975;485879053865 -50 976;2620515038197 -50 973;-6789137318147 -50 974;569438181889 -51 9\
    75;-3441600598635 -51 976;-10071636466343 -50 979;3907472991597 -51 980;8944166181471 -51 977;\
    -8351175774165 -51 978;14765498150101 -51 979;-6350663020181 -51 980;12056895482719 -51 981;-4\
    836482956425 -50 982;-4223144837801 -51 984;239076867075 -51 983;2310068037787 -51 984;-768453\
    8368699 -51 985;-666141024937 -50 987;-6475754899755 -51 986;-1674913616559 -49 987;-126000156\
    3051 -51 988;3257643496071 -51 989;261645248643 -50 991;-10021186214917 -51 990;2591383906575 \
    -50 991;-393154885907 -51 993;-5879361585847 -51 992;4171370027631 -50 993;17299796578661 -51 \
    994;2407176851217 -49 995;-6081215688479 -51 996;-780820290169 -49 998;-118862488257 -49 997;6\
    525345216795 -51 998;174514649043 -46 999;3181177146375 -49 1001;1783943571159 -48 1000;-58947\
    76277 -49 1001;124164107157 -48 1002;4412116331629 -50 1003;-244533111349 -50 1047;30469472585\
    3 -47 1049;-3413023934577 -50 1048;10244177805277 -51 1050;-2344235888993 -50 1052;-7456308503\
    5 -45 1051;16149784801645 -51 1053;990942662419 -48 1055;-4963972062507 -50 1054;190607137324\
    5 -51 1056;2948906828635 -49 1058;-7425856514485 -51 1057;1032464529937 -51 1059;-265241888084\
    5 -50 1060"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (18 : Fin 339) 82 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (18 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (18 : Fin 339)) 4503599627370496 true 82 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-14353870455019 -51 1062;14212563\
    261999 -51 1061;-3794203255483 -51 1063;456116148087 -46 1065;-2616874508817 -51 1064;13624027\
    38879 -51 1066;4048936802849 -50 1068;-2818032526863 -50 1067;1946133465679 -49 1069;-92037625\
    63229 -51 1071;-15710189175 -45 1070;12477952300697 -51 1072;-55345171357 -50 1073;-3564941803\
    13 -48 1075;2050381714503 -48 1074;-4312404380991 -51 1076;835584344033 -51 1078;524712901181\
    7 -51 1077;8239875456903 -51 1079;-10918212774589 -51 1080;1926365468903 -50 1082;129076082700\
    83 -51 1081;-1996590745119 -51 1083;-198398969999 -47 1084;2119779227829 -49 1086;25133622661\
    3 -49 1085;-5184195225645 -51 1004;-799221320553 -50 1005;-1101422030587 -49 1010;-52748936151\
    7 -49 1011;505604147601 -46 1006;-9309102183431 -51 1007;313214005555 -50 1008;4514095735039 -\
    50 1009;-5848200805431 -51 1016;-6843527373307 -50 1017;154522819113 -45 1012;8194462868885 -5\
    1 1013;1851636957529 -51 1014;6087460362425 -51 1015;-3471148238635 -50 1018;-11850447629579 -\
    51 1019;-563208468809 -50 1022;-2263911827525 -48 1020;3590926062261 -50 1021;2751133639141 -5\
    1 1023;948965637159 -50 1026;-1586203339915 -50 1024;99662747277 -49 1025;1459353185003 -51 10\
    27;-438974316379 -51 1028;-4060657573323 -51 1031;4527878345629 -51 1029;17714147277957 -51 10\
    30;-550402888673 -47 1034;948897243321 -48 1032;532907662545 -50 1033;63263291407 -45 1035;-37\
    73217485005 -51 1036;206123402211 -47 1037;-250381857671 -46 1040;-508758387543 -50 1038;10810\
    650231723 -51 1039;3854896113651 -50 1041"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (18 : Fin 339) 146 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (18 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (18 : Fin 339)) 4503599627370496 true 146 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-1312455370191 -50 1044;-3842\
    611892107 -51 1042;-3880610970649 -50 1043;-394051416177 -46 1045;-1699006012519 -49 1046;\
    -727062704299 -48 1087;-3027664884033 -49 1089;-555119556805 -51 1088;-325843362187 -47 10\
    89;2644364604255 -49 1091;4121755496937 -51 1090;5634416474505 -50 1091;-14830003229 -46 1\
    092;1164102529449 -51 1092;2990850132235 -50 1093;488278913753 -51 1095;6459820215169 -51 \
    1094;-14901061788517 -51 1095;2134091110305 -49 1096;-689924154467 -51 1098;-63400558747 -\
    48 1097;4731247329149 -51 1098;-4484201789011 -51 1099;-6613896657115 -51 1099;-493291475\
    3 -48 1100;8900614803307 -51 1102;-700845556495 -50 1101;1814443648143 -50 1102;-777455483\
    9963 -51 1104;-5137097571441 -50 1103;4000922338483 -49 1104;2965890989767 -50 1105;763902\
    3953489 -50 1106;466273072795 -48 1106;2477003543227 -49 1107;-3189413509897 -50 1109;6100\
    92168809 -51 1108;-12873942884425 -51 1109;-11828983668379 -51 1110;7870420817933 -51 1112\
    \x3b-491341657861 -47 1111;271687692243 -46 1112;-2911555421213 -49 1113;-14923893483533 -\
    51 1114;2514474367 -43 1114;-505892048989 -47 1047;3800263092173 -51 1050;1115922745013 -4\
    9 1048;-528927488285 -48 1049;-364167667159 -51 1053;415562197227 -50 1051;-1167854867172\
    5 -51 1052;-513642313775 -47 1054;2388584878055 -50 1055;-8307896566193 -51 1056;-24408024\
    71559 -51 1059;4409610140993 -50 1057;3067155466367 -51 1058;1193490263297 -50 1060;-47365\
    3758523 -49 1063;4248168371903 -51 1061;2397030704335 -50 1062;-11640735471797 -51 1064;26\
    57875376809 -51 1065"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (18 : Fin 339) 210 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (18 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (18 : Fin 339)) 4503599627370496 true 210 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-707687693927 -51 1066;4595830615\
    567 -51 1069;7005541500263 -51 1067;-11398792828755 -51 1068;5379488981501 -51 1072;-518506283\
    2509 -50 1070;-1722938031069 -50 1071;-2880970976897 -51 1073;-1166161986467 -51 1074;17888362\
    113983 -51 1075;-309323365947 -48 1076;264986751951 -47 1079;251148085467 -50 1077;-2762006991\
    325 -51 1078;-3507374670315 -51 1080;-10558301678333 -51 1083;-115118354393 -49 1081;447997687\
    311 -50 1082;870546899749 -50 1084;8483744129859 -51 1085;10213218895269 -50 1086;249029359582\
    1 -51 1115;9887536561273 -51 1117;4122183321637 -51 1116;-3253943247943 -50 1117;-257858175560\
    3 -51 1119;-6955466974843 -51 1118;-12828057662561 -51 1119;-5440805841577 -51 1121;7645835498\
    871 -51 1120;-872311881745 -48 1121;262775886799 -51 1122;192495254027 -49 1124;-356178617191\
    5 -49 1123;-1752233535903 -50 1124;12994154339053 -51 1125;124962985711 -47 1127;-18998251809\
    5 -49 1126;9352651801 -44 1127;-4627281238181 -50 1129;-15675847369359 -51 1128;-606803499383 \
    -51 1129;-5565855879597 -51 1130;-482401434273 -51 1132;-330738459927 -51 1131;7097042962781 -\
    51 1132;-52767321467 -47 1134;380702500607 -48 1133;8781144232167 -51 1134;3078771403121 -50 1\
    135;-2183385541987 -51 1137;-647073435965 -51 1136;-3789319686901 -49 1137;-120982489551 -48 1\
    138;3464534689507 -49 1140;2004911177597 -49 1139;-4185143632167 -50 1140;-985576803527 -50 11\
    41;-8548073169417 -51 1143;-968439463909 -49 1142;-9780209911121 -51 1143;-5035014637205 -51 1\
    144;-1145333345619 -50 1146;-246081195461 -47 1145"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (18 : Fin 339) 274 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (18 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (18 : Fin 339)) 4503599627370496 true 274 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 320. -/
noncomputable def part320 : List (ℕ × ℚ) := packedIndices% "-453339341051 -51 1146"

theorem part320_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (18 : Fin 339) 338 1 (by decide) = part320 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (18 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (18 : Fin 339)) 4503599627370496 true 338 1 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++
    part256 ++ part320

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-2744006032289 -51 1146;-2460\
    81195461 -47 1145;-5035014637205 -51 1144;-9164141540269 -50 1143;-968439463909 -49 1142;-9855\
    76803527 -50 1141;2743925746847 -50 1140;2004911177597 -49 1139;-120982489551 -48 1138;-173406\
    64289591 -51 1137;-647073435965 -51 1136;3078771403121 -50 1135;7936867088695 -51 1134;3807025\
    00607 -48 1133;1653660382127 -49 1132;-330738459927 -51 1131;-5565855879597 -51 1130;-98613659\
    75745 -51 1129;-15675847369359 -51 1128;199784200119 -47 1127;-189982518095 -49 1126;129941543\
    39053 -51 1125;-1367243027849 -50 1124;-3561786171915 -49 1123;262775886799 -51 1122;-12419300\
    895537 -51 1121;7645835498871 -51 1120;-3851659854541 -49 1119;-6955466974843 -51 1118;3379650\
    065387 -51 1117;4122183321637 -51 1116;2490293595821 -51 1115;-14280188045581 -51 1114;-291155\
    5421213 -49 1113;16564426969709 -51 1112;-491341657861 -47 1111;-11828983668379 -51 1110;-1925\
    2769904219 -51 1109;610092168809 -51 1108;2477003543227 -49 1107;9504116244669 -50 1106;296589\
    0989767 -50 1105;8229134513969 -51 1104;-5137097571441 -50 1103;12529502099593 -51 1102;-70084\
    5556495 -50 1101;-4932914753 -48 1100;-5549049223063 -50 1099;2020661587341 -50 1098;-63400558\
    747 -48 1097;2134091110305 -49 1096;-3603195718691 -49 1095;6459820215169 -51 1094;29908501322\
    35 -50 1093;689542426121 -51 1092;10923145683015 -50 1091;4121755496937 -51 1090;-433103833278\
    1 -49 1089;-555119556805 -51 1088;-727062704299 -48 1087;14452777350927 -50 1086;948908903631\
    1 -51 1085;-716644860243 -50 1084;-3138723105863 -49 1083;1187181578107 -49 1082;1244713485251\
    1 -51 1081;-1803198430613 -48 1080;12479663488119 -51 1079;-481605661823 -49 1078;574942518275\
    1 -51 1077;-6786991308567 -51 1076;15036408671479 -51 1075;15236891729557 -51 1074;-2991661319\
    611 -51 1073;8928720641099 -50 1072;-12649638625367 -51 1071;-5687788886109 -50 1070;123803644\
    78283 -51 1069;-3300919223057 -51 1068;1369476446537 -51 1067;81839380619 -48 1066;17253592115\
    593 -51 1065;-7128804990307 -50 1064;-5688818289575 -51 1063;-9559809046349 -51 1062;923036581\
    6951 -50 1061;-364732154387 -48 1060;-704168970811 -50 1059;14862782780907 -51 1058;1393363767\
    501 -51 1057;-1600456298237 -49 1056;6352355527731 -50 1055;-9073110572707 -50 1054;7892808567\
    243 -50 1053;-16367020449711 -51 1052;-1970456523893 -50 1051;7022220448725 -50 1050;804619634\
    21 -48 1049;-1181178444551 -50 1048;-4291669503261 -50 1047;52229601491 -51 1046;-48594387211\
    3 -50 1045;1800560829431 -51 1044;-20423285098111 -51 1043;7197024996325 -51 1042;443314953365\
    5 -50 1041;-13007629073921 -50 1040;3587936733669 -50 1039;-5883283911923 -50 1038;81036232308\
    05 -50 1037;-6684330271191 -51 1036;7500753836103 -51 1035;8110742891951 -51 1034;55056021017\
    7 -48 1033;-3634162364823 -50 1032;-2485705012907 -49 1031;18449250799189 -51 1030;-6006144647\
    443 -51 1029;-11676933862741 -51 1028;3048428778245 -49 1027;3846409276583 -49 1026;4937035934\
    3 -49 1025;1144737189703 -49 1024;2101772438975 -51 1023;10160862106261 -51 1022;1046202559608\
    7 -50 1021;-14968374782025 -51 1020;-662603138957 -47 1019;3459153587473 -51 1018;-23112775293\
    683 -51 1017;-4084105358345 -49 1016;-85139368617 -45 1015;8871768214529 -51 1014;198581590705\
    27 -51 1013;7187182319543 -51 1012;-1266319099999 -49 1011;-7430472746673 -50 1010;54534731000\
    05 -49 1009;5225752118859 -51 1008;-1687164364877 -49 1007;14518925642851 -50 1006;61139560138\
    9 -49 1005;-5441522891955 -51 1004;4412116331629 -50 1003;124164107157 -48 1002;1587641185049 \
    -48 1001;1783943571159 -48 1000;174514649043 -46 999;3402064056119 -51 998;-118862488257 -49 9\
    97;-6081215688479 -51 996;2407176851217 -49 995;17299796578661 -51 994;7949585169355 -51 993;-\
    5879361585847 -51 992;1426514577609 -49 991;-10021186214917 -51 990;3257643496071 -51 989;-126\
    0001563051 -51 988;-4015968258055 -50 987;-6475754899755 -51 986;-7684538368699 -51 985;-95653\
    8400007 -50 984;239076867075 -51 983;-4836482956425 -50 982;12056895482719 -51 981;-3053987535\
    73 -48 980;-5377774782585 -51 979;-8351175774165 -51 978;8944166181471 -51 977;-2469842490905 \
    -51 976;727663654949 -48 975;-6789137318147 -50 974;2620515038197 -50 973;-10388689166761 -51 \
    972;1418498249607 -50 971;6847035745583 -51 970;1239943684203 -51 969;165868659113 -51 968;134\
    14096208007 -51 967;-3734553909759 -49 966;-1820010758329 -50 965;477021492249 -51 964;6654045\
    690067 -51 963;-10497278729985 -51 962;-6430412781831 -51 961;-1621099827559 -48 960;-23093604\
    6479 -50 959;360024953749 -50 958;3615125940101 -51 957;4222599755341 -49 956;-3768395158841 -\
    50 867;-293349225177 -50 676;-12397515163911 -51 674;11998535581657 -51 477;-8756095918015 -5\
    1 475;-1137890350897 -51 375;1319329395819 -49 277"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2743925746847 -50 27030391858663424;-\
    2744006032289 -51 27030391858659840;2004911177597 -49 27030391856566272;-246081195461 -47 \
    27030391856562688;-9164141540269 -50 27030391850271232;-968439463909 -49 27030391848174080\
    \x3b-985576803527 -50 27030391728640000;-120982489551 -48 27030391713959936;-503501463720\
    5 -51 27030391713956352;-9861365975745 -51 27030323413942272;-15675847369359 -51 270303234\
    11845120;199784200119 -47 27030323407650816;-189982518095 -49 27030323405553664;-136724302\
    7849 -50 27030323139215360;1653660382127 -49 27030323139186688;-17340664289591 -51 2703032\
    3139183104;-3561786171915 -49 27030323137118208;-330738459927 -51 27030323137089536;-64707\
    3435965 -51 27030323137085952;7936867088695 -51 27030323130794496;380702500607 -48 2703032\
    3128697344;12994154339053 -51 27030323009191936;262775886799 -51 27030323002900480;-556585\
    5879597 -51 27030322994483200;3078771403121 -50 27030322994479616;-12419300895537 -51 2703\
    0318850510848;7645835498871 -51 27030318848413696;3379650065387 -51 27030318844219392;4122\
    183321637 -51 27030318842122240;-3851659854541 -49 27030318835830784;-6955466974843 -51 27\
    030318833733632;2490293595821 -51 27030318699515904;-14280188045581 -51 27025993950564352;\
    610092168809 -51 27025993948467200;-491341657861 -47 27025993940078592;14452777350927 -50 \
    27025993818443776;9489089036311 -51 27025993816346624;-19252769904219 -51 2702599381427814\
    4;12479663488119 -51 27025993814249472;-481605661823 -49 27025993812152320;5749425182751 -\
    51 27025993810055168;4009534546257 -51 27025993805860864;1187181578107 -49 270259938037637\
    12;12447134852511 -51 27025993801666560;-11828983668379 -51 27025993747169280;-18031984306\
    13 -48 27025993742974976;-2911555421213 -49 27025993738752000;-716644860243 -50 2702599373\
    4557696;2477003543227 -49 27025993671643136;-6786991308567 -51 27025993667448832;-55490492\
    23063 -50 27025925499551744;-63400558747 -48 27025925497454592;17253592115593 -51 27025925\
    367431168;-7128804990307 -50 27025925365334016;-1647495114893 -51 27025925363236864;-95598\
    09046349 -51 27025925361139712;9230365816951 -50 27025925359042560;9504116244669 -50 27025\
    925231087616;6459820215169 -51 27025925229019136;-700845556495 -50 27025925228990464;-7041\
    68970811 -50 27025925224824832;12529502099593 -51 27025925224796160;-5137097571441 -50 270\
    25925220601856;15036408671479 -51 27025925098967040;15236891729557 -51 27025925096869888;-\
    3603195718691 -49 27025925094801408;12380364478283 -51 27025925094772736;14862782780907 -5\
    1 27025925092704256;-3300919223057 -51 27025925092675584;1393363767501 -51 270259250906071\
    04;1369476446537 -51 27025925090578432;26086575796167 -51 27025925086384128;-1264963862536\
    7 -51 27025925084286976;-5687788886109 -50 27025925082189824;2134091110305 -49 27025925027\
    692544;-364732154387 -48 27025925023498240;2965890989767 -50 27025925019275264;-2991661319\
    611 -51 27025925015080960;2990850132235 -50 27025924960583680;-1600456298237 -49 270259249\
    56389376;-4932914753 -48 27025924952166400;81839380619 -48 27025924947972096;689542426121 \
    -51 27025920936120320;-555119556805 -51 27025920934023168;4121755496937 -51 27025920925634\
    560;6352355527731 -50 27025920803999744;-9073110572707 -50 27025920801902592;-433103833278\
    1 -49 27025920799834112;7022220448725 -50 27025920799805440;80461963421 -48 27025920797708\
    288;-1181178444551 -50 27025920795611136;9407977125129 -49 27025920791416832;-163670204497\
    11 -51 27025920789319680;-1970456523893 -50 27025920787222528;-727062704299 -48 2702592065\
    7199104;-4291669503261 -50 27025920653004800;52229601491 -51 27023794860199936;-1300762907\
    3921 -50 27023794858102784;-5883283911923 -50 27023794856005632;1800560829431 -51 27023794\
    849714176;7197024996325 -51 27023794847617024;4412116331629 -50 27023794725982208;20052715\
    66831 -48 27023794721816576;3402064056119 -51 27023794721787904;174514649043 -46 270237947\
    19690752;-118862488257 -49 27023794717593600;-8694043361945 -51 27023794713399296;12416410\
    7157 -48 27023794711302144;1783943571159 -48 27023794709204992;8103623230805 -50 270237946\
    46290432;-6081215688479 -51 27023794642096128;3048428778245 -49 27023657689710592;38464092\
    76583 -49 27023657687613440;1144737189703 -49 27023657685516288;-1260001563051 -51 2702365\
    7555492864;-3917227539369 -50 27023657551298560;-6475754899755 -51 27023657547104256;-6684\
    330271191 -51 27023657421246464;10160862106261 -51 27023657419177984;-2485705012907 -49 27\
    023657419149312;-14968374782025 -51 27023657417080832;-6006144647443 -51 27023657417052160\
    \x3b-956538400007 -50 27023657412886528;18449250799189 -51 27023657412857856;811074289195\
    1 -51 27023657410760704;-3634162364823 -50 27023657408663552;2101772438975 -51 27023657349\
    971968;-7684538368699 -51 27023657345777664;7500753836103 -51 27023657341554688;2407176851\
    217 -49 27023657287028736;10462025596087 -50 27023657282863104;1426514577609 -49 270236572\
    82834432;239076867075 -51 27023657278668800;-10021186214917 -51 27023657278640128;12354066\
    850771 -51 27023657274445824;17299796578661 -51 27023657272348672;-5879361585847 -51 27023\
    657270251520;-662603138957 -47 27023657215754240;-4836482956425 -50 27023657211559936;-116\
    76933862741 -51 27023657207336960;3257643496071 -51 27023657203142656;3459153587473 -51 27\
    023648831311872;-1266319099999 -49 27023648829214720;-1687164364877 -49 27023648827117568;\
    -23112775293683 -51 27023648820826112;19858159070527 -51 27023648818728960;12056895482719 \
    -51 27023648697094144;5453473100005 -49 27023648692928512;-2469842490905 -51 2702364869289\
    9840;-6789137318147 -50 27023648688705536;-986513702509 -48 27023648684511232;-83511757741\
    65 -51 27023648680316928;611395601389 -49 27023648617402368;-10388689166761 -51 2702364861\
    3208064;-1524119431029 -51 27022695208062976;-1820010758329 -50 27022695205965824;40434897\
    14893 -50 27022695199674368;165868659113 -51 27022695197577216;477021492249 -51 2702269513\
    0468352;-230936046479 -50 27022145720713216;3615125940101 -51 27022145718616064;6654045690\
    067 -51 27022145452249088;-6430412781831 -51 27022145450151936;-3768395158841 -50 27022145\
    448054784;-293349225177 -50 27022145443860480;-12397515163911 -51 27022145441763328;-11378\
    90350897 -51 27022145374654464;-10497278729985 -51 22518270944875008;727663654949 -48 2251\
    8270944870976;5225752118859 -51 22518270944870920;-7430472746673 -50 22518270944870913;-16\
    21099827559 -48 22518270942777856;2620515038197 -50 22518270942773824;14518925642851 -50 2\
    2518270942773761;11998535581657 -51 22518270938583552;360024953749 -50 22518270938579968;4\
    36749178993 -48 22518270938579464;-4084105358345 -49 22518270938579457;-8756095918015 -51 \
    22518270936486400;4222599755341 -49 22518270936482816;8944166181471 -51 22518270936482368;\
    7187182319543 -51 22518270936482305;1319329395819 -49 22518270869377536;1418498249607 -50 \
    22518270869373504;-5441522891955 -51 22518270869373441"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 18 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ)
    orbit (18 : Fin 339) 18 321 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (18 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (18 : Fin 339) 18 64 257 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (18 : Fin
      339) 82 64 193 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (18 : Fin
      339) 146 64 129 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (18 : Fin
      339) 210 64 65 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (18 : Fin
      339) 274 64 1 (by decide)]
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

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows018Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows019Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 19 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "19257762620271 -52 1147;27442\
    94778373 -50 959;5235586142961 -51 1148;9249493940043 -51 278;-6127185916357 -51 376;46556\
    59890347 -51 963;224958148147 -51 1150;-2607775204251 -51 961;5160361777697 -51 1149;56518\
    94952787 -51 963;-1142122898571 -50 1150;-1822637781591 -50 478;2452849585507 -50 677;-339\
    3266364787 -51 476;-37563756093 -51 675;5703478735147 -51 478;-6489405040795 -51 677;-1160\
    8267878553 -51 868;-305542534011 -47 1151;12118028997573 -51 1153;5439327450669 -50 1152;1\
    627813944209 -51 1153;2194222655871 -51 1154;276855894435 -51 1156;14586652041 -45 1155;22\
    89764389165 -51 1156;-1050986974157 -50 1157;1564257248143 -51 1191;15886713799 -51 1192;1\
    30178051661 -49 1195;270572746837 -49 1196;-1836218822773 -51 1193;80277627277 -49 1194;12\
    87514546509 -51 1197;-3024865732635 -50 1198;-8323208654783 -51 1201;-6531464841513 -51 12\
    02;-20586417405 -50 1199;-3238730644939 -50 1200;3179507401531 -51 1203;-2361768524069 -5\
    1 1204;-1149394175597 -49 1205;-2456367593335 -51 1206;4909015292681 -51 1208;49716018834\
    3 -49 1207;6099287835835 -51 1209;1925516304809 -49 1210;-1397138963419 -51 1212;-45848109\
    00283 -50 1211;11847692653 -43 1213;9537787862015 -51 1214;1104056472275 -50 1215;29151471\
    07979 -50 1217;-317227485229 -47 1216;-1698597744395 -51 1218;862239906535 -49 1220;-77627\
    2277925 -49 1219;1807230075663 -49 1221;-769743365001 -51 1222;5414923690221 -51 1223;3390\
    08853503 -51 1224;2719835785699 -49 1226;3923939827715 -51 1225;-2497820273013 -49 1227"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (19 : Fin 339) 19 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (19 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (19 : Fin 339)) 4503599627370496 true 19 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "58532727387 -51 1228;-67644455115\
    5 -49 1230;-1951844170805 -51 1229;772113908485 -48 1231;-728881581345 -50 1232;-2125568502457\
    1 -51 1233;2693223873439 -50 1158;2093939181217 -50 1159;597433326897 -48 1162;360070147611 -4\
    9 1163;-1967161472833 -50 1160;-6981204667207 -51 1161;4346119800003 -51 1162;-6288096010987 -\
    51 1163;-4299716030485 -50 1166;-1014163527365 -50 1167;-2899733403945 -50 1164;-863595866869 \
    -51 1165;-118936293089 -51 1166;-3262753731163 -50 1167;5503446968099 -51 1168;538823788799 -4\
    9 1169;-2606541124133 -50 1171;230306677183 -51 1170;1920026325395 -50 1171;1093130155069 -50 \
    1172;1748574567043 -49 1174;-740663354445 -48 1173;-739695899451 -48 1174;1502317761045 -50 11\
    75;1021752457565 -51 1176;-2727559161141 -50 1178;1753315143681 -51 1177;58271216853 -48 1178;\
    -5816665584935 -51 1180;638408577527 -48 1179;4477513345893 -50 1180;-2223067990577 -51 1181;-\
    1398438274409 -50 1182;180726397207 -51 1183;-6101682103969 -51 1185;-1423818012867 -48 1184;1\
    342366063677 -49 1185;-2611942415087 -51 1186;3756272852291 -51 1188;-289411977927 -49 1187;-7\
    7363899607 -46 1188;-2135775977093 -50 1189;15715069261315 -51 1190;1598171511027 -50 1234;-53\
    28777752741 -51 1236;-9860997573597 -51 1235;-90935344951 -48 1237;-651322830953 -49 1239;1264\
    347990377 -49 1238;-9243847806395 -51 1240;-1077137336987 -48 1242;604488684199 -51 1241;12115\
    099707235 -51 1243;4235697587511 -50 1245;-6478189237805 -51 1244;2790697230253 -51 1246;72931\
    83928035 -51 1247;-843311345341 -49 1249"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (19 : Fin 339) 83 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (19 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (19 : Fin 339)) 4503599627370496 true 83 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "2811468907121 -50 1248;2652896469\
    103 -50 1250;130995881143 -48 1252;-8009710168207 -51 1251;-2234125333033 -51 1253;22918314008\
    65 -50 1255;1950747253297 -51 1254;2032367520557 -51 1256;-2262273154325 -51 1258;-35324070830\
    23 -51 1257;2599238466713 -50 1259;669408305673 -50 1260;-6904709610423 -51 1262;132813983571\
    1 -49 1261;-4113913922789 -51 1263;1399892013559 -51 1265;231394817909 -49 1264;4498098243055 \
    -51 1266;-1860412798051 -49 1267;300049539525 -46 1269;-1944222983483 -51 1268;1741348652619 -\
    49 1270;786225346991 -51 1271;-4322137823665 -51 1273;579501374077 -51 1272;-710169030057 -48 \
    1191;-6809708203839 -51 1192;2582125662271 -51 1197;-1123287470171 -49 1198;-3195535946903 -5\
    1 1193;-226251164745 -46 1194;1517395867163 -51 1195;5057218038661 -50 1196;-138817947723 -48 \
    1203;-6500242842541 -51 1204;4958209333805 -51 1199;-1892692836485 -50 1200;-3061741180319 -5\
    1 1201;7452601210803 -51 1202;-2450147420705 -49 1205;-7377088332399 -51 1206;1674364587473 -5\
    0 1209;376613377335 -48 1207;3968979747907 -51 1208;947147721841 -50 1210;5680654338989 -50 12\
    13;615570339265 -50 1211;2019018648805 -51 1212;2699061317247 -50 1214;1199544418975 -51 1215;\
    -4906600358173 -51 1218;762812031763 -51 1216;7999254654761 -51 1217;1514222601191 -50 1221;20\
    62822746707 -51 1219;-9680199062415 -51 1220;603708327455 -49 1222;-1971471761587 -51 1223;241\
    9556931201 -51 1224;-2984347196111 -50 1227;-4369594499185 -51 1225;1056649371753 -50 1226;439\
    924406923 -51 1228;-1696216314685 -50 1231"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (19 : Fin 339) 147 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (19 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (19 : Fin 339)) 4503599627370496 true 147 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "581533796321 -50 1229;8426377798\
    5 -48 1230;3459799400391 -51 1232;-747719224709 -51 1233;1028183341095 -49 1274;-518574584643\
    1 -51 1276;4786798855305 -51 1275;-2335805864889 -49 1276;1555314330013 -49 1278;-89603141263 \
    -49 1277;-102116006861 -49 1278;-265942866543 -46 1279;-15252408346971 -51 1279;8971369315963 \
    -51 1280;-13058709919 -45 1282;5887555316063 -51 1281;-3365509521357 -51 1282;-1927577497725 -\
    50 1283;94727620265 -49 1285;3011102208541 -51 1284;1006305529013 -49 1285;1454988186347 -51 1\
    286;-809442660445 -50 1286;885949873723 -51 1287;-173172440477 -50 1289;84409848383 -50 1288;3\
    175943916629 -51 1289;2647469357371 -51 1291;-3890514875195 -50 1290;-700018066763 -48 1291;-3\
    658679669053 -51 1292;380746741067 -49 1293;-865523500813 -51 1293;2601750379193 -49 1294;2601\
    49108629 -51 1296;-1851555179703 -51 1295;757909355661 -50 1296;417574565275 -49 1297;41221678\
    51719 -51 1299;-334687503763 -47 1298;394783247077 -50 1299;7558902137917 -51 1300;-3572789324\
    389 -51 1301;3027910212435 -51 1301;-57417172417 -49 1234;5310498306709 -51 1237;536383537937 \
    -48 1235;9486185602747 -51 1236;2882593918587 -50 1240;-6984343276075 -50 1238;-75803115355 -5\
    1 1239;-1803430060039 -50 1241;-4585769960907 -49 1242;19834618259 -47 1243;88925043679 -46 12\
    46;-368353866525 -48 1244;-11428803701 -50 1245;92415940053 -45 1247;-1492072093659 -50 1250;2\
    344235816701 -51 1248;1346785954117 -49 1249;4028307191971 -51 1251;3485551569625 -51 1252;356\
    3383573281 -51 1253"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (19 : Fin 339) 211 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (19 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (19 : Fin 339)) 4503599627370496 true 211 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "4519985443993 -51 1256;1382259571\
    7999 -51 1254;-124187794307 -51 1255;-2370526422935 -51 1259;-953400959429 -51 1257;-381206739\
    071 -51 1258;-406388612843 -47 1260;516608016765 -49 1261;93956379273 -48 1262;1014479015089 -\
    51 1263;3889334996259 -51 1266;-338497980893 -51 1264;-1353319432345 -51 1265;52689566653 -45 \
    1267;406415413615 -48 1270;-6280472429301 -51 1268;6827176379097 -51 1269;996092142047 -50 127\
    1;-1383322612625 -51 1272;-3707918565597 -51 1273;1068809252693 -50 1302;9878221035853 -51 130\
    4;-3187226237197 -51 1303;70280746095 -48 1304;10128126653503 -51 1306;5705068447897 -51 1305;\
    -1550975509811 -50 1306;-30287643001 -50 1308;1071277082231 -49 1307;5176461732277 -50 1308;-5\
    75693645863 -48 1309;379879295557 -48 1311;-4720385648225 -51 1310;1071458490079 -49 1311;-427\
    9504804635 -51 1312;1123603628949 -50 1314;143975000759 -51 1313;-2986026768731 -50 1314;-1174\
    370245895 -50 1316;-2373086900939 -51 1315;1625810776103 -51 1316;-69508816911 -47 1317;-29666\
    76565117 -51 1319;1483448093 -46 1318;-1546808840931 -50 1319;-4876672366087 -51 1321;16222836\
    61335 -49 1320;949629518987 -49 1321;655531928221 -49 1322;-2316183363121 -50 1324;-2770004594\
    249 -51 1323;-1124420813659 -51 1324;3377055106711 -49 1325;-3681847831883 -50 1327;7421381887\
    23 -50 1326;-1808510611875 -51 1327;-11255201740181 -51 1328;-7148196490061 -51 1330;-14714727\
    85941 -51 1329;1536341724437 -50 1330;156706031043 -45 1331;-4745999722227 -51 1333;-101267265\
    8181 -49 1332;3386687380451 -51 1333"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (19 : Fin 339) 275 64 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (19 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (19 : Fin 339)) 4503599627370496 true 275 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-84957021361 -47 1333;-10\
    12672658181 -49 1332;156706031043 -45 1331;-4075513041187 -51 1330;-1471472785941 -51 1329\
    \x3b-11255201740181 -51 1328;-9172206275641 -51 1327;742138188723 -50 1326;3377055106711 -\
    49 1325;-5756787539901 -51 1324;-2770004594249 -51 1323;655531928221 -49 1322;-10781542901\
    39 -51 1321;1622283661335 -49 1320;-6060294246979 -51 1319;1483448093 -46 1318;-6950881691\
    1 -47 1317;-722929715687 -51 1316;-2373086900939 -51 1315;-931211569891 -49 1314;143975000\
    759 -51 1313;-4279504804635 -51 1312;1831217081193 -49 1311;-4720385648225 -51 1310;-57569\
    3645863 -48 1309;1286543522319 -48 1308;1071277082231 -49 1307;7026175633881 -51 1306;5705\
    068447897 -51 1305;10440467004613 -51 1304;-3187226237197 -51 1303;1068809252693 -50 1302;\
    -272439555977 -50 1301;7558902137917 -51 1300;4911734345873 -51 1299;-334687503763 -47 129\
    8;417574565275 -49 1297;1775967819951 -51 1296;-1851555179703 -51 1295;2601750379193 -49 1\
    294;657463463455 -51 1293;-3658679669053 -51 1292;-2952675176733 -51 1291;-3890514875195 -\
    50 1290;2829599035675 -51 1289;84409848383 -50 1288;885949873723 -51 1287;-163897134543 -5\
    1 1286;550516574639 -48 1285;3011102208541 -51 1284;-1927577497725 -50 1283;-420126695617\
    3 -51 1282;5887555316063 -51 1281;8971369315963 -51 1280;-23762580076347 -51 1279;90824895\
    197 -45 1278;-89603141263 -49 1277;-14528969305987 -51 1276;4786798855305 -51 1275;1028183\
    341095 -49 1274;-4015028194631 -50 1273;-200955309637 -49 1272;2778409631085 -51 1271;2554\
    179479849 -49 1270;16428761643897 -51 1269;-514043463299 -47 1268;-1017379731603 -49 1267;\
    4193716619657 -50 1266;23286290607 -50 1265;587081290743 -51 1264;-774858726925 -49 1263;-\
    6153058576239 -51 1262;461186963119 -47 1261;-2581700597071 -50 1260;2827950510491 -51 125\
    9;-660869973349 -49 1258;-1121452010613 -49 1257;3276176482275 -50 1256;4459475007423 -51 \
    1255;492916967853 -46 1254;166157280031 -48 1253;4533518618769 -51 1252;-995350744059 -49 \
    1251;290206093861 -48 1250;62934326097 -46 1249;7967173630943 -51 1248;13207804091427 -51 \
    1247;5636298627981 -51 1246;2112134391905 -49 1245;-9425020170005 -51 1244;12432453599379 \
    -51 1243;-6740044634881 -49 1242;-3002371435879 -51 1241;-3478659969221 -51 1240;-26810944\
    39167 -51 1239;-4455647295321 -50 1238;4583015547101 -51 1237;2078703925003 -50 1236;-5569\
    929270101 -51 1235;1483337166193 -50 1234;-343803191395 -45 1233;2002036237701 -51 1232;13\
    92239319255 -50 1231;-507916995185 -49 1230;-788776578163 -51 1229;249228567155 -50 1228;-\
    7979987742137 -50 1227;6496320943151 -50 1226;-222827335735 -50 1225;21551295193 -44 1224;\
    1721725964317 -50 1223;1645089944819 -51 1222;5128682752517 -50 1221;-6231239436275 -51 12\
    20;-1042266364993 -51 1219;-825649762821 -48 1218;13829548870719 -51 1217;-4312827731901 -\
    51 1216;3407657363525 -51 1215;14935910496509 -51 1214;7197158998573 -50 1213;31093984269\
    3 -50 1212;-1984620280509 -49 1211;4798180331459 -50 1210;9448017010781 -51 1209;221949876\
    0147 -49 1208;1250386943013 -49 1207;-4916727962867 -50 1206;-1799770798151 -48 1205;-4431\
    005683305 -50 1204;2068963819747 -51 1203;460568184645 -50 1202;-5692474917551 -50 1201;-3\
    20713967589 -46 1200;4917036498995 -51 1199;-5271440672977 -50 1198;967410052195 -49 1197;\
    5598363532335 -50 1196;2038108073807 -51 1195;-1729731690683 -49 1194;-1257938692419 -49 1\
    193;-849227686255 -48 1192;-4117094992313 -51 1191;15715069261315 -51 1190;-2135775977093 \
    -50 1189;1280628064867 -51 1188;-289411977927 -49 1187;-2611942415087 -51 1186;-7322178492\
    61 -51 1185;-1423818012867 -48 1184;180726397207 -51 1183;-1398438274409 -50 1182;-2223067\
    990577 -51 1181;3138361106851 -51 1180;638408577527 -48 1179;-2494474293729 -50 1178;17533\
    15143681 -51 1177;1021752457565 -51 1176;1502317761045 -50 1175;269182768141 -49 1174;-740\
    663354445 -48 1173;1093130155069 -50 1172;-343257399369 -49 1171;230306677183 -51 1170;538\
    823788799 -49 1169;5503446968099 -51 1168;-133653664329 -45 1167;-8718368354059 -51 1166;-\
    863595866869 -51 1165;-2899733403945 -50 1164;-4847815420543 -51 1163;9125586415179 -51 11\
    62;-6981204667207 -51 1161;-1967161472833 -50 1160;2093939181217 -50 1159;2693223873439 -5\
    0 1158;-1050986974157 -50 1157;160413767725 -47 1156;14586652041 -45 1155;2194222655871 -5\
    1 1154;6872921470891 -50 1153;5439327450669 -50 1152;-305542534011 -47 1151;-205928764899\
    5 -51 1150;5160361777697 -51 1149;5235586142961 -51 1148;19257762620271 -52 1147;515377742\
    1567 -50 963;-2607775204251 -51 961;2744294778373 -50 959;-11608267878553 -51 868;-1583705\
    869781 -51 677;-37563756093 -51 675;2058203171965 -51 478;-3393266364787 -51 476;-61271859\
    16357 -51 376;9249493940043 -51 278"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-4075513041187 -51 16776556;-14714727\
    85941 -51 16776555;-10531518617417 -51 16776268;-1283207127639 -50 16776267;5884351603399 \
    -49 16776235;-11255201740181 -51 16776203;-1078154290139 -51 16775532;1622283661335 -49 16\
    775531;-23080237865 -42 16775244;-2722534255273 -51 16775243;377496660577 -49 16775211;-93\
    1211569891 -49 16711020;143975000759 -51 16711019;-722929715687 -51 16710892;-237308690093\
    9 -51 16710891;1831217081193 -49 16710732;-4720385648225 -51 16710731;-575693645863 -48 16\
    710699;-4279504804635 -51 16710667;7026175633881 -51 16709996;5705068447897 -51 16709995;1\
    286543522319 -48 16709868;1071277082231 -49 16709867;10440467004613 -51 16709708;-31872262\
    37197 -51 16709707;1068809252693 -50 16709675;-334687503763 -47 16252234;-272439555977 -5\
    0 16252141;-4015028194631 -50 16252140;-200955309637 -49 16252139;15128452265269 -51 16252\
    138;16428761643897 -51 16252136;-514043463299 -47 16252135;7558902137917 -51 16252106;2778\
    409631085 -51 16252103;-1851555179703 -51 16252045;4193716619657 -50 16252043;177596781995\
    1 -51 16251978;23286290607 -50 16251976;587081290743 -51 16251975;417574565275 -49 1625191\
    7;-1017379731603 -49 16251915;2601750379193 -49 16251914;-774858726925 -49 16251911;657463\
    463455 -51 16250187;-3890514875195 -50 16250186;-6153058576239 -51 16250092;461186963119 -\
    47 16250091;-62362333121 -50 16250090;-660869973349 -49 16250088;-1121452010613 -49 162500\
    87;-3658679669053 -51 16250058;-2581700597071 -50 16250055;84409848383 -50 16250026;327617\
    6482275 -50 16250023;2829599035675 -51 16249930;4459475007423 -51 16249928;492916967853 -4\
    6 16249927;885949873723 -51 16249866;166157280031 -48 16249863;3011102208541 -51 16186698;\
    -163897134543 -51 16186605;4533518618769 -51 16186604;-995350744059 -49 16186603;210180667\
    125 -46 16186602;62934326097 -46 16186600;7967173630943 -51 16186599;5887555316063 -51 161\
    86509;5636298627981 -51 16186507;-4201266956173 -51 16186442;2112134391905 -49 16186440;-9\
    425020170005 -51 16186439;-1927577497725 -50 16186381;13207804091427 -51 16186379;89713693\
    15963 -51 16186378;12432453599379 -51 16186375;-23762580076347 -51 16184651;-89603141263 -\
    49 16184650;-6740044634881 -49 16184556;-3002371435879 -51 16184555;2334133323387 -51 1618\
    4554;-2681094439167 -51 16184552;-4455647295321 -50 16184551;4786798855305 -51 16184490;45\
    83015547101 -51 16184487;-14528969305987 -51 16184394;2078703925003 -50 16184392;-55699292\
    70101 -51 16184391;1028183341095 -49 16184330;1483337166193 -50 16184327;-84957021361 -47 \
    15727852;-1012672658181 -49 15727851;-4075513041187 -51 15727848;-1471472785941 -51 157278\
    47;156706031043 -45 15727815;-9172206275641 -51 15727688;742138188723 -50 15727687;-112552\
    01740181 -51 15727627;3377055106711 -49 15727623;-5756787539901 -51 15725804;-277000459424\
    9 -51 15725803;-1078154290139 -51 15725800;1622283661335 -49 15725799;655531928221 -49 157\
    25767;-6060294246979 -51 15725640;1483448093 -46 15725639;-69508816911 -47 15725575;-72292\
    9715687 -51 15662316;-2373086900939 -51 15662315;-931211569891 -49 15662312;143975000759 -\
    51 15662311;1831217081193 -49 15662152;-4720385648225 -51 15662151;-4279504804635 -51 1566\
    2091;-575693645863 -48 15662087;1286543522319 -48 15660268;1071277082231 -49 15660267;7026\
    175633881 -51 15660264;5705068447897 -51 15660263;10440467004613 -51 15660104;-31872262371\
    97 -51 15660103;1068809252693 -50 15660039;-343803191395 -45 8125739;1392239319255 -50 812\
    5738;-788776578163 -51 8125737;15715069261315 -51 8125675;-751039915873 -51 8125673;-28941\
    1977927 -49 8125671;2002036237701 -51 8125641;-2135775977093 -50 8125639;-7979987742137 -5\
    0 8125578;-222827335735 -50 8125577;-732217849261 -51 8125575;6496320943151 -50 8125513;-1\
    423818012867 -48 8125511;249228567155 -50 8125481;-2611942415087 -51 8125479;21551295193 -\
    44 8125449;180726397207 -51 8125447;1721725964317 -50 8123691;5128682752517 -50 8123690;-1\
    042266364993 -51 8123689;-1398438274409 -50 8123627;-193304895589 -47 8123625;63840857752\
    7 -48 8123623;1645089944819 -51 8123593;-2223067990577 -51 8123591;-825649762821 -48 81235\
    30;-4312827731901 -51 8123529;-2494474293729 -50 8123527;13829548870719 -51 8123465;175331\
    5143681 -51 8123463;3407657363525 -51 8123401;1021752457565 -51 8123399;14935910496509 -5\
    1 8060203;7197158998573 -50 8060202;-1984620280509 -49 8060201;1502317761045 -50 8060139;8\
    49305378975 -50 8060137;-740663354445 -48 8060135;9448017010781 -51 8060042;1250386943013 \
    -49 8060041;-343257399369 -49 8060039;2219498760147 -49 8059977;230306677183 -51 8059975;4\
    798180331459 -50 8059945;1093130155069 -50 8059943;-4916727962867 -50 8059913;53882378879\
    9 -49 8059911;-1799770798151 -48 8058155;-4431005683305 -50 8058154;-320713967589 -46 8058\
    153;5503446968099 -51 8058091;-3816349073883 -50 8058089;-863595866869 -51 8058087;-527144\
    0672977 -50 8057994;-1729731690683 -49 8057993;-4847815420543 -51 8057991;5598363532335 -5\
    0 8057929;-6981204667207 -51 8057927;-849227686255 -48 8057865;2093939181217 -50 8057863;-\
    272439555977 -50 7339307;-334687503763 -47 7339305;-4015028194631 -50 7339244;-20095530963\
    7 -49 7339243;15128452265269 -51 7339241;16428761643897 -51 7339240;-514043463299 -47 7339\
    239;7558902137917 -51 7339209;2778409631085 -51 7339207;-1851555179703 -51 7339145;4193716\
    619657 -50 7339143;1775967819951 -51 7339081;23286290607 -50 7339080;587081290743 -51 7339\
    079;417574565275 -49 7339049;-1017379731603 -49 7339047;2601750379193 -49 7339017;-7748587\
    26925 -49 7339015;657463463455 -51 7337259;-3890514875195 -50 7337257;-6153058576239 -51 7\
    337196;461186963119 -47 7337195;-62362333121 -50 7337193;-660869973349 -49 7337192;-112145\
    2010613 -49 7337191;-3658679669053 -51 7337161;-2581700597071 -50 7337159;84409848383 -50 \
    7337097;3276176482275 -50 7337095;2829599035675 -51 7337033;4459475007423 -51 7337032;4929\
    16967853 -46 7337031;885949873723 -51 7336969;166157280031 -48 7336967;-163897134543 -51 7\
    273771;3011102208541 -51 7273769;4533518618769 -51 7273708;-995350744059 -49 7273707;21018\
    0667125 -46 7273705;62934326097 -46 7273704;7967173630943 -51 7273703;5887555316063 -51 72\
    73609;5636298627981 -51 7273607;-4201266956173 -51 7273545;2112134391905 -49 7273544;-9425\
    020170005 -51 7273543;-1927577497725 -50 7273513;13207804091427 -51 7273511;8971369315963 \
    -51 7273481;12432453599379 -51 7273479;-23762580076347 -51 7271723;-89603141263 -49 727172\
    1;-6740044634881 -49 7271660;-3002371435879 -51 7271659;2334133323387 -51 7271657;-2681094\
    439167 -51 7271656;-4455647295321 -50 7271655;4786798855305 -51 7271561;4583015547101 -51 \
    7271559;-14528969305987 -51 7271497;2078703925003 -50 7271496;-5569929270101 -51 7271495;1\
    028183341095 -49 7271433;1483337166193 -50 7271431;160413767725 -47 4062473;14586652041 -4\
    5 4062472;-1050986974157 -50 4062408;6872921470891 -50 4062313;5439327450669 -50 4062312;2\
    194222655871 -51 4062248;-305542534011 -47 4062216;-2059287648995 -51 4060265;516036177769\
    7 -51 4060264;-1583705869781 -51 4060260;-37563756093 -51 4060259;-11608267878553 -51 4060\
    227;-6127185916357 -51 4060163;5235586142961 -51 3996937;19257762620271 -52 3996936;-34380\
    3191395 -45 3144971;1392239319255 -50 3144969;-788776578163 -51 3144968;15715069261315 -5\
    1 3144907;312749080457 -49 3144904;-2135775977093 -50 3144903;-289411977927 -49 3144902;-7\
    979987742137 -50 3144809;-222827335735 -50 3144808;-732217849261 -51 3144806;337277475515\
    3 -49 3144744;-2611942415087 -51 3144743;-1423818012867 -48 3144742;21551295193 -44 314471\
    2;180726397207 -51 3144710;1721725964317 -50 3140875;5128682752517 -50 3140873;-1042266364\
    993 -51 3140872;1645089944819 -51 3140840;-1398438274409 -50 3140811;-193304895589 -47 314\
    0808;-2223067990577 -51 3140807;638408577527 -48 3140806;-825649762821 -48 3140713;-431282\
    7731901 -51 3140712;-2494474293729 -50 3140710;13829548870719 -51 3140648;1753315143681 -5\
    1 3140646;3407657363525 -51 3140616;1021752457565 -51 3140614;14935910496509 -51 3013899;7\
    197158998573 -50 3013897;-1984620280509 -49 3013896;1502317761045 -50 3013835;84930537897\
    5 -50 3013832;-740663354445 -48 3013830;9448017010781 -51 3013737;1250386943013 -49 301373\
    6;-343257399369 -49 3013734;4798180331459 -50 3013704;1093130155069 -50 3013702;2219498760\
    147 -49 3013672;230306677183 -51 3013670;-4916727962867 -50 3013640;538823788799 -49 30136\
    38;-1799770798151 -48 3009803;-4431005683305 -50 3009801;-320713967589 -46 3009800;5503446\
    968099 -51 3009739;-3816349073883 -50 3009736;-863595866869 -51 3009734;-5271440672977 -5\
    0 3009641;-1729731690683 -49 3009640;-4847815420543 -51 3009638;5598363532335 -50 3009576;\
    -6981204667207 -51 3009574;-849227686255 -48 3009544;2093939181217 -50 3009542;23232316764\
    3 -50 1047751;14586652041 -45 1047750;15940065597653 -51 1047591;5439327450669 -50 1047590\
    \x3b-305542534011 -47 1047558;-2059287648995 -51 1031207;5160361777697 -51 1031206;-116082\
    67878553 -51 1031205;-1583705869781 -51 1031202;-37563756093 -51 1031201;-6127185916357 -5\
    1 1031169;5235586142961 -51 523463;19257762620271 -52 523462;2744294778373 -50 27022145720\
    713216;2058203171965 -51 27022145720684544;-20103318189161 -51 27022145720680512;206896381\
    9747 -51 27022145720680456;-3393266364787 -51 27022145718587392;-2899733403945 -50 2702214\
    5718583808;4917036498995 -51 27022145718583304;5153777421567 -50 27022145452249088;2038108\
    073807 -51 27022145452245504;9125586415179 -51 27022145452245056;967410052195 -49 27022145\
    452245000;-2607775204251 -51 27022145450151936;-1967161472833 -50 27022145450148352;-12579\
    38692419 -49 27022145450147848;9249493940043 -51 27022145383043072;2693223873439 -50 27022\
    145383039488;-4117094992313 -51 27022145383038984"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 19 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ)
    orbit (19 : Fin 339) 19 320 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (19 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (19 : Fin 339) 19 64 256 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (19 : Fin
      339) 83 64 192 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (19 : Fin
      339) 147 64 128 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (19 : Fin
      339) 211 64 64 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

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

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows019Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows020Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 20 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "35558252346369 -52 956;1489426614\
    4479 -51 957;3705655006943 -50 277;-5314091991237 -50 375;137998193287 -51 962;10222620640527 \
    -51 963;-501538880531 -47 962;-4828496982539 -50 963;2992052257281 -49 960;6748488977321 -51 9\
    61;-2233990833137 -51 477;-3755495421811 -49 676;-850510951577 -48 477;-480566053529 -49 676;-\
    722052130317 -50 475;-1449887604759 -50 674;-1788461440837 -48 867;-4465140083 -48 964;9494998\
    68545 -51 966;42220596565 -43 966;-1165167202287 -51 965;-1487241414793 -49 967;-180468299528\
    9 -50 969;-14800555394617 -51 969;396504051783 -48 968;1943153682579 -51 970;-946953533007 -5\
    1 1004;-785036508453 -49 1005;-1439797057893 -48 1008;12633519423611 -51 1009;-567655077625 -5\
    0 1010;1901997182619 -49 1011;-628922287373 -49 1006;-11483388268017 -51 1007;6457301700409 -5\
    1 1014;-2248959810799 -50 1015;-3898002513477 -50 1016;-1106891486737 -50 1017;2838189788695 -\
    51 1012;-6037295294017 -51 1013;10751536618609 -51 1018;-775812571359 -49 1019;8970593907603 -\
    51 1021;5019518373955 -50 1022;-12945424099289 -51 1020;-1329443586735 -51 1023;66854035141 -5\
    1 1025;-3915714730585 -51 1026;-3011742783433 -50 1024;10186728616531 -51 1027;543024679687 -4\
    9 1028;5687488626443 -50 1030;-355335924915 -49 1031;-4815581424265 -51 1029;-8824363541619 -5\
    0 1033;-106865965695 -44 1034;-6445351938131 -51 1032;-7846563657345 -50 1035;1176485147535 -5\
    1 1036;1248315824467 -50 1037;642535442485 -48 1039;-269837079969 -46 1040;134177276969 -49 10\
    38;11935850782081 -51 1041"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (20 : Fin 339) 20 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (20 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (20 : Fin 339)) 4503599627370496 true 20 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "1378888608225 -48 1043;-106629218\
    31595 -51 1044;7731511400885 -51 1042;20145067355 -48 1045;99743861041 -51 1046;3955932867951 \
    -50 1004;257675397711 -48 1005;-5794668951199 -50 1010;13217443176537 -51 1011;-904624551653 -\
    51 1008;-2469063461709 -51 1009;1587601241401 -51 1006;2236497239001 -50 1007;-10871000973049 \
    -50 1016;-2083435439313 -51 1017;1686644262523 -50 1014;-5963000609603 -51 1015;-201045473082\
    9 -50 1012;-189733005411 -51 1013;5201664851655 -50 1018;-223335279835 -51 1019;-111509134922\
    7 -51 1022;-11304563894707 -51 1021;4193539896309 -51 1020;-330656694283 -49 1023;177368661478\
    1 -51 1026;-7389117181965 -50 1025;5125421143659 -50 1024;962397041707 -48 1027;159976989713 -\
    45 1028;915469265683 -49 1031;-1706421849477 -49 1030;3335979738847 -49 1029;-12817969094539 -\
    51 1034;-694423341623 -48 1033;-9151858834421 -51 1032;110927657941 -49 1035;14280782514461 -5\
    1 1036;-5468474513003 -51 1037;3224960001761 -51 1040;-994924128277 -49 1039;-12258656910313 -\
    51 1038;-9398856308601 -51 1041;2176341014281 -49 1044;-7854533979915 -51 1043;4482068618717 -\
    51 1042;-11157222857185 -51 1045;8824866276239 -51 1046;5175128889839 -51 1087;-1567498446265\
    9 -51 1089;-10729890905915 -51 1089;9693996685307 -50 1088;-28417066074607 -51 1091;-141489576\
    9723 -50 1091;-977952008675 -48 1090;-16197053746489 -51 1092;1109644247923 -49 1092;286586425\
    6297 -51 1093;8837990046911 -50 1095;983426223477 -50 1095;10729852695 -41 1094;1334767050343\
    9 -51 1096;-4203491308483 -50 1098;-8021032865585 -51 1098"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (20 : Fin 339) 84 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (20 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (20 : Fin 339)) 4503599627370496 true 84 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-2052779894253 -51 1097;-3737\
    323878379 -50 1099;-13805627487769 -51 1099;56090526809 -50 1100;9213016733129 -51 1102;-1\
    348250385617 -51 1102;23644240621957 -51 1101;8568513891783 -51 1104;334628889851 -46 1104\
    \x3b2037931963829 -49 1103;-6052015221949 -51 1105;4315316528005 -50 1106;3917118629623 -5\
    1 1106;-11286751554101 -50 1107;673393565009 -50 1109;-3910208760311 -51 1109;-36649070815\
    5 -47 1108;6458260608465 -51 1110;-7411388548253 -51 1112;-18003827768495 -51 1112;5035530\
    044585 -51 1111;27558033987 -48 1113;-919933008405 -50 1114;-1640938759583 -49 1114;-93708\
    14088311 -51 971;-6366405355467 -51 972;1577941926515 -49 975;-1788379267577 -51 976;40524\
    04711377 -51 975;5606245479791 -51 976;5831509777823 -50 973;-4297730135869 -51 974;-88232\
    9877239 -51 979;3410648139873 -51 980;340270869933 -47 979;3436938202891 -49 980;168044251\
    0503 -49 977;991683794337 -48 978;24024603131705 -51 981;-3747264183197 -51 982;2281422719\
    903 -50 984;-4477233783509 -51 984;421492298205 -51 983;8055922912059 -51 985;263713204862\
    9 -51 987;3015427614939 -50 987;15500423764145 -51 986;6548949883513 -51 988;347134593677\
    1 -50 989;-256893761667 -46 991;3559212915477 -51 991;-133401545119 -48 990;-826468804949\
    7 -51 993;4775875560719 -50 993;13711174129911 -51 992;2236441451 -44 994;936149454249 -5\
    0 995;6808634501603 -51 996;-187433324025 -49 998;-1170583208257 -50 998;-351949197855 -4\
    9 997;-847990717033 -51 999;-4298755102257 -49 1001;3750207562193 -51 1001"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (20 : Fin 339) 148 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (20 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (20 : Fin 339)) 4503599627370496 true 148 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "7932821885279 -51 1000;110806\
    79537777 -51 1002;6963913309845 -51 1003;668089743629 -51 1047;-1374831655029 -51 1049;432\
    4645750499 -50 1050;6319199331113 -51 1048;17540123875279 -51 1052;123597013557 -48 1053;1\
    0358988958229 -51 1051;2278313892241 -50 1055;360289237445 -51 1054;19088176061 -46 1056;1\
    2291093250711 -51 1058;-1477988856811 -51 1059;4810752907151 -51 1057;46819973079 -45 1060\
    \x3b489278994881 -47 1062;4482332299301 -51 1063;4504472392437 -51 1061;1190522511847 -51 \
    1065;4667247050875 -49 1064;5890107984833 -50 1066;-3036083268015 -50 1068;2479677309853 -\
    51 1069;5410059129787 -50 1067;-20409135073099 -51 1071;-2148278059857 -49 1072;4467050916\
    301 -51 1070;-3184460067683 -49 1073;11000659169679 -51 1075;1399559883077 -51 1074;117692\
    11952573 -51 1076;2923753038047 -51 1078;-138774817547 -49 1079;4070322667653 -51 1077;240\
    5556368373 -51 1080;750203836533 -49 1082;1181561268611 -51 1083;1378111055931 -49 1081;10\
    450725374585 -51 1084;2875071004785 -51 1086;9361551537451 -51 1085;-2913788368795 -51 104\
    7;3497765221951 -49 1050;801540572561 -50 1049;11573276823747 -51 1048;2795837239993 -50 1\
    053;-282883711725 -46 1052;-1081949087675 -51 1051;12297181551235 -51 1055;-6238793425225 \
    -50 1054;13158967310709 -51 1056;4691176324599 -50 1059;3228473415933 -50 1058;-1732032244\
    37 -50 1057;9821880969081 -51 1060;7716578945365 -51 1063;-6963014141069 -51 1062;-2152603\
    49375 -51 1061;5036508019751 -51 1065;3182536925039 -51 1064;-1835331804519 -49 1066;-5109\
    89744139 -47 1069"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (20 : Fin 339) 212 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (20 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (20 : Fin 339)) 4503599627370496 true 212 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-411610885963 -51 1068;7442521576\
    957 -51 1067;-1250826334255 -51 1072;5591801867513 -50 1071;1897395485277 -49 1070;29746018003\
    67 -50 1073;5925437887063 -51 1075;431635099375 -50 1074;-718883200097 -50 1076;-208777928749\
    7 -51 1079;-7406594150735 -50 1078;189521069017 -51 1077;1340534525039 -50 1080;8847946065823 \
    -51 1083;-1094554892381 -50 1082;-3898983005317 -49 1081;310248911951 -49 1084;11990735114533 \
    -51 1086;-3193995475199 -50 1085;673395080391 -47 1115;1322976978875 -49 1117;-2214457963145 -\
    51 1117;-2316374916309 -51 1116;-6603016872597 -51 1119;18447501208099 -51 1119;-342657231941\
    3 -49 1118;-9380101315503 -50 1121;-11043377655855 -51 1121;-18401147685231 -51 1120;-14754122\
    0231 -51 1122;-1081226533725 -48 1124;-574529255205 -51 1124;-203351452911 -50 1123;9891640826\
    01 -49 1125;-5183939901323 -50 1127;-1388705323953 -48 1127;-15323644965353 -51 1126;121156693\
    75821 -51 1129;-1439570006759 -51 1129;24473741639 -47 1128;-2860754789893 -51 1130;-188088605\
    8689 -50 1132;-6217123837869 -51 1132;-952402340947 -50 1131;-19321199523867 -51 1134;-1449649\
    637435 -50 1134;10653619859135 -51 1133;6121488551649 -51 1135;-4222475835985 -50 1137;-193055\
    5231797 -49 1137;4553502182115 -50 1136;3177006073321 -51 1138;-211314285833 -51 1140;28098160\
    32679 -51 1140;3845475215877 -50 1139;326673898961 -50 1141;-6070557087257 -50 1143;1215199396\
    4125 -51 1143;14707084070197 -51 1142;2037374908201 -48 1144;-3343490518695 -49 1146;-11508589\
    36193 -48 1146;-2832776014217 -51 1145"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (20 : Fin 339) 276 63 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (20 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (20 : Fin 339)) 4503599627370496 true 276 63 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-5645208391081 -49 1146;-\
    2832776014217 -51 1145;2037374908201 -48 1144;10879789611 -51 1143;14707084070197 -51 1142\
    \x3b326673898961 -50 1141;1299250873423 -50 1140;3845475215877 -50 1139;3177006073321 -51 \
    1138;-8083586299579 -50 1137;4553502182115 -50 1136;6121488551649 -51 1135;-2222049879873\
    7 -51 1134;10653619859135 -51 1133;-9978895955247 -51 1132;-952402340947 -50 1131;-2860754\
    789893 -51 1130;5338049684531 -50 1129;24473741639 -47 1128;-10738761197135 -50 1127;-1532\
    3644965353 -51 1126;989164082601 -49 1125;-9224341525005 -51 1124;-203351452911 -50 1123;-\
    147541220231 -51 1122;-29803580286861 -51 1121;-18401147685231 -51 1120;5922242167751 -50 \
    1119;-3426572319413 -49 1118;3077449952355 -51 1117;-2316374916309 -51 1116;673395080391 -\
    47 1115;-4201810527571 -50 1114;27558033987 -48 1113;-6353804079187 -49 1112;503553004458\
    5 -51 1111;6458260608465 -51 1110;-2563421630293 -51 1109;-366490708155 -47 1108;-11286751\
    554101 -50 1107;12547751685633 -51 1106;-6052015221949 -51 1105;19276638367015 -51 1104;20\
    37931963829 -49 1103;983095793439 -48 1102;23644240621957 -51 1101;56090526809 -50 1100;-2\
    1280275244527 -51 1099;-16428015482551 -51 1098;-2052779894253 -51 1097;13347670503439 -5\
    1 1096;2455354067597 -48 1095;10729852695 -41 1094;2865864256297 -51 1093;-11758476754797 \
    -51 1092;-31246857614053 -51 1091;-977952008675 -48 1090;-13202437684287 -50 1089;96939966\
    85307 -50 1088;5175128889839 -51 1087;7432903059659 -50 1086;2973560587053 -51 1085;116917\
    21022389 -51 1084;5014753667217 -50 1083;405852780685 -50 1082;-1260435974693 -48 1081;508\
    6625418451 -51 1080;-2642878557685 -51 1079;-11889435263423 -51 1078;2129921868335 -50 107\
    7;10331445552379 -51 1076;8463048528371 -50 1075;2262830081827 -51 1074;-3394318334999 -5\
    0 1073;-9843938573683 -51 1072;-9225531338073 -51 1071;12056632857409 -51 1070;-5696158596\
    371 -51 1069;-6483777421993 -51 1068;18262639836531 -51 1067;2219444375795 -50 1066;311351\
    5265799 -50 1065;21851525128539 -51 1064;6099455622333 -50 1063;865449777027 -51 1062;2144\
    606021531 -50 1061;12818359246137 -51 1060;7904363792387 -51 1059;18748040082577 -51 1058;\
    4464346458277 -51 1057;13769788944661 -51 1056;16853809335717 -51 1055;-12117297613005 -5\
    1 1054;3290225294221 -50 1053;8487845100079 -51 1052;4638519935277 -50 1051;1132017619440\
    1 -50 1050;228249490093 -51 1049;4473119038715 -49 1048;-1122849312583 -50 1047;1394470333\
    95 -45 1046;-10996062318345 -51 1045;-1957557774471 -51 1044;3176574885885 -51 1043;610679\
    0009801 -50 1042;317124309185 -48 1041;-5409826557247 -51 1040;290146756693 -49 1039;-1172\
    1947802437 -51 1038;-2971842864069 -51 1037;3864316915499 -49 1036;-7624708341463 -50 1035\
    \x3b-26496812703499 -51 1034;-11602056908111 -50 1033;-1949651346569 -48 1032;17504166899 \
    -44 1031;2274644927489 -50 1030;8528337531123 -51 1029;3102656515095 -49 1028;178859049501\
    87 -51 1027;-535507028951 -49 1026;-14711380328789 -51 1025;1056839180113 -49 1024;-265207\
    0363867 -51 1023;8923945398683 -51 1022;-72936562097 -46 1021;-2187971050745 -49 1020;-332\
    6585565271 -51 1019;21154866321919 -51 1018;-4297218412787 -51 1017;-7384501743263 -49 101\
    6;-10460920231201 -51 1015;9830590225455 -51 1014;-1556757074857 -49 1013;-1182719672963 -\
    51 1012;20825431907013 -51 1011;-795290503603 -47 1010;5082227980951 -50 1009;-12423001014\
    797 -51 1008;-7010393790015 -51 1007;-928087908091 -51 1006;-269685713031 -49 1005;6964912\
    202895 -51 1004;6963913309845 -51 1003;11080679537777 -51 1002;-13444812846835 -51 1001;79\
    32821885279 -51 1000;-847990717033 -51 999;-1545449856307 -50 998;-351949197855 -49 997;68\
    08634501603 -51 996;936149454249 -50 995;2236441451 -44 994;1287063071941 -51 993;13711174\
    129911 -51 992;-4661387457867 -51 991;-133401545119 -48 990;3471345936771 -50 989;65489498\
    83513 -51 988;8667987278507 -51 987;15500423764145 -51 986;8055922912059 -51 985;856116562\
    97 -51 984;421492298205 -51 983;-3747264183197 -51 982;24024603131705 -51 981;171584009514\
    37 -51 980;4562004041689 -51 979;991683794337 -48 978;1680442510503 -49 977;1908933106107 \
    -50 976;10364172417437 -51 975;-4297730135869 -51 974;5831509777823 -50 973;-636640535546\
    7 -51 972;-9370814088311 -51 971;1943153682579 -51 970;-18409921385195 -51 969;39650405178\
    3 -48 968;-1487241414793 -49 967;11757972589185 -51 966;-1165167202287 -51 965;-446514008\
    3 -48 964;565626675449 -51 963;-7886623895209 -51 962;6748488977321 -51 961;2992052257281 \
    -49 960;14894266144479 -51 957;35558252346369 -52 956;-1788461440837 -48 867;-105901536883\
    5 -47 676;-1449887604759 -50 674;-9038078445753 -51 477;-722052130317 -50 475;-53140919912\
    37 -50 375;3705655006943 -50 277"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1299250873423 -50 27030391858663424;-\
    5645208391081 -49 27030391858659840;3845475215877 -50 27030391856566272;-2832776014217 -5\
    1 27030391856562688;10879789611 -51 27030391850271232;14707084070197 -51 27030391848174080\
    \x3b326673898961 -50 27030391728640000;3177006073321 -51 27030391713959936;2037374908201 -\
    48 27030391713956352;5338049684531 -50 27030323413942272;24473741639 -47 27030323411845120\
    \x3b-10738761197135 -50 27030323407650816;-15323644965353 -51 27030323405553664;-922434152\
    5005 -51 27030323139215360;-9978895955247 -51 27030323139186688;-8083586299579 -50 2703032\
    3139183104;-203351452911 -50 27030323137118208;-952402340947 -50 27030323137089536;4553502\
    182115 -50 27030323137085952;-22220498798737 -51 27030323130794496;10653619859135 -51 2703\
    0323128697344;989164082601 -49 27030323009191936;-147541220231 -51 27030323002900480;-2860\
    754789893 -51 27030322994483200;6121488551649 -51 27030322994479616;-29803580286861 -51 27\
    030318850510848;-18401147685231 -51 27030318848413696;3077449952355 -51 27030318844219392;\
    -2316374916309 -51 27030318842122240;5922242167751 -50 27030318835830784;-3426572319413 -4\
    9 27030318833733632;673395080391 -47 27030318699515904;-4201810527571 -50 2702599395056435\
    2;-366490708155 -47 27025993948467200;5035530044585 -51 27025993940078592;7432903059659 -5\
    0 27025993818443776;2973560587053 -51 27025993816346624;-2563421630293 -51 270259938142781\
    44;-2642878557685 -51 27025993814249472;-11889435263423 -51 27025993812152320;212992186833\
    5 -50 27025993810055168;-7692854491157 -50 27025993805860864;405852780685 -50 270259938037\
    63712;-1260435974693 -48 27025993801666560;6458260608465 -51 27025993747169280;50866254184\
    51 -51 27025993742974976;27558033987 -48 27025993738752000;11691721022389 -51 270259937345\
    57696;-11286751554101 -50 27025993671643136;10331445552379 -51 27025993667448832;-21280275\
    244527 -51 27025925499551744;-2052779894253 -51 27025925497454592;3113515265799 -50 270259\
    25367431168;21851525128539 -51 27025925365334016;-4229104237885 -51 27025925363236864;8654\
    49777027 -51 27025925361139712;2144606021531 -50 27025925359042560;12547751685633 -51 2702\
    5925231087616;10729852695 -41 27025925229019136;23644240621957 -51 27025925228990464;79043\
    63792387 -51 27025925224824832;983095793439 -48 27025925224796160;2037931963829 -49 270259\
    25220601856;8463048528371 -50 27025925098967040;2262830081827 -51 27025925096869888;245535\
    4067597 -48 27025925094801408;-5696158596371 -51 27025925094772736;18748040082577 -51 2702\
    5925092704256;-6483777421993 -51 27025925092675584;4464346458277 -51 27025925090607104;182\
    62639836531 -51 27025925090578432;2358174948333 -49 27025925086384128;-9225531338073 -51 2\
    7025925084286976;12056632857409 -51 27025925082189824;13347670503439 -51 27025925027692544\
    \x3b12818359246137 -51 27025925023498240;-6052015221949 -51 27025925019275264;-33943183349\
    99 -50 27025925015080960;2865864256297 -51 27025924960583680;13769788944661 -51 2702592495\
    6389376;56090526809 -50 27025924952166400;2219444375795 -50 27025924947972096;-11758476754\
    797 -51 27025920936120320;9693996685307 -50 27025920934023168;-977952008675 -48 2702592092\
    5634560;16853809335717 -51 27025920803999744;-12117297613005 -51 27025920801902592;-132024\
    37684287 -50 27025920799834112;11320176194401 -50 27025920799805440;228249490093 -51 27025\
    920797708288;4473119038715 -49 27025920795611136;-24666407025611 -51 27025920791416832;848\
    7845100079 -51 27025920789319680;4638519935277 -50 27025920787222528;5175128889839 -51 270\
    25920657199104;-1122849312583 -50 27025920653004800;139447033395 -45 27023794860199936;-54\
    09826557247 -51 27023794858102784;-11721947802437 -51 27023794856005632;-1957557774471 -5\
    1 27023794849714176;6106790009801 -50 27023794847617024;6963913309845 -51 2702379472598220\
    8;924395375063 -49 27023794721816576;-1545449856307 -50 27023794721787904;-847990717033 -5\
    1 27023794719690752;-351949197855 -49 27023794717593600;-21264300279295 -51 27023794713399\
    296;11080679537777 -51 27023794711302144;7932821885279 -51 27023794709204992;-297184286406\
    9 -51 27023794646290432;6808634501603 -51 27023794642096128;17885904950187 -51 27023657689\
    710592;-535507028951 -49 27023657687613440;1056839180113 -49 27023657685516288;65489498835\
    13 -51 27023657555492864;-3021696525141 -50 27023657551298560;15500423764145 -51 270236575\
    47104256;3864316915499 -49 27023657421246464;8923945398683 -51 27023657419177984;175041668\
    99 -44 27023657419149312;-2187971050745 -49 27023657417080832;8528337531123 -51 2702365741\
    7052160;85611656297 -51 27023657412886528;2274644927489 -50 27023657412857856;-26496812703\
    499 -51 27023657410760704;-1949651346569 -48 27023657408663552;-2652070363867 -51 27023657\
    349971968;8055922912059 -51 27023657345777664;-7624708341463 -50 27023657341554688;9361494\
    54249 -50 27023657287028736;-72936562097 -46 27023657282863104;-4661387457867 -51 27023657\
    282834432;421492298205 -51 27023657278668800;-133401545119 -48 27023657278640128;-21917050\
    744281 -51 27023657274445824;2236441451 -44 27023657272348672;13711174129911 -51 270236572\
    70251520;-3326585565271 -51 27023657215754240;-3747264183197 -51 27023657211559936;3102656\
    515095 -49 27023657207336960;3471345936771 -50 27023657203142656;21154866321919 -51 270236\
    48831311872;20825431907013 -51 27023648829214720;-7010393790015 -51 27023648827117568;-429\
    7218412787 -51 27023648820826112;-1556757074857 -49 27023648818728960;24024603131705 -51 2\
    7023648697094144;5082227980951 -50 27023648692928512;1908933106107 -50 27023648692899840;-\
    4297730135869 -51 27023648688705536;1674370180059 -49 27023648684511232;991683794337 -48 2\
    7023648680316928;-269685713031 -49 27023648617402368;-6366405355467 -51 27023648613208064;\
    5809006930013 -51 27022695208062976;-1165167202287 -51 27022695205965824;-2058345962827 -4\
    8 27022695199674368;396504051783 -48 27022695197577216;-4465140083 -48 27022695130468352;1\
    4894266144479 -51 27022145718616064;565626675449 -51 27022145452249088;6748488977321 -51 2\
    7022145450151936;-1788461440837 -48 27022145448054784;-1059015368835 -47 27022145443860480\
    \x3b-1449887604759 -50 27022145441763328;-5314091991237 -50 27022145374654464;-78866238952\
    09 -51 22518270944875008;10364172417437 -51 22518270944870976;-12423001014797 -51 22518270\
    944870920;-795290503603 -47 22518270944870913;2992052257281 -49 22518270942777856;58315097\
    77823 -50 22518270942773824;-928087908091 -51 22518270942773761;-9038078445753 -51 2251827\
    0938583552;1799074283393 -48 22518270938579464;-7384501743263 -49 22518270938579457;-72205\
    2130317 -50 22518270936486400;35558252346369 -52 22518270936482816;1680442510503 -49 22518\
    270936482368;-1182719672963 -51 22518270936482305;3705655006943 -50 22518270869377536;-937\
    0814088311 -51 22518270869373504;6964912202895 -51 22518270869373441"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 20 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ)
    orbit (20 : Fin 339) 20 319 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (20 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (20 : Fin 339) 20 64 255 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (20 : Fin
      339) 84 64 191 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (20 : Fin
      339) 148 64 127 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (20 : Fin
      339) 212 64 63 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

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

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows020Count001
end
end

/- ENReplay.Coefficients.BlockSource334UpperRows021Count001 -/
section
section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows021Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 21 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "23217863357625 -51 1147;12199\
    234309545 -51 278;4034736592109 -51 376;611502606705 -51 963;18354239205 -49 1150;70013334\
    78995 -51 963;105713426771 -49 1150;4281245453147 -49 961;-2130076489217 -49 1149;-2195174\
    250279 -49 478;6035015836997 -50 677;-13434739762649 -51 478;-15239126573815 -51 677;-8563\
    219405445 -51 476;-400174067981 -46 675;-3833384940113 -51 868;7601430521041 -51 1151;-439\
    8092127125 -51 1153;1232514224291 -51 1153;-950276498589 -48 1152;-10313066629131 -51 1154\
    \x3b14422775890331 -51 1156;5325605086855 -51 1156;-526970045865 -50 1155;-2058309475227 -\
    49 1157;4344588778961 -50 1191;4894915867969 -51 1192;-341734052769 -45 1195;771367146309 \
    -50 1196;785628301307 -50 1197;1695395447529 -50 1198;127846589775 -46 1193;-873485591118\
    7 -51 1194;-9460969119341 -51 1201;1366235874849 -51 1202;565850989721 -48 1203;-707859518\
    7519 -51 1204;4609193048857 -50 1199;1100693881387 -51 1200;-5769304380533 -51 1205;-75591\
    9969503 -49 1206;752449074471 -51 1208;16577827702501 -51 1209;158069388293 -45 1207;52273\
    23513155 -51 1210;-20308823187463 -51 1212;-138743621273 -45 1213;6621095576551 -51 1211;-\
    2952932927947 -51 1214;-4844620693727 -51 1215;1308843590697 -48 1217;-2582202390127 -49 1\
    218;-5052470021083 -51 1216;-17968109199315 -51 1220;-5059858061155 -51 1221;-183469792328\
    3 -50 1219;-13614234133231 -51 1222;752336858879 -48 1223;-2322846155347 -51 1224;32608741\
    79681 -49 1226;-4566037390653 -50 1227;98263007587 -50 1225;2595004424257 -50 1228;-397929\
    9589401 -51 1230"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (21 : Fin 339) 21 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (21 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (21 : Fin 339)) 4503599627370496 true 21 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-4703556531225 -50 1231;679771703\
    8143 -51 1229;-613893951751 -51 1232;-1326281171137 -50 1233;3156875325321 -51 1191;-472238273\
    7459 -50 1192;-9224526101147 -50 1197;1853238822683 -48 1198;982662735857 -48 1195;4500464278\
    7 -47 1196;-19267334627115 -51 1193;-7847966720459 -51 1194;1466564761917 -50 1203;-1016379069\
    0679 -51 1204;-4770129804657 -50 1201;-9308822122073 -51 1202;532834488229 -48 1199;8631831753\
    293 -51 1200;38379926476745 -51 1205;-1238614430091 -49 1206;224828557603 -47 1209;-1697708820\
    2787 -51 1208;-1532444452601 -51 1207;29166674939 -50 1210;3763272151355 -51 1213;-15544672512\
    417 -51 1212;1402531489113 -50 1211;8378147355455 -51 1214;4238056475025 -50 1215;140488942967\
    9 -50 1218;235147462717 -48 1217;619125381141 -48 1216;-2286564686759 -51 1221;1233800602313 -\
    47 1220;7119436807031 -51 1219;-7108261187337 -51 1222;4614615339727 -50 1223;5195466627517 -5\
    1 1224;3630777795593 -50 1227;-666703837943 -48 1226;2370312592005 -49 1225;-9864071828729 -5\
    1 1228;11390478336289 -51 1231;6100269346339 -50 1230;329693341393 -47 1229;97419504369 -48 12\
    32;-4358916639407 -49 1233;-3587283720821 -51 1274;-797199909415 -46 1276;-12244836937325 -50 \
    1276;6853708354445 -50 1275;175050567399 -51 1278;2805719314793 -51 1278;-4489300467301 -51 12\
    77;-19050045287667 -51 1279;816972845911 -48 1279;-524731831481 -51 1280;-600037050505 -51 128\
    2;-2184738708825 -49 1282;-2183949256681 -49 1281;48647337585 -49 1283;4418488375247 -51 1285;\
    11899639311 -48 1285;-5577817245975 -51 1284"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (21 : Fin 339) 85 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (21 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (21 : Fin 339)) 4503599627370496 true 85 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "2612824129219 -51 1286;-300985402\
    0017 -51 1286;-4644642137725 -51 1287;5280460834117 -51 1289;-10687268984017 -51 1289;24243655\
    029851 -51 1288;-57653940969 -45 1291;11813786292643 -51 1291;992189717829 -51 1290;-848154224\
    1117 -50 1292;11529245617337 -51 1293;-934091036561 -51 1293;-2412996021651 -51 1294;428890085\
    1135 -50 1296;-7032761115311 -51 1296;-17709376059239 -51 1295;331490331929 -49 1297;-77570700\
    3037 -49 1299;-1328266071349 -49 1299;5320720118613 -50 1298;68065547741 -50 1300;138616979129\
    63 -51 1301;-3943885005859 -49 1301;-11277730232201 -51 1158;5319079561905 -50 1159;3942532473\
    459 -51 1162;-1942486075125 -50 1163;-247635729637 -50 1162;2873130893203 -49 1163;85166403072\
    29 -51 1160;3530492217591 -50 1161;-949901518769 -49 1166;1384697954397 -48 1167;1128070435565\
    9 -51 1166;8150900960765 -51 1167;5293660328165 -50 1164;404547799877 -51 1165;21842641638961 \
    -51 1168;-1271572019393 -48 1169;-2986009275051 -50 1171;3031798157581 -50 1171;5891771928469 \
    -51 1170;3372435799221 -50 1172;10119611031573 -51 1174;2932914471929 -50 1174;1830392670105 -\
    48 1173;-6429610728985 -51 1175;-8946318935797 -50 1176;-13607609249707 -51 1178;-72190694436\
    5 -51 1178;-1966997677163 -51 1177;-4494729437217 -51 1180;-1672288638877 -51 1180;47320504342\
    95 -49 1179;872583571465 -49 1181;795165195353 -50 1182;3800611422407 -51 1183;-3375204315313 \
    -50 1185;-13630025185631 -51 1185;2238024448963 -49 1184;-10300014805323 -51 1186;-20425563493\
    89 -50 1188;10762096339115 -50 1188;-52619177369 -44 1187"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (21 : Fin 339) 149 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (21 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (21 : Fin 339)) 4503599627370496 true 149 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "12023347232867 -50 1189;31978\
    02288961 -51 1190;699990104919 -49 1234;-14238467111691 -51 1236;12668201010011 -51 1237;-\
    16285467714157 -51 1235;-1612556272935 -51 1239;5299191200785 -50 1240;1945537770043 -51 1\
    238;8808389348281 -50 1242;2424579416183 -50 1241;8677484537215 -51 1243;1405501904765 -5\
    0 1245;-7764601472585 -51 1246;2640240781251 -50 1244;-566309394499 -50 1247;474672128663\
    3 -51 1249;2421759248017 -49 1250;18633353625465 -51 1248;-635389036087 -51 1252;338107647\
    1651 -49 1251;-8022210608251 -50 1253;-3017584692441 -49 1255;-5248227941357 -50 1256;4000\
    933711803 -51 1254;-433351979889 -48 1258;-11868870501351 -51 1259;-1510224562599 -50 1257\
    \x3b3427178603573 -51 1260;764267733357 -50 1262;3502440592659 -50 1261;-3214444317375 -5\
    1 1263;-351781952793 -51 1265;1347121469737 -50 1266;1841945869535 -49 1264;1068603836479 \
    -50 1267;-549253009835 -50 1269;6762177322761 -51 1270;4682661986195 -50 1268;497354544800\
    3 -50 1271;-2384793536299 -49 1273;6359036304747 -51 1272;-624042825251 -51 1234;205577411\
    88607 -51 1237;8467259958481 -51 1236;321469812419 -50 1235;15255129803961 -51 1240;666080\
    009833 -49 1239;6420601230543 -50 1238;3355894472245 -49 1242;1590097540791 -51 1241;94744\
    3804175 -51 1243;13528854175077 -50 1246;2877776038247 -51 1245;253558243947 -51 1244;4358\
    692893479 -51 1247;13248107735043 -51 1250;3413790446777 -51 1249;10939593694439 -51 1248;\
    -6336189986487 -50 1252;3956547876819 -51 1251;7228465095941 -51 1253;2466467296899 -51 12\
    56;5873264456641 -50 1255"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (21 : Fin 339) 213 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (21 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (21 : Fin 339)) 4503599627370496 true 213 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "65201351943 -46 1254;79285883519\
    5 -50 1259;4828333121887 -50 1258;3582286790209 -50 1257;-268150408617 -51 1260;5268746941717 \
    -51 1262;-5416353108579 -50 1261;11695700275853 -51 1263;-1662373477523 -49 1266;-70449757976\
    1 -51 1265;2134060007509 -49 1264;-2211628095135 -51 1267;471011313711 -45 1270;1947627237883 \
    -51 1269;1931039186503 -50 1268;549747959659 -46 1271;335433292385 -47 1273;-4554098480845 -5\
    0 1272;877026155751 -48 1302;9810554264279 -51 1304;-4489252976925 -50 1304;1532509118767 -50 \
    1303;-6174518450097 -51 1306;22344810623273 -51 1306;-9129238482249 -51 1305;-18088995112723 -\
    50 1308;7055575887489 -51 1308;-7528540595739 -51 1307;-2583126790937 -51 1309;-1119154077600\
    7 -51 1311;5416315758215 -50 1311;11879229697121 -51 1310;-6843393125221 -51 1312;-97035082423\
    85 -51 1314;-3169696584887 -49 1314;4921347703029 -51 1313;-6817369341531 -51 1316;-1827634033\
    6095 -51 1316;-10733466821099 -51 1315;-1372548818221 -49 1317;-1511953461775 -51 1319;-174376\
    17819681 -51 1319;6376121858621 -50 1318;-10062601131641 -50 1321;-761795099987 -48 1321;-7727\
    2936545 -44 1320;934061515537 -48 1322;5357685307317 -51 1324;-2258096229087 -51 1324;-6924046\
    94885 -51 1323;166488458543 -45 1325;-9784489515177 -50 1327;-2679073976565 -50 1327;-87505075\
    2355 -51 1326;1963446352029 -51 1328;-3839905336833 -50 1330;6812387092805 -50 1330;9411082934\
    885 -51 1329;1725163250981 -50 1331;-18216767919365 -51 1333;-3397312891091 -49 1333;605687527\
    009 -50 1332"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (21 : Fin 339) 277 62 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (21 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (21 : Fin 339)) 4503599627370496 true 277 62 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-31806019483729 -51 1333;6056\
    87527009 -50 1332;1725163250981 -50 1331;743120438993 -48 1330;9411082934885 -51 1329;19634463\
    52029 -51 1328;-6231781745871 -49 1327;-875050752355 -51 1326;166488458543 -45 1325;1549794539\
    115 -50 1324;-692404694885 -51 1323;934061515537 -48 1322;-13109781531589 -50 1321;-7727293654\
    5 -44 1320;-1184348205091 -47 1319;6376121858621 -50 1318;-1372548818221 -49 1317;-12546854838\
    813 -50 1316;-10733466821099 -51 1315;-22382294581933 -51 1314;4921347703029 -51 1313;-6843393\
    125221 -51 1312;-358909259577 -51 1311;11879229697121 -51 1310;-2583126790937 -51 1309;-291224\
    14337957 -51 1308;-7528540595739 -51 1307;2021286521647 -48 1306;-9129238482249 -51 1305;83204\
    8310429 -51 1304;1532509118767 -50 1303;877026155751 -48 1302;-1913842110473 -51 1301;68065547\
    741 -50 1300;-1051986537193 -48 1299;5320720118613 -50 1298;331490331929 -49 1297;154504058695\
    9 -51 1296;-17709376059239 -51 1295;-2412996021651 -51 1294;1324394322597 -48 1293;-8481542241\
    117 -50 1292;8123934070627 -51 1291;992189717829 -51 1290;-1351702037475 -49 1289;242436550298\
    51 -51 1288;-4644642137725 -51 1287;-198514945399 -50 1286;4513685489735 -51 1285;-55778172459\
    75 -51 1284;48647337585 -49 1283;-9338991885805 -51 1282;-2183949256681 -49 1281;-52473183148\
    1 -51 1280;-12514262520379 -51 1279;186298117637 -47 1278;-4489300467301 -51 1277;-25000035487\
    965 -50 1276;6853708354445 -50 1275;-3587283720821 -51 1274;-1043060366759 -49 1273;-274916065\
    6943 -51 1272;13769512802547 -50 1271;36906901400265 -51 1270;849121218213 -51 1269;3306850586\
    349 -49 1268;-74420422177 -51 1267;-1977625485309 -50 1266;-528139766277 -50 1265;99400146926\
    1 -47 1264;4240627979239 -50 1263;6797282408431 -51 1262;-119619532245 -46 1261;789757048739 -\
    49 1260;-10283152830961 -51 1259;3094925202331 -50 1258;1036031113805 -49 1257;-8029988585815 \
    -51 1256;-161904928241 -50 1255;6087376973979 -51 1254;-8815956120561 -51 1253;-1330776900906\
    1 -51 1252;17480853763423 -51 1251;22935144727111 -51 1250;4080255866705 -50 1249;92415460374\
    7 -46 1248;3226074104481 -51 1247;19293106877569 -51 1246;5688779847777 -51 1245;553403980644\
    9 -51 1244;4812464170695 -50 1243;15520178292771 -50 1242;6439256373157 -51 1241;2585351220553\
    1 -51 1240;1051763766397 -51 1239;14786740231129 -51 1238;16612971099309 -50 1237;-28856035766\
    05 -50 1236;-15642528089319 -51 1235;2175917594425 -51 1234;-10044114449951 -50 1233;165462083\
    201 -51 1232;1983365273839 -51 1231;8221239103277 -51 1230;12072810500431 -51 1229;-4674062980\
    215 -51 1228;-233814898765 -48 1227;1927466503795 -49 1226;4838888191597 -50 1225;143631023608\
    5 -50 1224;7623962775243 -50 1223;-2590311915071 -48 1222;-3673211373957 -50 1221;177270043769\
    3 -51 1220;3450040960465 -51 1219;-3759515350575 -50 1218;771995526707 -47 1217;-99466971955 -\
    51 1216;3631492256323 -51 1215;1356303606877 -49 1214;-5116319610117 -51 1213;-4481686962485 -\
    48 1212;9426158554777 -51 1211;5285656863033 -51 1210;20175084624149 -51 1209;-4056159782079 -\
    49 1208;8583996398151 -51 1207;-997267199797 -48 1206;8152655524053 -49 1205;-8621192939099 -5\
    0 1204;3729968720801 -50 1203;-992823280903 -48 1202;-19001228728655 -51 1201;1216565704335 -4\
    8 1200;6740531001773 -50 1199;9108350738261 -50 1198;-263715556245 -45 1197;1131404288605 -50 \
    1196;-1751209686295 -48 1195;-8291411315823 -50 1194;-15176243754315 -51 1193;-4549849606949 -\
    51 1192;11846052883243 -51 1191;3197802288961 -51 1190;12023347232867 -50 1189;4359769994863 -\
    49 1188;-52619177369 -44 1187;-10300014805323 -51 1186;-20380433816257 -51 1185;2238024448963 \
    -49 1184;3800611422407 -51 1183;795165195353 -50 1182;872583571465 -49 1181;-3083509038047 -5\
    0 1180;4732050434295 -49 1179;-1791189524259 -48 1178;-1966997677163 -51 1177;-8946318935797 -\
    50 1176;-6429610728985 -51 1175;15985439975431 -51 1174;1830392670105 -48 1173;3372435799221 -\
    50 1172;22894441265 -49 1171;5891771928469 -51 1170;-1271572019393 -48 1169;21842641638961 -5\
    1 1168;19228484595941 -51 1167;7481098280583 -51 1166;404547799877 -51 1165;5293660328165 -50 \
    1164;3803775711281 -50 1163;3447261014185 -51 1162;3530492217591 -50 1161;8516640307229 -51 11\
    60;5319079561905 -50 1159;-11277730232201 -51 1158;-2058309475227 -49 1157;9874190488593 -50 1\
    156;-526970045865 -50 1155;-10313066629131 -51 1154;-1582788951417 -50 1153;-950276498589 -48 \
    1152;7601430521041 -51 1151;15508458247 -46 1150;-2130076489217 -49 1149;23217863357625 -51 11\
    47;1903209021425 -49 963;4281245453147 -49 961;-3833384940113 -51 868;-3169094899821 -51 677;-\
    400174067981 -46 675;-22215436763765 -51 478;-8563219405445 -51 476;4034736592109 -51 376;1219\
    9234309545 -51 278"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "743120438993 -48 16776556;94110829348\
    85 -51 16776555;-56733146467213 -51 16776268;336324301663 -51 16776267;7052793924357 -50 1\
    6776235;1963446352029 -51 16776203;-13109781531589 -50 16775532;-77272936545 -44 16775531;\
    -7924991101613 -50 16775244;12059839022357 -51 16775243;495574212853 -49 16775211;-2238229\
    4581933 -51 16711020;4921347703029 -51 16711019;-12546854838813 -50 16710892;-107334668210\
    99 -51 16710891;-358909259577 -51 16710732;11879229697121 -51 16710731;-2583126790937 -51 \
    16710699;-6843393125221 -51 16710667;2021286521647 -48 16709996;-9129238482249 -51 1670999\
    5;-29122414337957 -51 16709868;-7528540595739 -51 16709867;832048310429 -51 16709708;15325\
    09118767 -50 16709707;877026155751 -48 16709675;5320720118613 -50 16252234;-1913842110473 \
    -51 16252141;-1043060366759 -49 16252140;-2749160656943 -51 16252139;28491009102721 -51 16\
    252138;849121218213 -51 16252136;3306850586349 -49 16252135;68065547741 -50 16252106;13769\
    512802547 -50 16252103;-17709376059239 -51 16252045;-1977625485309 -50 16252043;1545040586\
    959 -51 16251978;-528139766277 -50 16251976;994001469261 -47 16251975;331490331929 -49 162\
    51917;-74420422177 -51 16251915;-2412996021651 -51 16251914;4240627979239 -50 16251911;132\
    4394322597 -48 16250187;992189717829 -51 16250186;6797282408431 -51 16250092;-11961953224\
    5 -46 16250091;-1079609380167 -50 16250090;3094925202331 -50 16250088;1036031113805 -49 16\
    250087;-8481542241117 -50 16250058;789757048739 -49 16250055;24243655029851 -51 16250026;-\
    8029988585815 -51 16250023;-1351702037475 -49 16249930;-161904928241 -50 16249928;60873769\
    73979 -51 16249927;-4644642137725 -51 16249866;-8815956120561 -51 16249863;-5577817245975 \
    -51 16186698;-198514945399 -50 16186605;-13307769009061 -51 16186604;17480853763423 -51 16\
    186603;13724415108423 -50 16186602;4080255866705 -50 16186600;924154603747 -46 16186599;-2\
    183949256681 -49 16186509;19293106877569 -51 16186507;-9338991885805 -51 16186442;56887798\
    47777 -51 16186440;5534039806449 -51 16186439;48647337585 -49 16186381;3226074104481 -51 1\
    6186379;-524731831481 -51 16186378;4812464170695 -50 16186375;-12514262520379 -51 16184651\
    \x3b-4489300467301 -51 16184650;15520178292771 -50 16184556;6439256373157 -51 16184555;288\
    34282087723 -51 16184554;1051763766397 -51 16184552;14786740231129 -51 16184551;6853708354\
    445 -50 16184490;16612971099309 -50 16184487;-25000035487965 -50 16184394;-2885603576605 -\
    50 16184392;-15642528089319 -51 16184391;-3587283720821 -51 16184330;2175917594425 -51 161\
    84327;-31806019483729 -51 15727852;605687527009 -50 15727851;743120438993 -48 15727848;941\
    1082934885 -51 15727847;1725163250981 -50 15727815;-6231781745871 -49 15727688;-8750507523\
    55 -51 15727687;1963446352029 -51 15727627;166488458543 -45 15727623;1549794539115 -50 157\
    25804;-692404694885 -51 15725803;-13109781531589 -50 15725800;-77272936545 -44 15725799;93\
    4061515537 -48 15725767;-1184348205091 -47 15725640;6376121858621 -50 15725639;-1372548818\
    221 -49 15725575;-12546854838813 -50 15662316;-10733466821099 -51 15662315;-2238229458193\
    3 -51 15662312;4921347703029 -51 15662311;-358909259577 -51 15662152;11879229697121 -51 15\
    662151;-6843393125221 -51 15662091;-2583126790937 -51 15662087;-29122414337957 -51 1566026\
    8;-7528540595739 -51 15660267;2021286521647 -48 15660264;-9129238482249 -51 15660263;83204\
    8310429 -51 15660104;1532509118767 -50 15660103;877026155751 -48 15660039;-10044114449951 \
    -50 8125739;1983365273839 -51 8125738;12072810500431 -51 8125737;3197802288961 -51 8125675\
    \x3b25660319082729 -51 8125673;-52619177369 -44 8125671;165462083201 -51 8125641;120233472\
    32867 -50 8125639;-233814898765 -48 8125578;4838888191597 -50 8125577;-20380433816257 -51 \
    8125575;1927466503795 -49 8125513;2238024448963 -49 8125511;-4674062980215 -51 8125481;-10\
    300014805323 -51 8125479;1436310236085 -50 8125449;3800611422407 -51 8125447;762396277524\
    3 -50 8123691;-3673211373957 -50 8123690;3450040960465 -51 8123689;795165195353 -50 812362\
    7;-4394317638401 -51 8123625;4732050434295 -49 8123623;-2590311915071 -48 8123593;87258357\
    1465 -49 8123591;-3759515350575 -50 8123530;-99466971955 -51 8123529;-1791189524259 -48 81\
    23527;771995526707 -47 8123465;-1966997677163 -51 8123463;3631492256323 -51 8123401;-89463\
    18935797 -50 8123399;1356303606877 -49 8060203;-5116319610117 -51 8060202;9426158554777 -5\
    1 8060201;-6429610728985 -51 8060139;-19868055724449 -51 8060137;1830392670105 -48 8060135\
    \x3b20175084624149 -51 8060042;8583996398151 -51 8060041;22894441265 -49 8060039;-40561597\
    82079 -49 8059977;5891771928469 -51 8059975;5285656863033 -51 8059945;3372435799221 -50 80\
    59943;-997267199797 -48 8059913;-1271572019393 -48 8059911;8152655524053 -49 8058155;-8621\
    192939099 -50 8058154;1216565704335 -48 8058153;21842641638961 -51 8058091;11285898348717 \
    -51 8058089;404547799877 -51 8058087;9108350738261 -50 8057994;-8291411315823 -50 8057993;\
    3803775711281 -50 8057991;1131404288605 -50 8057929;3530492217591 -50 8057927;-45498496069\
    49 -51 8057865;5319079561905 -50 8057863;-1913842110473 -51 7339307;5320720118613 -50 7339\
    305;-1043060366759 -49 7339244;-2749160656943 -51 7339243;28491009102721 -51 7339241;84912\
    1218213 -51 7339240;3306850586349 -49 7339239;68065547741 -50 7339209;13769512802547 -50 7\
    339207;-17709376059239 -51 7339145;-1977625485309 -50 7339143;1545040586959 -51 7339081;-5\
    28139766277 -50 7339080;994001469261 -47 7339079;331490331929 -49 7339049;-74420422177 -5\
    1 7339047;-2412996021651 -51 7339017;4240627979239 -50 7339015;1324394322597 -48 7337259;9\
    92189717829 -51 7337257;6797282408431 -51 7337196;-119619532245 -46 7337195;-107960938016\
    7 -50 7337193;3094925202331 -50 7337192;1036031113805 -49 7337191;-8481542241117 -50 73371\
    61;789757048739 -49 7337159;24243655029851 -51 7337097;-8029988585815 -51 7337095;-1351702\
    037475 -49 7337033;-161904928241 -50 7337032;6087376973979 -51 7337031;-4644642137725 -51 \
    7336969;-8815956120561 -51 7336967;-198514945399 -50 7273771;-5577817245975 -51 7273769;-1\
    3307769009061 -51 7273708;17480853763423 -51 7273707;13724415108423 -50 7273705;4080255866\
    705 -50 7273704;924154603747 -46 7273703;-2183949256681 -49 7273609;19293106877569 -51 727\
    3607;-9338991885805 -51 7273545;5688779847777 -51 7273544;5534039806449 -51 7273543;486473\
    37585 -49 7273513;3226074104481 -51 7273511;-524731831481 -51 7273481;4812464170695 -50 72\
    73479;-12514262520379 -51 7271723;-4489300467301 -51 7271721;15520178292771 -50 7271660;64\
    39256373157 -51 7271659;28834282087723 -51 7271657;1051763766397 -51 7271656;1478674023112\
    9 -51 7271655;6853708354445 -50 7271561;16612971099309 -50 7271559;-25000035487965 -50 727\
    1497;-2885603576605 -50 7271496;-15642528089319 -51 7271495;-3587283720821 -51 7271433;217\
    5917594425 -51 7271431;9874190488593 -50 4062473;-526970045865 -50 4062472;-2058309475227 \
    -49 4062408;-1582788951417 -50 4062313;-950276498589 -48 4062312;-10313066629131 -51 40622\
    48;7601430521041 -51 4062216;15508458247 -46 4060265;-2130076489217 -49 4060264;-316909489\
    9821 -51 4060260;-400174067981 -46 4060259;-3833384940113 -51 4060227;4034736592109 -51 40\
    60163;23217863357625 -51 3996936;-10044114449951 -50 3144971;1983365273839 -51 3144969;120\
    72810500431 -51 3144968;3197802288961 -51 3144907;12912890582965 -50 3144904;1202334723286\
    7 -50 3144903;-52619177369 -44 3144902;-233814898765 -48 3144809;4838888191597 -50 3144808\
    \x3b-20380433816257 -51 3144806;3035803034965 -51 3144744;-10300014805323 -51 3144743;2238\
    024448963 -49 3144742;1436310236085 -50 3144712;3800611422407 -51 3144710;7623962775243 -5\
    0 3140875;-3673211373957 -50 3140873;3450040960465 -51 3140872;-2590311915071 -48 3140840;\
    795165195353 -50 3140811;-4394317638401 -51 3140808;872583571465 -49 3140807;473205043429\
    5 -49 3140806;-3759515350575 -50 3140713;-99466971955 -51 3140712;-1791189524259 -48 31407\
    10;771995526707 -47 3140648;-1966997677163 -51 3140646;3631492256323 -51 3140616;-89463189\
    35797 -50 3140614;1356303606877 -49 3013899;-5116319610117 -51 3013897;9426158554777 -51 3\
    013896;-6429610728985 -51 3013835;-19868055724449 -51 3013832;1830392670105 -48 3013830;20\
    175084624149 -51 3013737;8583996398151 -51 3013736;22894441265 -49 3013734;5285656863033 -\
    51 3013704;3372435799221 -50 3013702;-4056159782079 -49 3013672;5891771928469 -51 3013670;\
    -997267199797 -48 3013640;-1271572019393 -48 3013638;8152655524053 -49 3009803;-8621192939\
    099 -50 3009801;1216565704335 -48 3009800;21842641638961 -51 3009739;11285898348717 -51 30\
    09736;404547799877 -51 3009734;9108350738261 -50 3009641;-8291411315823 -50 3009640;380377\
    5711281 -50 3009638;1131404288605 -50 3009576;3530492217591 -50 3009574;-4549849606949 -5\
    1 3009544;5319079561905 -50 3009542;5757571538139 -50 1047751;-526970045865 -50 1047750;-1\
    3478644531965 -51 1047591;-950276498589 -48 1047590;7601430521041 -51 1047558;15508458247 \
    -46 1031207;-2130076489217 -49 1031206;-3833384940113 -51 1031205;-3169094899821 -51 10312\
    02;-400174067981 -46 1031201;4034736592109 -51 1031169;23217863357625 -51 523462;-22215436\
    763765 -51 27022145720684544;-1440016306009 -48 27022145720680512;3729968720801 -50 270221\
    45720680456;-8563219405445 -51 27022145718587392;5293660328165 -50 27022145718583808;67405\
    31001773 -50 27022145718583304;1903209021425 -49 27022145452249088;-1751209686295 -48 2702\
    2145452245504;3447261014185 -51 27022145452245056;-263715556245 -45 27022145452245000;4281\
    245453147 -49 27022145450151936;8516640307229 -51 27022145450148352;-15176243754315 -51 27\
    022145450147848;12199234309545 -51 27022145383043072;-11277730232201 -51 27022145383039488\
    \x3b11846052883243 -51 27022145383038984"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 21 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ)
    orbit (21 : Fin 339) 21 318 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (21 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (21 : Fin 339) 21 64 254 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (21 : Fin
      339) 85 64 190 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (21 : Fin
      339) 149 64 126 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (21 : Fin
      339) 213 64 62 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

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

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows021Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows024Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 24 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "36663922074817 -52 956;294913\
    5202957 -50 957;8802915154599 -51 958;-624735767897 -48 959;-3120288022929 -50 958;6096617\
    57907 -47 959;-2910364475135 -50 471;1562724996399 -50 670;1243865589851 -51 473;-36026763\
    6741 -47 672;-509353966219 -48 473;-6873681924285 -51 672;-88144455381 -50 865;-3908056894\
    87 -47 964;2355397666197 -50 968;-2529664740623 -51 969;2193835877123 -48 969;61443306944\
    1 -49 970;5564956950301 -51 965;-1330599457929 -50 966;4065750642683 -51 966;132911455179 \
    -50 967;-585155220775 -48 971;-10109694663651 -51 972;-15176367288171 -51 977;-29742755268\
    7 -46 978;-9276050360971 -51 979;-1416885374077 -51 980;445173956189 -46 979;172581516267 \
    -46 980;-3648291175679 -50 973;930725028803 -51 974;4239192676209 -51 975;-10162805437741 \
    -51 976;-1599572963335 -51 975;15278900162473 -51 976;-2147414579611 -50 981;-102152152725\
    13 -51 989;-3684197345745 -51 992;-845875458775 -51 993;-6840442629503 -51 993;35098732648\
    09 -51 994;400211470605 -51 990;-937467469771 -47 991;-263740185687 -47 991;-378015918601\
    9 -50 995;4900141088547 -50 982;9968294295299 -51 986;12061479847983 -51 987;181513485367\
    3 -50 987;-1588051638791 -50 983;16865746767041 -51 984;-6070943345801 -51 984;15781473103\
    65 -50 985;-805239417453 -50 988;-10979404349681 -51 996;-2688712974181 -51 1000;261357410\
    4099 -50 1001;1837510449559 -50 1001;-623305504687 -49 1002;3620223402177 -49 997;-3994212\
    384049 -51 998;-6965351046857 -51 998;-9110202048583 -51 999"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (24 : Fin 339) 24 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (24 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (24 : Fin 339)) 4503599627370496 true 24 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-6581901871257 -50 1003;761550081\
    59 -46 1004;5286712427253 -51 1005;14887551476243 -51 1012;-6735747262517 -50 1013;-1707526042\
    0609 -51 1014;1684737209833 -50 1015;-1771239349331 -51 1016;2181865217853 -50 1017;-206514893\
    8463 -49 1006;-4830633797729 -51 1007;-1240460500467 -48 1008;9444968901107 -51 1009;-15865384\
    18233 -51 1010;1494989563319 -49 1011;-8685799747293 -50 1018;-5531488739971 -50 1028;34611919\
    65883 -51 1032;640925322595 -50 1033;2289232115627 -51 1034;9458441533493 -51 1035;14413050383\
    661 -51 1029;-1681799868867 -49 1030;1899866974955 -51 1031;366625142559 -49 1036;-85591980124\
    93 -50 1019;-10374816696211 -51 1024;4569412302947 -51 1025;-2393114930669 -50 1026;5329466337\
    067 -50 1020;-90715343121 -48 1021;-2412092608331 -51 1022;-1242471228835 -48 1023;-1392668082\
    413 -49 1027;3093182741679 -51 1037;7018826747495 -51 1042;-2011327915223 -51 1043;40334543749\
    7 -47 1044;-454210278509 -51 1045;2910083174167 -50 1038;-837933647197 -50 1039;-1950392607577\
    3 -51 1040;-165526899703 -50 1041;-540514391613 -51 1046;1991664735271 -50 1047;1029832385051\
    1 -51 1051;-1774727788697 -49 1052;2038834817991 -50 1053;-11500462662301 -51 1048;18277249323\
    53 -49 1049;-24495210193283 -51 1050;-4803505430637 -49 1054;-6586108890679 -51 1055;835008925\
    6619 -50 1066;-202091484089 -45 1070;4288157781015 -51 1071;-425419587737 -49 1072;64783070496\
    69 -50 1073;-2135635281017 -50 1067;-5025607782161 -50 1068;-2022164749675 -50 1069;-202292771\
    9845 -51 1074;-2283312070809 -51 1075;-3427562029773 -50 1056"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (24 : Fin 339) 88 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (24 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (24 : Fin 339)) 4503599627370496 true 88 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-6627318005749 -51 1061;16670\
    26684627 -51 1062;-3240851908741 -51 1063;8208847182583 -51 1057;-13356100252993 -51 1058;\
    -14262458902645 -51 1059;6226314484019 -51 1060;-5193166150445 -51 1064;-9643793765275 -5\
    1 1065;-5587485081999 -50 1076;-12818148964895 -51 1081;-1764832614987 -51 1082;3629511088\
    247 -51 1083;10706632809923 -50 1084;5798285051765 -51 1077;7338373145563 -51 1078;8932306\
    84687 -48 1079;903377638653 -50 1080;2486012823439 -51 1085;711947472847 -50 1086;61939372\
    36171 -51 1004;1050235953367 -50 1005;-369121486725 -48 1012;243341338083 -49 1013;2333810\
    429661 -51 1016;-1432862221405 -48 1017;-12688151024699 -51 1014;-7037253419303 -51 1015;5\
    45435856461 -51 1006;961675396231 -51 1007;-173235905343 -49 1010;-11076269607409 -51 1011\
    \x3b-3513392005139 -50 1008;1269701549725 -49 1009;14740706603665 -51 1018;5768527482985 -\
    51 1028;-905537430969 -51 1032;2108135803965 -51 1034;3175955951189 -49 1033;379806251407 \
    -47 1035;-2473351522883 -51 1029;4657452481895 -50 1031;2285670105625 -51 1030;-8219499111\
    199 -51 1036;4305392882617 -50 1019;588588260559 -51 1024;2033609458921 -51 1026;-37198487\
    9481 -50 1025;-254936652491 -49 1020;85369457815 -46 1022;615010561861 -50 1021;-440400080\
    051 -49 1023;-7308761951725 -51 1027;19016671774605 -51 1037;1240259160957 -49 1042;115892\
    685665 -48 1044;-1095712743935 -51 1043;-5147516924051 -50 1045;1390373064955 -49 1038;-10\
    270722906569 -51 1040;15606736115 -47 1039;-32928830187 -51 1041;7446146459715 -51 1046;-2\
    52390106919 -46 1047"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (24 : Fin 339) 152 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (24 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (24 : Fin 339)) 4503599627370496 true 152 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "6780572825989 -50 1051;1187382557\
    101 -50 1053;1159285311595 -48 1052;84120444835 -46 1048;-5928571015933 -50 1050;-186985595677\
    9 -49 1049;1781862855935 -50 1054;-1521789418233 -50 1055;3124361715727 -50 1066;-14554294354\
    7 -45 1070;2442231031953 -49 1072;3637431072253 -51 1071;-1527145327347 -50 1073;102872483012\
    5 -51 1067;-370234213921 -50 1069;-7148307676347 -51 1068;3075306171337 -51 1074;-216654815355\
    3 -48 1075;-1308173250563 -50 1056;-2650835055865 -50 1061;-2793220300597 -49 1063;-3306833820\
    79 -48 1062;6347325625309 -50 1057;198816924911 -51 1059;122891264381 -48 1058;-9926023321857 \
    -51 1060;-6720355682801 -50 1064;3964272697253 -51 1065;4101314575437 -51 1076;5857010258631 -\
    50 1081;6764486862147 -50 1083;-1576997579431 -49 1082;4346317681827 -49 1084;-2452708841665 -\
    49 1077;-505155206425 -47 1079;-16299112091729 -51 1078;9480559707461 -51 1080;391382420559 -4\
    8 1085;8071309190901 -50 1086;-2623399680851 -50 1087;987490949493 -49 1090;708163153629 -50 1\
    091;-969764446153 -48 1091;2344910157011 -50 1088;-6706717272517 -50 1089;3133483153899 -50 10\
    89;-13780677439439 -51 1092;-10868087587769 -51 1092;-37183231633 -46 1100;7453341480723 -50 1\
    103;219041166161 -50 1104;-4217764587701 -50 1104;-1857268463165 -50 1105;-2775498348497 -49 1\
    101;1242939124517 -51 1102;907975508867 -49 1102;1158763983995 -49 1106;590793293471 -48 1106;\
    4205414365685 -51 1093;-1226236349857 -50 1097;-3891702334483 -51 1098;1620690809023 -49 1098;\
    10402196329535 -51 1094;-2940936144265 -50 1095"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (24 : Fin 339) 216 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (24 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (24 : Fin 339)) 4503599627370496 true 216 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-1498467161781 -50 1095;409600301\
    2091 -51 1096;-2856365811167 -51 1099;1838605614725 -51 1099;4662377546641 -50 1107;-137647868\
    3285 -48 1111;13565375910339 -51 1112;7182822206453 -51 1112;9763633947729 -51 1113;-168009032\
    2189 -50 1108;-2227800394195 -49 1109;16498320191865 -51 1109;-8259624896091 -51 1110;-7835769\
    915097 -51 1114;-25442595995675 -51 1114;2269608363095 -51 1115;-1752822412087 -49 1118;-18091\
    32228757 -49 1119;8018571869321 -50 1119;6394373348245 -50 1116;2083249666301 -51 1117;8592853\
    078579 -51 1117;6874504929883 -51 1120;2192510025975 -51 1121;1806681591497 -50 1121;-44621076\
    88663 -51 1130;428276795211 -49 1133;711621303987 -51 1134;-3680310306715 -51 1134;-5682545856\
    339 -50 1135;-1209901957211 -51 1131;8940337831679 -51 1132;819098005357 -48 1132;669769707302\
    5 -51 1136;3320183669087 -49 1137;2487573518361 -50 1137;469865908291 -49 1122;5015431603463 -\
    51 1126;-3474672917751 -51 1127;1404641479523 -50 1127;-3112888372425 -51 1123;4581655825171 -\
    51 1124;3812955688243 -51 1124;4690402110843 -50 1125;-10953244389905 -51 1128;-134896856043 -\
    51 1129;-89108952579 -50 1129;7023092490763 -51 1138;-515210944793 -48 1142;-5398495945069 -5\
    1 1143;-2519467812645 -51 1143;-1568052725075 -50 1144;2490805108389 -49 1139;-438085539571 -4\
    9 1140;414539573167 -48 1140;-4841310109691 -50 1141;-7641610326927 -51 1145;1560442513257 -4\
    9 1146;-3601899111253 -50 1146"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (24 : Fin 339) 280 59 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (24 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (24 : Fin 339)) 4503599627370496 true 280 59 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-481014084739 -50 1146;-76416\
    10326927 -51 1145;-1568052725075 -50 1144;-3958981878857 -50 1143;-515210944793 -48 1142;-4841\
    310109691 -50 1141;390993606763 -49 1140;2490805108389 -49 1139;7023092490763 -51 1138;9127940\
    856535 -50 1137;6697697073025 -51 1136;-5682545856339 -50 1135;-371086125341 -48 1134;42827679\
    5211 -49 1133;15493121874535 -51 1132;-1209901957211 -51 1131;-4462107688663 -51 1130;-3131147\
    61201 -51 1129;-10953244389905 -51 1128;-665389958705 -51 1127;5015431603463 -51 1126;46904021\
    10843 -50 1125;4197305756707 -50 1124;-3112888372425 -51 1123;469865908291 -49 1122;5805873208\
    969 -51 1121;6874504929883 -51 1120;4400307411807 -50 1119;-1752822412087 -49 1118;66725642155\
    5 -47 1117;6394373348245 -50 1116;2269608363095 -51 1115;-8319591477693 -49 1114;976363394772\
    9 -51 1113;2593524764599 -48 1112;-1376478683285 -48 1111;-8259624896091 -51 1110;758711861508\
    5 -51 1109;-1680090322189 -50 1108;4662377546641 -50 1107;2340350570937 -49 1106;-185726846316\
    5 -50 1105;-999680855385 -48 1104;7453341480723 -50 1103;4874841159985 -51 1102;-277549834849\
    7 -49 1101;-37183231633 -46 1100;-508880098221 -50 1099;2591060901609 -51 1098;-1226236349857 \
    -50 1097;4096003012091 -51 1096;-2219701653023 -49 1095;10402196329535 -51 1094;4205414365685 \
    -51 1093;-3081095628401 -48 1092;-3170894630983 -50 1091;987490949493 -49 1090;-1786617059309 \
    -49 1089;2344910157011 -50 1088;-2623399680851 -50 1087;2195814165937 -48 1086;5617072187911 -\
    51 1085;19399268173577 -50 1084;17158484812541 -51 1083;-8072822932711 -51 1082;-110412844763\
    3 -51 1081;11287314984767 -51 1080;-117079728163 -48 1079;-4480369473083 -50 1078;-40125503148\
    95 -51 1077;-7073655588561 -51 1076;-19615697299233 -51 1075;263094612873 -49 1074;24755808611\
    61 -49 1073;252101430527 -46 1072;1981397213317 -49 1071;-86908606909 -43 1070;-598099740899 -\
    48 1069;-17199523240669 -51 1068;-3242545731909 -51 1067;5737225486173 -49 1066;-283976053401\
    1 -50 1065;-18633877516047 -51 1064;-14413733111129 -51 1063;-978440372005 -51 1062;-119289881\
    17479 -51 1061;-1849854418919 -50 1060;-7031820988867 -50 1059;-12372970137945 -51 1058;209034\
    98433201 -51 1057;-295983455021 -46 1056;-9629687727145 -51 1055;-7825148005339 -50 1054;80655\
    4343773 -48 1053;543842834493 -49 1052;23859469502489 -51 1051;-36352352225149 -51 1050;-21065\
    512213 -48 1049;-8808608427581 -51 1048;-2046576975433 -50 1047;3452816034051 -50 1046;-107492\
    44126611 -51 1045;922583560659 -48 1044;-1553520329579 -50 1043;11979863391323 -51 1042;-36398\
    2629593 -51 1041;-14887324491171 -50 1040;-713079758277 -50 1039;5690829304077 -50 1038;552746\
    3629071 -49 1037;-6752998540963 -51 1036;15535341556005 -51 1035;549670989949 -48 1034;6992837\
    224973 -50 1033;1277827267457 -50 1032;11214771938745 -51 1031;-4441529369843 -51 1030;5969849\
    430389 -50 1029;-5294449996957 -51 1028;-12879434281377 -51 1027;-2752620402417 -51 1026;38254\
    42543985 -51 1025;-2446557108913 -49 1024;-2925342537721 -49 1023;319730041749 -51 1022;252149\
    189377 -50 1021;4819593032085 -50 1020;-1063451282469 -48 1019;-2630892890921 -51 1018;-354958\
    3667767 -50 1017;281285540165 -50 1016;-3667778999637 -51 1015;-7440852861327 -49 1014;-624906\
    4586351 -50 1013;11934579582443 -51 1012;-5096311354133 -51 1011;-2279482039605 -51 1010;14523\
    775100007 -51 1009;-8475234007007 -50 1008;-1934479200749 -50 1007;-7715159897391 -51 1006;738\
    7184333987 -51 1005;8630897497259 -51 1004;-6581901871257 -50 1003;-623305504687 -49 1002;2225\
    542276829 -49 1001;-2688712974181 -51 1000;-9110202048583 -51 999;-5479781715453 -50 998;36202\
    23402177 -49 997;-10979404349681 -51 996;-3780159186019 -50 995;3509873264809 -51 994;-3843159\
    044139 -50 993;-3684197345745 -51 992;-600603827729 -46 991;400211470605 -51 990;-102152152725\
    13 -51 989;-805239417453 -50 988;15691749555329 -51 987;9968294295299 -51 986;1578147310365 -5\
    0 985;1349350427655 -48 984;-1588051638791 -50 983;4900141088547 -50 982;-2147414579611 -50 98\
    1;4105723146467 -51 980;4969516237077 -51 979;-297427552687 -46 978;-15176367288171 -51 977;12\
    79023681183 -49 976;1319809856437 -50 975;930725028803 -51 974;-3648291175679 -50 973;-1010969\
    4663651 -51 972;-585155220775 -48 971;614433069441 -49 970;15021022276361 -51 969;235539766619\
    7 -50 968;132911455179 -50 967;1404551726825 -51 966;5564956950301 -51 965;-390805689487 -47 9\
    64;594587747917 -48 959;2562339108741 -51 958;2949135202957 -50 957;36663922074817 -52 956;-88\
    144455381 -50 865;-12637964112141 -51 672;1562724996399 -50 670;-2830966139901 -51 473;-291036\
    4475135 -50 471"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "390993606763 -49 27030391858663424;-4\
    81014084739 -50 27030391858659840;2490805108389 -49 27030391856566272;-7641610326927 -51 2\
    7030391856562688;-3958981878857 -50 27030391850271232;-515210944793 -48 27030391848174080;\
    -4841310109691 -50 27030391728640000;7023092490763 -51 27030391713959936;-1568052725075 -5\
    0 27030391713956352;-313114761201 -51 27030323413942272;-10953244389905 -51 27030323411845\
    120;-665389958705 -51 27030323407650816;5015431603463 -51 27030323405553664;4197305756707 \
    -50 27030323139215360;15493121874535 -51 27030323139186688;9127940856535 -50 2703032313918\
    3104;-3112888372425 -51 27030323137118208;-1209901957211 -51 27030323137089536;66976970730\
    25 -51 27030323137085952;-371086125341 -48 27030323130794496;428276795211 -49 270303231286\
    97344;4690402110843 -50 27030323009191936;469865908291 -49 27030323002900480;-446210768866\
    3 -51 27030322994483200;-5682545856339 -50 27030322994479616;5805873208969 -51 27030318850\
    510848;6874504929883 -51 27030318848413696;667256421555 -47 27030318844219392;639437334824\
    5 -50 27030318842122240;4400307411807 -50 27030318835830784;-1752822412087 -49 27030318833\
    733632;2269608363095 -51 27030318699515904;-8319591477693 -49 27025993950564352;-168009032\
    2189 -50 27025993948467200;-1376478683285 -48 27025993940078592;2195814165937 -48 27025993\
    818443776;5617072187911 -51 27025993816346624;7587118615085 -51 27025993814278144;-1170797\
    28163 -48 27025993814249472;-4480369473083 -50 27025993812152320;-4012550314895 -51 270259\
    93810055168;37906682929333 -51 27025993805860864;-8072822932711 -51 27025993803763712;-110\
    4128447633 -51 27025993801666560;-8259624896091 -51 27025993747169280;11287314984767 -51 2\
    7025993742974976;9763633947729 -51 27025993738752000;19399268173577 -50 27025993734557696;\
    4662377546641 -50 27025993671643136;-7073655588561 -51 27025993667448832;-508880098221 -5\
    0 27025925499551744;-1226236349857 -50 27025925497454592;-2839760534011 -50 27025925367431\
    168;-18633877516047 -51 27025925365334016;-738917013095 -47 27025925363236864;-97844037200\
    5 -51 27025925361139712;-11928988117479 -51 27025925359042560;2340350570937 -49 2702592523\
    1087616;10402196329535 -51 27025925229019136;-2775498348497 -49 27025925228990464;-7031820\
    988867 -50 27025925224824832;4874841159985 -51 27025925224796160;7453341480723 -50 2702592\
    5220601856;-19615697299233 -51 27025925098967040;263094612873 -49 27025925096869888;-22197\
    01653023 -49 27025925094801408;-598099740899 -48 27025925094772736;-12372970137945 -51 270\
    25925092704256;-17199523240669 -51 27025925092675584;20903498433201 -51 27025925090607104;\
    -3242545731909 -51 27025925090578432;8724866723 -48 27025925086384128;1981397213317 -49 27\
    025925084286976;-86908606909 -43 27025925082189824;4096003012091 -51 27025925027692544;-18\
    49854418919 -50 27025925023498240;-1857268463165 -50 27025925019275264;2475580861161 -49 2\
    7025925015080960;4205414365685 -51 27025924960583680;-295983455021 -46 27025924956389376;-\
    37183231633 -46 27025924952166400;5737225486173 -49 27025924947972096;-3081095628401 -48 2\
    7025920936120320;2344910157011 -50 27025920934023168;987490949493 -49 27025920925634560;-9\
    629687727145 -51 27025920803999744;-7825148005339 -50 27025920801902592;-1786617059309 -4\
    9 27025920799834112;-36352352225149 -51 27025920799805440;-21065512213 -48 270259207977082\
    88;-8808608427581 -51 27025920795611136;55322744109 -50 27025920791416832;543842834493 -4\
    9 27025920789319680;23859469502489 -51 27025920787222528;-2623399680851 -50 27025920657199\
    104;-2046576975433 -50 27025920653004800;3452816034051 -50 27023794860199936;-148873244911\
    71 -50 27023794858102784;5690829304077 -50 27023794856005632;922583560659 -48 270237948497\
    14176;11979863391323 -51 27023794847617024;-6581901871257 -50 27023794725982208;-179014214\
    6147 -51 27023794721816576;-5479781715453 -50 27023794721787904;-9110202048583 -51 2702379\
    4719690752;3620223402177 -49 27023794717593600;-4954115678453 -51 27023794713399296;-62330\
    5504687 -49 27023794711302144;-2688712974181 -51 27023794709204992;5527463629071 -49 27023\
    794646290432;-10979404349681 -51 27023794642096128;-12879434281377 -51 27023657689710592;-\
    2752620402417 -51 27023657687613440;-2446557108913 -49 27023657685516288;-805239417453 -5\
    0 27023657555492864;9758596049657 -50 27023657551298560;9968294295299 -51 2702365754710425\
    6;-6752998540963 -51 27023657421246464;319730041749 -51 27023657419177984;11214771938745 -\
    51 27023657419149312;4819593032085 -50 27023657417080832;5969849430389 -50 270236574170521\
    60;1349350427655 -48 27023657412886528;-4441529369843 -51 27023657412857856;549670989949 -\
    48 27023657410760704;1277827267457 -50 27023657408663552;-2925342537721 -49 27023657349971\
    968;1578147310365 -50 27023657345777664;15535341556005 -51 27023657341554688;-378015918601\
    9 -50 27023657287028736;252149189377 -50 27023657282863104;-600603827729 -46 2702365728283\
    4432;-1588051638791 -50 27023657278668800;400211470605 -51 27023657278640128;157483909041\
    7 -49 27023657274445824;3509873264809 -51 27023657272348672;-3684197345745 -51 27023657270\
    251520;-1063451282469 -48 27023657215754240;4900141088547 -50 27023657211559936;-529444999\
    6957 -51 27023657207336960;-10215215272513 -51 27023657203142656;-2630892890921 -51 270236\
    48831311872;-5096311354133 -51 27023648829214720;-1934479200749 -50 27023648827117568;-354\
    9583667767 -50 27023648820826112;-6249064586351 -50 27023648818728960;-2147414579611 -50 2\
    7023648697094144;14523775100007 -51 27023648692928512;1279023681183 -49 27023648692899840;\
    930725028803 -51 27023648688705536;218972073415 -50 27023648684511232;-297427552687 -46 27\
    023648680316928;7387184333987 -51 27023648617402368;-10109694663651 -51 27023648613208064;\
    1670374637183 -51 27022695208062976;5564956950301 -51 27022695205965824;17478754554125 -5\
    1 27022695199674368;2355397666197 -50 27022695197577216;-390805689487 -47 2702269513046835\
    2;594587747917 -48 27022145720713216;2949135202957 -50 27022145718616064;-88144455381 -50 \
    27022145651507200;-12637964112141 -51 27022145452277760;1562724996399 -50 2702214545018060\
    8;-2830966139901 -51 22518270944871424;1319809856437 -50 22518270944870976;-8475234007007 \
    -50 22518270944870920;-2279482039605 -51 22518270944870913;-2910364475135 -50 225182709427\
    74272;-3648291175679 -50 22518270942773824;-7715159897391 -51 22518270942773761;2562339108\
    741 -51 22518270938579968;-24793895208231 -51 22518270938579464;281285540165 -50 225182709\
    38579457;36663922074817 -52 22518270936482816;-15176367288171 -51 22518270936482368;119345\
    79582443 -51 22518270936482305;-585155220775 -48 22518270869373504;8630897497259 -51 22518\
    270869373441"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 24 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ)
    orbit (24 : Fin 339) 24 315 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (24 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (24 : Fin 339) 24 64 251 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (24 : Fin
      339) 88 64 187 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (24 : Fin
      339) 152 64 123 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (24 : Fin
      339) 216 64 59 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 24 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 24 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows024Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows025Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 25 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "51361622472377 -52 1147;127916536\
    6599 -51 959;-1507061808053 -50 1148;1591955370871 -51 959;-18985494061 -48 1148;164195532126\
    9 -49 472;-24698106142943 -51 671;-1919019268295 -51 474;-7097629588209 -51 673;-281757411765\
    3 -51 474;11322693540337 -51 673;-10209581979171 -51 866;-273556581007 -47 1151;5907897050955 \
    -51 1155;-1027325441281 -51 1156;5898969274755 -50 1156;4301543318927 -51 1157;11123515570101 \
    -50 1152;-2010101375021 -48 1153;7482107288121 -50 1153;1614692788241 -51 1154;-1180856806983 \
    -50 1158;408965405859 -49 1159;5860258777931 -51 1164;6971979321705 -51 1165;-110513750983 -5\
    1 1166;4849044594507 -51 1167;4254267989831 -51 1166;3180781379987 -49 1167;4007959765833 -50 \
    1160;-10836297718975 -51 1161;-4923090771751 -50 1162;4882144717399 -49 1163;1923166554965 -5\
    1 1162;8148809179859 -51 1163;5659564732973 -50 1168;-3989780531621 -51 1176;118554821637 -47 \
    1179;-124022647197 -49 1180;-16191846757455 -51 1180;8788565037749 -51 1181;1079466003015 -50 \
    1177;-5787470945297 -50 1178;-4561273835241 -50 1178;5969214053789 -50 1182;4150717198067 -51 \
    1169;3004685055533 -51 1173;6929316425101 -51 1174;312716745559 -48 1174;-2316559310635 -49 11\
    70;-4354355851657 -51 1171;-13590208197227 -51 1171;14849863966465 -51 1172;-10727859097837 -5\
    1 1175;8408056366539 -50 1183;1143904088263 -49 1187;-4630072166653 -50 1188;7747537184677 -5\
    0 1188;11332978620383 -51 1189;-8852989680251 -50 1184;2775143295707 -51 1185;614957928623 -4\
    9 1185;3643646825413 -51 1186;1452034704915 -49 1190"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (25 : Fin 339) 25 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (25 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (25 : Fin 339)) 4503599627370496 true 25 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "367479728843 -51 1191;50585611831\
    61 -51 1192;2005290235175 -49 1199;10613936195957 -51 1200;-2173491244103 -48 1201;-4782324390\
    657 -49 1202;-1325556652245 -51 1203;-12000366177649 -51 1204;-17956358758875 -51 1193;-130922\
    82594323 -51 1194;5417225700709 -51 1195;15980402590935 -51 1196;-10548121324339 -51 1197;5996\
    030606731 -50 1198;-448931668091 -50 1205;8317176608105 -51 1215;2612792308491 -51 1219;526288\
    1919645 -50 1220;7985328055 -47 1221;937600847751 -51 1222;-719419079423 -50 1216;-12052432589\
    655 -50 1217;1884679252277 -49 1218;5418613774793 -49 1223;-4607049861801 -51 1206;-4265617503\
    917 -50 1211;-608643032947 -50 1212;9443336161861 -51 1213;-2216024940051 -51 1207;64422920460\
    9 -50 1208;-8056240834179 -50 1209;38086505103 -46 1210;8771245243093 -51 1214;-6071130696017 \
    -51 1224;13979157926129 -51 1229;9633048743119 -50 1230;-7513321778521 -51 1231;-345455752783\
    5 -49 1232;692420514659 -49 1225;801657841183 -51 1226;-10570362419643 -51 1227;9391179704659 \
    -51 1228;1740859875999 -51 1233;2517320276271 -51 1234;5743816984965 -51 1238;-3414727681925 -\
    50 1239;7483266525693 -50 1240;-3581952126333 -48 1235;2943037060535 -50 1236;1890216324289 -5\
    0 1237;2659273857471 -50 1241;-2080693340203 -50 1242;2617124610921 -50 1253;4871943173993 -5\
    1 1257;-2479050128537 -50 1258;10349512572529 -50 1259;-2993155993479 -51 1260;-2316108415071\
    7 -51 1254;-17188728155599 -51 1255;575762821867 -50 1256;5809437151447 -51 1261;-752207820985\
    5 -50 1262;5047902125823 -50 1243;1764468181529 -50 1248"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (25 : Fin 339) 89 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (25 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (25 : Fin 339)) 4503599627370496 true 89 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-6417961563911 -50 1249;170311695\
    7935 -51 1250;-6263078420067 -50 1244;-9781406727117 -51 1245;15752252110213 -51 1246;45484088\
    58777 -51 1247;-15269538714979 -51 1251;3391918570155 -51 1252;-204505632437 -49 1263;-7667978\
    889253 -51 1268;-1943796699479 -49 1269;1939335759625 -50 1270;4058544322447 -50 1271;60924527\
    19775 -50 1264;6298661953339 -51 1265;-4602212170203 -50 1266;-308307320873 -49 1267;445690700\
    5067 -49 1272;3061007416123 -50 1273;-4739631608453 -50 1191;-1027983581441 -50 1192;-28734804\
    05833 -50 1199;8396519028975 -50 1200;4928449278551 -51 1203;-6996270005435 -51 1204;226183453\
    87319 -51 1201;-293020933637 -46 1202;3079312448453 -51 1193;-3975538502479 -49 1194;164052827\
    33741 -51 1197;17459144288163 -51 1198;-3332613600457 -50 1195;-105129916513 -50 1196;10881875\
    448971 -50 1205;5184916843333 -51 1215;-1806672229459 -51 1219;-10838424007259 -50 1221;124187\
    546759 -44 1220;-42352311933 -45 1222;-4801378301739 -51 1216;1228640376031 -51 1218;-44135960\
    62315 -50 1217;8609966214995 -51 1223;2077905616175 -48 1206;-5353200119803 -51 1211;985528406\
    3253 -50 1213;-7096564038267 -50 1212;-5359044316565 -51 1207;-2197305396951 -49 1209;-1181886\
    465137 -50 1208;3326640241731 -50 1210;-5870267190771 -49 1214;150878493117 -51 1224;-81288785\
    8497 -48 1229;-8543047166951 -51 1231;-340776246641 -50 1230;-72535233993 -48 1232;-1041131291\
    1781 -51 1225;-4603218093985 -51 1227;2912461467609 -51 1226;-341806273857 -46 1228;4252108172\
    701 -51 1233;-3515650844235 -51 1234;7328582200407 -51 1238"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (25 : Fin 339) 153 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (25 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (25 : Fin 339)) 4503599627370496 true 153 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "17897957527887 -51 1240;303721152\
    3113 -49 1239;260673516511 -46 1235;-10695989519267 -51 1237;375059529971 -47 1236;70980440582\
    7 -49 1241;-669847226087 -51 1242;-1918850758753 -49 1253;-1150971034707 -50 1257;-31659256002\
    5 -50 1259;745442020323 -51 1258;12893477479587 -51 1260;-3965437523229 -51 1254;-96400819562\
    9 -48 1256;-3792962696951 -50 1255;-1905691624157 -51 1261;-6851041878901 -51 1262;-2344047671\
    317 -50 1243;-287682382753 -49 1248;-3679711995473 -51 1250;996737840431 -48 1249;-28166168376\
    87 -48 1244;-1848136902879 -50 1246;6343775310817 -51 1245;-2200343465519 -50 1247;-9550463430\
    11 -48 1251;193316997453 -51 1252;507689929527 -50 1263;140225645513 -47 1268;-6208133942121 -\
    51 1270;-972811640683 -48 1269;-194088513121 -45 1271;-10221013408391 -51 1264;5106715824919 -\
    51 1266;-6596656105065 -51 1265;-16491240657669 -51 1267;7711209206407 -51 1272;5198574540867 \
    -49 1273;-2220951270199 -51 1274;49014122973 -46 1277;17943087595989 -51 1278;2365307312877 -5\
    0 1278;-2406257869279 -50 1275;-3253037512479 -48 1276;-8069009621801 -50 1276;-3870796083150\
    5 -51 1279;-3246178344033 -50 1279;1201862185201 -51 1287;-4359183023197 -51 1290;-30022960761\
    71 -50 1291;2689447525831 -49 1291;1523766629395 -50 1292;-7648717959383 -51 1288;401397715597\
    7 -51 1289;-1474669138015 -49 1289;1731141716311 -50 1293;20214288153339 -51 1293;-11256803598\
    787 -51 1280;16437989029195 -51 1284;164353848179 -48 1285;10474012746151 -51 1285;60555346836\
    17 -51 1281;-21287121421395 -51 1282;1519365776675 -49 1282"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (25 : Fin 339) 217 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (25 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (25 : Fin 339)) 4503599627370496 true 217 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "3393462514735 -50 1283;1778386242\
    867 -49 1286;217022463073 -48 1286;3479559210161 -51 1294;-6773607217357 -51 1298;420057531735\
    5 -51 1299;-2248708783561 -49 1299;-5809105729547 -51 1300;-6935030723113 -51 1295;-9857202621\
    9 -50 1296;1262412939071 -51 1296;2017824127825 -48 1297;858879211331 -46 1301;-3307947246631 \
    -50 1301;3328582242345 -51 1302;-4519956717377 -49 1305;-797424525297 -50 1306;6583544081631 -\
    51 1306;14048761782881 -51 1303;-8780190653213 -51 1304;3653545645811 -51 1304;249702453069 -4\
    9 1307;4822291727571 -51 1308;-685836269219 -51 1308;-7052423082071 -51 1317;-2536944137009 -4\
    9 1320;383188135475 -49 1321;-215761824681 -49 1321;2741778032821 -51 1322;-1459629078007 -51 \
    1318;2844255824033 -51 1319;-551079543815 -47 1319;-1941803385299 -49 1323;4464834847905 -51 1\
    324;4724531865257 -50 1324;-4824318183473 -50 1309;-632386707965 -49 1313;-5240210701207 -51 1\
    314;1459150151885 -49 1314;-7567802908909 -51 1310;-6541508922927 -51 1311;7222806903165 -50 1\
    311;7131476227165 -51 1312;645190570351 -50 1315;-1288612721665 -49 1316;-449803482055 -48 131\
    6;-10487056566077 -51 1325;3207664380567 -51 1329;-1775055682147 -51 1330;7616409780967 -50 13\
    30;3553380074183 -50 1331;3543776632291 -49 1326;609214973205 -50 1327;63954232735 -48 1327;-1\
    906697318503 -51 1328;-3277999173791 -49 1332;-2814494787561 -49 1333;217160275511 -49 1333"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (25 : Fin 339) 281 58 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (25 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (25 : Fin 339)) 4503599627370496 true 281 58 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-1298667256025 -48 1333;-\
    3277999173791 -49 1332;3553380074183 -50 1331;13457763879787 -51 1330;3207664380567 -51 13\
    29;-1906697318503 -51 1328;865031904145 -50 1327;3543776632291 -49 1326;-10487056566077 -5\
    1 1325;13913898578419 -51 1324;-1941803385299 -49 1323;2741778032821 -51 1322;83713155397 \
    -48 1321;-2536944137009 -49 1320;-5973016877007 -51 1319;-1459629078007 -51 1318;-70524230\
    82071 -51 1317;-2188219685775 -49 1316;645190570351 -50 1315;596389906333 -51 1314;-632386\
    707965 -49 1313;7131476227165 -51 1312;7904104883403 -51 1311;-7567802908909 -51 1310;-482\
    4318183473 -50 1309;258528466147 -47 1308;249702453069 -49 1307;4988695031037 -51 1306;-45\
    19956717377 -49 1305;-2563322503701 -50 1304;14048761782881 -51 1303;3328582242345 -51 130\
    2;10434120134665 -50 1301;-5809105729547 -51 1300;-4794259816889 -51 1299;-6773607217357 -\
    51 1298;2017824127825 -48 1297;1065268886633 -51 1296;-6935030723113 -51 1295;347955921016\
    1 -51 1294;23676571585961 -51 1293;1523766629395 -50 1292;2376598975491 -50 1291;-43591830\
    23197 -51 1290;-1884699396083 -51 1289;-7648717959383 -51 1288;1201862185201 -51 1287;2212\
    431169013 -49 1286;11788843531583 -51 1285;16437989029195 -51 1284;3393462514735 -50 1283;\
    -15209658314695 -51 1282;6055534683617 -51 1281;-11256803598787 -51 1280;-45200317519571 -\
    51 1279;22673702221743 -51 1278;49014122973 -46 1277;-21081159671717 -50 1276;-24062578692\
    79 -50 1275;-2220951270199 -51 1274;13458156497857 -50 1273;25538837226675 -51 1272;-21522\
    88097425 -50 1271;-2329462422871 -51 1270;-3889419980845 -49 1269;-5424368561045 -51 1268;\
    -17724469941161 -51 1267;-4097708515487 -51 1266;-148997075863 -50 1265;1963892031159 -51 \
    1264;98678664653 -50 1263;-21895198298611 -51 1262;1951872763645 -50 1261;2475080371527 -4\
    9 1260;1254115001563 -47 1259;-4212658236751 -51 1258;2570001104579 -51 1257;-328026996064\
    9 -50 1256;-24774653549501 -51 1255;-13563260836973 -50 1254;-1220576906585 -50 1253;44815\
    4445951 -48 1252;-22909909459067 -51 1251;-988297518769 -50 1250;-2431010202187 -50 1249;1\
    189103416023 -50 1248;147721927739 -51 1247;12055978304455 -51 1246;-859407854075 -49 1245\
    \x3b-17529545770815 -50 1244;1351927227253 -49 1243;-4831233906493 -51 1242;4078882669125 \
    -50 1241;32864490579273 -51 1240;2659695364301 -50 1239;3268099796343 -49 1238;-6915556870\
    689 -51 1237;5943513300303 -50 1236;-2539258060289 -48 1235;-249582641991 -49 1234;1498242\
    012175 -49 1233;-3599627995821 -49 1232;-250880764773 -45 1231;4646136248239 -49 1230;7476\
    055058153 -51 1229;-1546621058765 -51 1228;-3793395128407 -49 1227;464264913599 -48 1226;-\
    7641630853145 -51 1225;-1480063050725 -49 1224;30284421314167 -51 1223;-1772947115961 -51 \
    1222;-10774541382819 -50 1221;13210884912221 -50 1220;100765009879 -48 1219;8767357385139 \
    -51 1218;-8233014325985 -49 1217;-6240216460585 -51 1216;6751046725719 -50 1215;-147098235\
    19991 -51 1214;29153904288367 -51 1213;-3852603535607 -49 1212;-13884435127637 -51 1211;39\
    36024323379 -50 1210;-12450851628081 -50 1209;-33603578783 -46 1208;-946883657077 -48 1207\
    \x3b12016195067599 -51 1206;652058986305 -46 1205;-4749159045771 -49 1204;1801446313153 -5\
    0 1203;-7126491859753 -49 1202;5230415434495 -51 1201;27406974253907 -51 1200;113710006451\
    7 -50 1199;29451205501625 -51 1198;2928580704701 -50 1197;15770142757909 -51 1196;-1248001\
    500205 -51 1195;-28994436604239 -51 1194;-7438523155211 -50 1193;3002594020279 -51 1192;-9\
    111783488063 -51 1191;1452034704915 -49 1190;11332978620383 -51 1189;389683127253 -47 1188\
    \x3b1143904088263 -49 1187;3643646825413 -51 1186;5234975010199 -51 1185;-8852989680251 -5\
    0 1184;8408056366539 -50 1183;5969214053789 -50 1182;8788565037749 -51 1181;-1668793734624\
    3 -51 1180;118554821637 -47 1179;-5174372390269 -49 1178;1079466003015 -50 1177;-398978053\
    1621 -51 1176;-10727859097837 -51 1175;9431050389573 -51 1174;3004685055533 -51 1173;14849\
    863966465 -51 1172;-4486141012221 -49 1171;-2316559310635 -49 1170;4150717198067 -51 1169;\
    5659564732973 -50 1168;17572170114455 -51 1167;32373079991 -44 1166;6971979321705 -51 1165\
    \x3b5860258777931 -51 1164;27677388049455 -51 1163;-7923014988537 -51 1162;-1083629771897\
    5 -51 1161;4007959765833 -50 1160;408965405859 -49 1159;-1180856806983 -50 1158;4301543318\
    927 -51 1157;10770613108229 -51 1156;5907897050955 -51 1155;1614692788241 -51 1154;-558298\
    211963 -50 1153;11123515570101 -50 1152;-273556581007 -47 1151;-1583003784297 -50 1148;513\
    61622472377 -52 1147;1435560368735 -50 959;-10209581979171 -51 866;16504156063 -43 673;-24\
    698106142943 -51 671;-1184148346487 -49 474;1641955321269 -49 472"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "13457763879787 -51 16776556;320766438\
    0567 -51 16776555;-4329637119955 -50 16776268;66444364625 -47 16776267;-3380296417711 -51 \
    16776235;-1906697318503 -51 16776203;83713155397 -48 16775532;-2536944137009 -49 16775531;\
    1985220425353 -49 16775244;-9226842619203 -51 16775243;-2155322524625 -50 16775211;5963899\
    06333 -51 16711020;-632386707965 -49 16711019;-2188219685775 -49 16710892;645190570351 -5\
    0 16710891;7904104883403 -51 16710732;-7567802908909 -51 16710731;-4824318183473 -50 16710\
    699;7131476227165 -51 16710667;4988695031037 -51 16709996;-4519956717377 -49 16709995;2585\
    28466147 -47 16709868;249702453069 -49 16709867;-2563322503701 -50 16709708;1404876178288\
    1 -51 16709707;3328582242345 -51 16709675;-6773607217357 -51 16252234;10434120134665 -50 1\
    6252141;13458156497857 -50 16252140;25538837226675 -51 16252139;-445232639985 -47 16252138\
    \x3b-3889419980845 -49 16252136;-5424368561045 -51 16252135;-5809105729547 -51 16252106;-2\
    152288097425 -50 16252103;-6935030723113 -51 16252045;-4097708515487 -51 16252043;10652688\
    86633 -51 16251978;-148997075863 -50 16251976;1963892031159 -51 16251975;2017824127825 -4\
    8 16251917;-17724469941161 -51 16251915;3479559210161 -51 16251914;98678664653 -50 1625191\
    1;23676571585961 -51 16250187;-4359183023197 -51 16250186;-21895198298611 -51 16250092;195\
    1872763645 -50 16250091;12409518987995 -50 16250090;-4212658236751 -51 16250088;2570001104\
    579 -51 16250087;1523766629395 -50 16250058;2475080371527 -49 16250055;-7648717959383 -51 \
    16250026;-3280269960649 -50 16250023;-1884699396083 -51 16249930;-24774653549501 -51 16249\
    928;-13563260836973 -50 16249927;1201862185201 -51 16249866;-1220576906585 -50 16249863;16\
    437989029195 -51 16186698;2212431169013 -49 16186605;448154445951 -48 16186604;-2290990945\
    9067 -51 16186603;9812248494045 -51 16186602;-2431010202187 -50 16186600;1189103416023 -5\
    0 16186599;6055534683617 -51 16186509;12055978304455 -51 16186507;-15209658314695 -51 1618\
    6442;-859407854075 -49 16186440;-17529545770815 -50 16186439;3393462514735 -50 16186381;14\
    7721927739 -51 16186379;-11256803598787 -51 16186378;1351927227253 -49 16186375;-452003175\
    19571 -51 16184651;49014122973 -46 16184650;-4831233906493 -51 16184556;4078882669125 -50 \
    16184555;6942274100127 -48 16184554;2659695364301 -50 16184552;3268099796343 -49 16184551;\
    -2406257869279 -50 16184490;-6915556870689 -51 16184487;-21081159671717 -50 16184394;59435\
    13300303 -50 16184392;-2539258060289 -48 16184391;-2220951270199 -51 16184330;-24958264199\
    1 -49 16184327;-1298667256025 -48 15727852;-3277999173791 -49 15727851;13457763879787 -51 \
    15727848;3207664380567 -51 15727847;3553380074183 -50 15727815;865031904145 -50 15727688;3\
    543776632291 -49 15727687;-1906697318503 -51 15727627;-10487056566077 -51 15727623;1391389\
    8578419 -51 15725804;-1941803385299 -49 15725803;83713155397 -48 15725800;-2536944137009 -\
    49 15725799;2741778032821 -51 15725767;-5973016877007 -51 15725640;-1459629078007 -51 1572\
    5639;-7052423082071 -51 15725575;-2188219685775 -49 15662316;645190570351 -50 15662315;596\
    389906333 -51 15662312;-632386707965 -49 15662311;7904104883403 -51 15662152;-756780290890\
    9 -51 15662151;7131476227165 -51 15662091;-4824318183473 -50 15662087;258528466147 -47 156\
    60268;249702453069 -49 15660267;4988695031037 -51 15660264;-4519956717377 -49 15660263;-25\
    63322503701 -50 15660104;14048761782881 -51 15660103;3328582242345 -51 15660039;1498242012\
    175 -49 8125739;-250880764773 -45 8125738;7476055058153 -51 8125737;1452034704915 -49 8125\
    675;6204868757251 -49 8125673;1143904088263 -49 8125671;-3599627995821 -49 8125641;1133297\
    8620383 -51 8125639;-3793395128407 -49 8125578;-7641630853145 -51 8125577;5234975010199 -5\
    1 8125575;464264913599 -48 8125513;-8852989680251 -50 8125511;-1546621058765 -51 8125481;3\
    643646825413 -51 8125479;-1480063050725 -49 8125449;8408056366539 -50 8125447;302844213141\
    67 -51 8123691;-10774541382819 -50 8123690;100765009879 -48 8123689;5969214053789 -50 8123\
    627;9733832478199 -51 8123625;118554821637 -47 8123623;-1772947115961 -51 8123593;87885650\
    37749 -51 8123591;8767357385139 -51 8123530;-6240216460585 -51 8123529;-5174372390269 -49 \
    8123527;-8233014325985 -49 8123465;1079466003015 -50 8123463;6751046725719 -50 8123401;-39\
    89780531621 -51 8123399;-14709823519991 -51 8060203;29153904288367 -51 8060202;-1388443512\
    7637 -51 8060201;-10727859097837 -51 8060139;-5979363752855 -51 8060137;3004685055533 -51 \
    8060135;-12450851628081 -50 8060042;-946883657077 -48 8060041;-4486141012221 -49 8060039;-\
    33603578783 -46 8059977;-2316559310635 -49 8059975;3936024323379 -50 8059945;1484986396646\
    5 -51 8059943;12016195067599 -51 8059913;4150717198067 -51 8059911;652058986305 -46 805815\
    5;-4749159045771 -49 8058154;27406974253907 -51 8058153;5659564732973 -50 8058091;-1093379\
    7324557 -51 8058089;6971979321705 -51 8058087;29451205501625 -51 8057994;-28994436604239 -\
    51 8057993;27677388049455 -51 8057991;15770142757909 -51 8057929;-10836297718975 -51 80579\
    27;3002594020279 -51 8057865;408965405859 -49 8057863;10434120134665 -50 7339307;-67736072\
    17357 -51 7339305;13458156497857 -50 7339244;25538837226675 -51 7339243;-445232639985 -47 \
    7339241;-3889419980845 -49 7339240;-5424368561045 -51 7339239;-5809105729547 -51 7339209;-\
    2152288097425 -50 7339207;-6935030723113 -51 7339145;-4097708515487 -51 7339143;1065268886\
    633 -51 7339081;-148997075863 -50 7339080;1963892031159 -51 7339079;2017824127825 -48 7339\
    049;-17724469941161 -51 7339047;3479559210161 -51 7339017;98678664653 -50 7339015;23676571\
    585961 -51 7337259;-4359183023197 -51 7337257;-21895198298611 -51 7337196;1951872763645 -5\
    0 7337195;12409518987995 -50 7337193;-4212658236751 -51 7337192;2570001104579 -51 7337191;\
    1523766629395 -50 7337161;2475080371527 -49 7337159;-7648717959383 -51 7337097;-3280269960\
    649 -50 7337095;-1884699396083 -51 7337033;-24774653549501 -51 7337032;-13563260836973 -5\
    0 7337031;1201862185201 -51 7336969;-1220576906585 -50 7336967;2212431169013 -49 7273771;1\
    6437989029195 -51 7273769;448154445951 -48 7273708;-22909909459067 -51 7273707;98122484940\
    45 -51 7273705;-2431010202187 -50 7273704;1189103416023 -50 7273703;6055534683617 -51 7273\
    609;12055978304455 -51 7273607;-15209658314695 -51 7273545;-859407854075 -49 7273544;-1752\
    9545770815 -50 7273543;3393462514735 -50 7273513;147721927739 -51 7273511;-11256803598787 \
    -51 7273481;1351927227253 -49 7273479;-45200317519571 -51 7271723;49014122973 -46 7271721;\
    -4831233906493 -51 7271660;4078882669125 -50 7271659;6942274100127 -48 7271657;26596953643\
    01 -50 7271656;3268099796343 -49 7271655;-2406257869279 -50 7271561;-6915556870689 -51 727\
    1559;-21081159671717 -50 7271497;5943513300303 -50 7271496;-2539258060289 -48 7271495;-222\
    0951270199 -51 7271433;-249582641991 -49 7271431;10770613108229 -51 4062473;5907897050955 \
    -51 4062472;4301543318927 -51 4062408;-558298211963 -50 4062313;11123515570101 -50 4062312\
    \x3b1614692788241 -51 4062248;-273556581007 -47 4062216;-1583003784297 -50 3996937;5136162\
    2472377 -52 3996936;16504156063 -43 3996777;-24698106142943 -51 3996776;-10209581979171 -5\
    1 3996712;1498242012175 -49 3144971;-250880764773 -45 3144969;7476055058153 -51 3144968;14\
    52034704915 -49 3144907;1302620380715 -48 3144904;11332978620383 -51 3144903;114390408826\
    3 -49 3144902;-3793395128407 -49 3144809;-7641630853145 -51 3144808;5234975010199 -51 3144\
    806;2167498250027 -51 3144744;3643646825413 -51 3144743;-8852989680251 -50 3144742;-148006\
    3050725 -49 3144712;8408056366539 -50 3144710;30284421314167 -51 3140875;-10774541382819 -\
    50 3140873;100765009879 -48 3140872;-1772947115961 -51 3140840;5969214053789 -50 3140811;9\
    733832478199 -51 3140808;8788565037749 -51 3140807;118554821637 -47 3140806;8767357385139 \
    -51 3140713;-6240216460585 -51 3140712;-5174372390269 -49 3140710;-8233014325985 -49 31406\
    48;1079466003015 -50 3140646;6751046725719 -50 3140616;-3989780531621 -51 3140614;-1470982\
    3519991 -51 3013899;29153904288367 -51 3013897;-13884435127637 -51 3013896;-1072785909783\
    7 -51 3013835;-5979363752855 -51 3013832;3004685055533 -51 3013830;-12450851628081 -50 301\
    3737;-946883657077 -48 3013736;-4486141012221 -49 3013734;3936024323379 -50 3013704;148498\
    63966465 -51 3013702;-33603578783 -46 3013672;-2316559310635 -49 3013670;12016195067599 -5\
    1 3013640;4150717198067 -51 3013638;652058986305 -46 3009803;-4749159045771 -49 3009801;27\
    406974253907 -51 3009800;5659564732973 -50 3009739;-10933797324557 -51 3009736;69719793217\
    05 -51 3009734;29451205501625 -51 3009641;-28994436604239 -51 3009640;27677388049455 -51 3\
    009638;15770142757909 -51 3009576;-10836297718975 -51 3009574;3002594020279 -51 3009544;40\
    8965405859 -49 3009542;3768039106789 -49 1047751;5907897050955 -51 1047750;498096364315 -5\
    1 1047591;11123515570101 -50 1047590;-273556581007 -47 1047558;-1583003784297 -50 523463;5\
    1361622472377 -52 523462;-10209581979171 -51 523398;16504156063 -43 523303;-2469810614294\
    3 -51 523302;1435560368735 -50 27022145720713216;9374169673343 -51 27022145720680512;18014\
    46313153 -50 27022145720680456;5860258777931 -51 27022145718583808;1137100064517 -50 27022\
    145718583304;-1184148346487 -49 27022145452277760;-1248001500205 -51 27022145452245504;-79\
    23014988537 -51 27022145452245056;2928580704701 -50 27022145452245000;1641955321269 -49 27\
    022145450180608;4007959765833 -50 27022145450148352;-7438523155211 -50 27022145450147848;-\
    1180856806983 -50 27022145383039488;-9111783488063 -51 27022145383038984"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 25 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ)
    orbit (25 : Fin 339) 25 314 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (25 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (25 : Fin 339) 25 64 250 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (25 : Fin
      339) 89 64 186 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (25 : Fin
      339) 153 64 122 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (25 : Fin
      339) 217 64 58 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 25 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 25 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows025Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows026Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 26 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "28300659421771 -52 956;1002677502\
    1711 -51 957;-319330468837 -47 958;-3310983430047 -50 959;-7486705080055 -50 473;503414768158\
    5 -50 672;3251016025079 -50 471;-3424159393163 -50 670;-2254474697765 -51 473;-782758563813 -5\
    1 672;12317195095461 -51 865;4968427749693 -51 964;6216098999255 -51 969;412386163993 -51 968;\
    4421827000781 -50 969;-6357850054695 -51 970;-559405339951 -51 966;219496384101 -51 965;156257\
    1511345 -49 966;-1506312553303 -49 967;1414892380651 -49 1004;4180775216145 -51 1005;999989969\
    897 -50 1014;-10688775427623 -51 1015;-887829191209 -50 1012;1807232359607 -50 1013;3286441155\
    781 -50 1016;12264784804655 -51 1017;-7739015434347 -51 1008;527208583209 -47 1009;16747661096\
    23 -50 1006;-6996480869293 -51 1007;291860198179 -51 1010;609187317789 -50 1011;-1628432619033\
    5 -51 1018;-767161129477 -49 1028;-7624329733127 -51 1033;-6786983371035 -50 1032;-12471288747\
    57 -51 1034;5354198299287 -51 1035;4955926159423 -50 1030;-139326822993 -46 1029;-541228015533\
    3 -51 1031;-18899212989851 -51 1036;4801987949917 -51 1019;6478043524405 -51 1025;400305937618\
    9 -50 1024;-7557422137089 -51 1026;-296035605369 -47 1021;1651839991407 -51 1020;239853194655\
    1 -51 1022;-4830210583271 -51 1023;2836865625615 -51 1027;-2457688982429 -51 1037;37264873871 \
    -51 1043;7116604585663 -51 1042;7569981196449 -51 1044;3833126931889 -51 1045;-6794384891943 -\
    51 1039;-6355098798309 -51 1038;845493289 -51 1040;-5988369249147 -51 1041;832443195907 -51 10\
    46;-1735526244677 -51 971"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (26 : Fin 339) 26 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (26 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (26 : Fin 339)) 4503599627370496 true 26 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "9432907957939 -51 972;-118699\
    3973931 -50 979;706264599797 -49 980;-703816644203 -51 977;9422511979017 -51 978;-34866823\
    7087 -46 979;-3890659977029 -50 980;9704585772829 -50 975;-878639590223 -48 976;-384354623\
    2727 -49 973;-1199358853105 -51 974;-5878480381 -44 975;4652095215645 -51 976;-14619107291\
    269 -51 981;-4241210516975 -51 989;11150696312845 -51 993;-4342982192279 -51 992;159911630\
    503 -48 993;5077894592291 -51 994;10999843363927 -51 991;-1161201938095 -50 990;1832055792\
    89 -47 991;310365221015 -49 995;-2090593817679 -50 982;-676433543621 -49 987;1687058759781\
    3 -51 986;-290086226577 -50 987;5620822337679 -50 984;7108188286361 -50 983;-611011173888\
    5 -51 984;-287182894051 -49 985;-13574498108451 -51 988;8784816584281 -51 996;495206789294\
    3 -51 1001;327776391511 -49 1000;3371245208431 -51 1001;-581091322125 -49 1002;-1657418947\
    449 -49 998;6981811614297 -51 997;-3637125332195 -51 998;-6261956651903 -51 999;-188733906\
    91003 -51 1003;-7947319659321 -51 1047;245097211695 -51 1052;3766734578741 -50 1051;-10741\
    6370433 -46 1053;2727794450875 -50 1049;6560403806403 -51 1048;-2842103467871 -50 1050;277\
    5605784937 -50 1055;-5015187078729 -51 1054;2542947437791 -50 1066;-1290566156311 -49 1071\
    \x3b1637652965703 -51 1070;-595378523967 -49 1072;-5886760995697 -51 1073;5061369988765 -5\
    1 1068;-4894744386033 -51 1067;1524915784389 -50 1069;10214839791057 -51 1075;595812521896\
    9 -51 1074;971087478461 -49 1056;-485416568847 -51 1062;189175855945 -48 1061"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (26 : Fin 339) 90 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (26 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (26 : Fin 339)) 4503599627370496 true 90 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-17004238789051 -51 1063;2623\
    74233465 -51 1058;949516869181 -51 1057;-1544486786767 -50 1059;4651869175537 -51 1060;-66\
    5119940675 -50 1065;-8147524903737 -50 1064;714023920355 -48 1076;-104953451549 -51 1082;-\
    869140734811 -51 1081;1616477633089 -51 1083;1707848374963 -49 1084;5691335345047 -50 1078\
    \x3b1042581320527 -50 1077;4889478573649 -50 1079;-932659161219 -51 1080;2930048489137 -5\
    1 1086;-4777098090941 -51 1085;-948219054003 -51 1004;2533904748529 -51 1005;79154002893 -\
    48 1016;923442937571 -50 1017;-11012824675195 -51 1012;6614207784609 -51 1013;-57384378984\
    77 -51 1014;-1923905944055 -49 1015;-2111049789849 -51 1010;676442055723 -48 1011;14752074\
    93 -41 1006;-7957844628133 -50 1007;-1798401113339 -50 1008;-5006408389679 -50 1009;369382\
    0730009 -51 1018;4366172717343 -51 1028;231107936423 -49 1034;3818748039271 -51 1032;-5851\
    42244959 -50 1033;-2470961274301 -51 1035;-6796072218969 -51 1031;-405561695299 -50 1029;-\
    12935698746085 -51 1030;86228773911 -51 1036;-10395731741379 -51 1019;884543215059 -49 102\
    6;4860830942491 -50 1024;-12277160460711 -51 1025;1870431027795 -51 1022;-7375500246679 -5\
    1 1020;-3370157897591 -51 1021;-1495358237213 -51 1023;-408564706321 -51 1027;129549980823\
    9 -50 1037;-8963298118567 -51 1044;5830298051337 -51 1042;-5658214084099 -50 1043;-7895132\
    148275 -51 1045;-3651082329275 -51 1040;1491440492785 -50 1038;-2402909151899 -49 1039;466\
    5300175805 -51 1041;-1602907044687 -51 1046;-134670589697 -49 1087;7083516360895 -51 1091;\
    -118268670373 -50 1090"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (26 : Fin 339) 154 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (26 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (26 : Fin 339)) 4503599627370496 true 154 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "3817834423779 -51 1091;-236271140\
    6739 -49 1089;-956135525031 -48 1088;-3901288858031 -49 1089;1132240240887 -50 1092;1498476014\
    775 -51 1092;-5956285777357 -50 1100;-1984664203773 -49 1104;-6435350818939 -51 1103;170277068\
    287 -51 1104;-788691496615 -51 1105;2217661539537 -50 1102;4050523971701 -51 1101;-46983416744\
    45 -50 1102;1927071008703 -50 1106;-2229449140583 -49 1106;-4048588287145 -50 1093;63127911275\
    7 -50 1098;-442744710445 -46 1097;-1246854314375 -50 1098;12709634864773 -51 1095;-57626960549\
    5 -51 1094;-7045775848681 -51 1095;-822287686095 -51 1096;-311936116335 -46 1099;484764626163\
    1 -51 1099;-3951726017613 -51 1107;8846518317155 -51 1112;3153148978203 -49 1111;-22189641839\
    7 -51 1112;3891436402357 -51 1113;-621252631721 -47 1109;-1085519072085 -50 1108;-398738956971\
    3 -50 1109;-291795671561 -48 1110;1088024857883 -49 1114;3735420814823 -50 1114;5344721400659 \
    -51 1047;4623001917821 -51 1053;4241516100557 -51 1051;-2660528979305 -50 1052;195919455251 -4\
    9 1050;-4742563316201 -51 1048;2700413130499 -51 1049;-44329829825 -47 1054;1232605075875 -50 \
    1055;-3645213467339 -51 1066;4435033188335 -51 1072;-14802522929905 -51 1070;-4074987604119 -5\
    1 1071;209482262569 -51 1073;3183143195911 -50 1069;-4875793651 -46 1067;-788397616167 -50 106\
    8;33435871781 -47 1074;737434456729 -49 1075;5607950546399 -51 1056;8780504989691 -51 1063;263\
    913014487 -51 1061;-180549124375 -47 1062;11117703199 -46 1059;-297333103681 -48 1057;14988682\
    40197 -51 1058;-957684880081 -51 1060"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (26 : Fin 339) 218 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (26 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (26 : Fin 339)) 4503599627370496 true 218 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "7205521370429 -51 1064;-614193835\
    9675 -50 1065;4676243238191 -50 1076;-1524319776959 -51 1083;3779824278103 -49 1081;4439343295\
    209 -51 1082;-6473619159551 -51 1084;2579301641721 -50 1079;-6461713844899 -51 1077;7087243647\
    345 -50 1078;3596130521593 -51 1080;-1819834259423 -51 1085;-8194881294941 -51 1086;-590287545\
    203 -49 1115;-4539638355939 -51 1119;-3986690613493 -51 1118;1229160646287 -51 1119;4304277211\
    677 -50 1117;-4939757181007 -51 1116;5960124620039 -51 1117;635330983199 -48 1121;-22762972726\
    33 -49 1120;4439893226193 -50 1121;-14443184676735 -51 1130;-5101170032561 -51 1134;5918747010\
    95 -50 1133;1241151614413 -50 1134;-3449010806557 -51 1135;3458842193337 -51 1132;186568047753\
    9 -49 1131;3633045624405 -50 1132;-13496848030869 -51 1137;5630879838425 -51 1136;-29535320739\
    19 -50 1137;-229536273307 -48 1122;-6306289066973 -51 1127;-6591290588325 -51 1126;-1692233624\
    073 -51 1127;3107714970655 -51 1124;-565448724539 -51 1123;-3430985072747 -50 1124;-4442197508\
    349 -50 1125;2731233710813 -49 1129;15434320806401 -51 1128;11655772174951 -51 1129;-343881202\
    1427 -51 1138;-4391815353915 -51 1143;-2428193635127 -51 1142;756980022717 -51 1143;1478503435\
    7307 -51 1144;2223091178629 -49 1140;-17220692072525 -51 1139;-631692628529 -50 1140;276988675\
    8127 -51 1141;-741913588243 -49 1146;-463726449019 -48 1145;-1702127760667 -50 1146"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (26 : Fin 339) 282 57 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (26 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (26 : Fin 339)) 4503599627370496 true 282 57 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-3185954937153 -50 1146;-\
    463726449019 -48 1145;14785034357307 -51 1144;-1817417665599 -50 1143;-2428193635127 -51 1\
    142;2769886758127 -51 1141;3814489728729 -50 1140;-17220692072525 -51 1139;-3438812021427 \
    -51 1138;-19403912178707 -51 1137;5630879838425 -51 1136;-3449010806557 -51 1135;-26188668\
    03735 -51 1134;591874701095 -50 1133;10724933442147 -51 1132;1865680477539 -49 1131;-14443\
    184676735 -51 1130;22580707018203 -51 1129;15434320806401 -51 1128;-3999261345523 -50 1127\
    \x3b-6591290588325 -51 1126;-4442197508349 -50 1125;-3754255174839 -51 1124;-565448724539 \
    -51 1123;-229536273307 -48 1122;6981217158989 -50 1121;-2276297272633 -49 1120;-8276194274\
    13 -49 1119;-3986690613493 -51 1118;14568679043393 -51 1117;-4939757181007 -51 1116;-59028\
    7545203 -49 1115;5911470530589 -50 1114;3891436402357 -51 1113;4312310949379 -50 1112;3153\
    148978203 -49 1111;-291795671561 -48 1110;-8957410623481 -50 1109;-1085519072085 -50 1108;\
    -3951726017613 -51 1107;-2531827272463 -50 1106;-788691496615 -51 1105;-7768379746805 -51 \
    1104;-6435350818939 -51 1103;-620170033727 -48 1102;4050523971701 -51 1101;-5956285777357 \
    -50 1100;-5134309461089 -51 1099;-307787600809 -49 1098;-442744710445 -46 1097;-8222876860\
    95 -51 1096;1415964754023 -49 1095;-576269605495 -51 1094;-4048588287145 -50 1093;37629564\
    96549 -51 1092;5450675392337 -50 1091;-118268670373 -50 1090;-3132000132385 -48 1089;-9561\
    35525031 -48 1088;-134670589697 -49 1087;-1316208201451 -49 1086;-1649233087591 -49 1085;3\
    57774340301 -51 1084;46078928065 -50 1083;1083597460915 -49 1082;14250156377601 -51 1081;1\
    331735680187 -50 1080;3734390107685 -49 1079;1597322374049 -47 1078;-4376551203845 -51 107\
    7;7532338919611 -50 1076;13164577617973 -51 1075;6493099167465 -51 1074;-709659841641 -48 \
    1073;2053519092467 -51 1072;-9237252229363 -51 1071;-6582434982101 -50 1070;1177014745075 \
    -48 1069;3484574756431 -51 1068;-5050769782865 -51 1067;1440681408243 -51 1066;-3403529150\
    175 -49 1065;-9089528437045 -51 1064;-128495840615 -45 1063;-3374202558847 -51 1062;177731\
    9862047 -51 1061;115443259233 -46 1060;-1366603535583 -50 1059;880621236831 -50 1058;-1429\
    147960267 -51 1057;9492300460243 -51 1056;1002052715203 -48 1055;-5724464355929 -51 1054;1\
    185678063965 -51 1053;-5075960746915 -51 1052;11774985258039 -51 1051;-2450264557369 -50 1\
    050;8156002032249 -51 1049;908920245101 -50 1048;-1301299129331 -50 1047;-192615962195 -4\
    9 1046;-2031002608193 -50 1045;-696658461059 -50 1044;-11279163294327 -51 1043;16183628296\
    25 -48 1042;-661534536671 -50 1041;-1825118417993 -50 1040;-16406021499539 -51 1039;-33722\
    17812739 -51 1038;133310634049 -51 1037;-4703246053985 -49 1036;1441618512493 -50 1035;-32\
    2697129065 -51 1034;-8794614223045 -51 1033;-9755218702799 -51 1032;-6104176187151 -50 103\
    1;-3023846427239 -51 1030;-2634790863187 -50 1029;1297528199435 -51 1028;1214150459647 -5\
    0 1027;-4019249276853 -51 1026;-2899558468153 -50 1025;1107986289835 -47 1024;-15813922051\
    21 -49 1023;2134481487173 -50 1022;-8106727583495 -51 1021;-715457531909 -48 1020;-2796871\
    895731 -50 1019;-6295252730163 -50 1018;14111670679797 -51 1017;3603057167353 -50 1016;-18\
    384399203843 -51 1015;-3738457958683 -51 1014;10228672503823 -51 1013;-12788483057613 -51 \
    1012;3314955540681 -50 1011;-909594795835 -50 1010;-788739724007 -50 1009;-11335817661025 \
    -51 1008;-22912170125559 -51 1007;2430072346039 -50 1006;3357339982337 -50 1005;4711350468\
    601 -51 1004;-18873390691003 -51 1003;-581091322125 -49 1002;4161656550687 -50 1001;327776\
    391511 -49 1000;-6261956651903 -51 999;-10266801121991 -51 998;6981811614297 -51 997;87848\
    16584281 -51 996;310365221015 -49 995;5077894592291 -51 994;12429989356869 -51 993;-434298\
    2192279 -51 992;13931132632551 -51 991;-1161201938095 -50 990;-4241210516975 -51 989;-1357\
    4498108451 -51 988;-1642953313819 -50 987;16870587597813 -51 986;-287182894051 -49 985;513\
    1532936473 -51 984;7108188286361 -50 983;-2090593817679 -50 982;-14619107291269 -51 981;-2\
    478130777435 -50 980;-6765685767323 -50 979;9422511979017 -51 978;-703816644203 -51 977;-2\
    377021506139 -51 976;9328363028445 -50 975;-1199358853105 -51 974;-3843546232727 -49 973;9\
    432907957939 -51 972;-1735526244677 -51 971;-6357850054695 -51 970;15059753000817 -51 969;\
    412386163993 -51 968;-1506312553303 -49 967;5690880705429 -51 966;219496384101 -51 965;496\
    8427749693 -51 964;-3310983430047 -50 959;-319330468837 -47 958;10026775021711 -51 957;283\
    00659421771 -52 956;12317195095461 -51 865;9285536799357 -51 672;-3424159393163 -50 670;-1\
    7227884857875 -51 473;3251016025079 -50 471"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "3814489728729 -50 27030391858663424;-\
    3185954937153 -50 27030391858659840;-17220692072525 -51 27030391856566272;-463726449019 -4\
    8 27030391856562688;-1817417665599 -50 27030391850271232;-2428193635127 -51 27030391848174\
    080;2769886758127 -51 27030391728640000;-3438812021427 -51 27030391713959936;1478503435730\
    7 -51 27030391713956352;22580707018203 -51 27030323413942272;15434320806401 -51 2703032341\
    1845120;-3999261345523 -50 27030323407650816;-6591290588325 -51 27030323405553664;-3754255\
    174839 -51 27030323139215360;10724933442147 -51 27030323139186688;-19403912178707 -51 2703\
    0323139183104;-565448724539 -51 27030323137118208;1865680477539 -49 27030323137089536;5630\
    879838425 -51 27030323137085952;-2618866803735 -51 27030323130794496;591874701095 -50 2703\
    0323128697344;-4442197508349 -50 27030323009191936;-229536273307 -48 27030323002900480;-14\
    443184676735 -51 27030322994483200;-3449010806557 -51 27030322994479616;6981217158989 -50 \
    27030318850510848;-2276297272633 -49 27030318848413696;14568679043393 -51 2703031884421939\
    2;-4939757181007 -51 27030318842122240;-827619427413 -49 27030318835830784;-3986690613493 \
    -51 27030318833733632;-590287545203 -49 27030318699515904;5911470530589 -50 27025993950564\
    352;-1085519072085 -50 27025993948467200;3153148978203 -49 27025993940078592;-131620820145\
    1 -49 27025993818443776;-1649233087591 -49 27025993816346624;-8957410623481 -50 2702599381\
    4278144;3734390107685 -49 27025993814249472;1597322374049 -47 27025993812152320;-437655120\
    3845 -51 27025993810055168;1089597469361 -48 27025993805860864;1083597460915 -49 270259938\
    03763712;14250156377601 -51 27025993801666560;-291795671561 -48 27025993747169280;13317356\
    80187 -50 27025993742974976;3891436402357 -51 27025993738752000;357774340301 -51 270259937\
    34557696;-3951726017613 -51 27025993671643136;7532338919611 -50 27025993667448832;-5134309\
    461089 -51 27025925499551744;-442744710445 -46 27025925497454592;-3403529150175 -49 270259\
    25367431168;-9089528437045 -51 27025925365334016;-2363721050649 -49 27025925363236864;-337\
    4202558847 -51 27025925361139712;1777319862047 -51 27025925359042560;-2531827272463 -50 27\
    025925231087616;-576269605495 -51 27025925229019136;4050523971701 -51 27025925228990464;-1\
    366603535583 -50 27025925224824832;-620170033727 -48 27025925224796160;-6435350818939 -51 \
    27025925220601856;13164577617973 -51 27025925098967040;6493099167465 -51 27025925096869888\
    \x3b1415964754023 -49 27025925094801408;1177014745075 -48 27025925094772736;880621236831 -\
    50 27025925092704256;3484574756431 -51 27025925092675584;-1429147960267 -51 27025925090607\
    104;-5050769782865 -51 27025925090578432;-2857430327169 -50 27025925086384128;-92372522293\
    63 -51 27025925084286976;-6582434982101 -50 27025925082189824;-822287686095 -51 2702592502\
    7692544;115443259233 -46 27025925023498240;-788691496615 -51 27025925019275264;-7096598416\
    41 -48 27025925015080960;-4048588287145 -50 27025924960583680;9492300460243 -51 2702592495\
    6389376;-5956285777357 -50 27025924952166400;1440681408243 -51 27025924947972096;376295649\
    6549 -51 27025920936120320;-956135525031 -48 27025920934023168;-118268670373 -50 270259209\
    25634560;1002052715203 -48 27025920803999744;-5724464355929 -51 27025920801902592;-3132000\
    132385 -48 27025920799834112;-2450264557369 -50 27025920799805440;8156002032249 -51 270259\
    20797708288;908920245101 -50 27025920795611136;12087028848639 -51 27025920791416832;-50759\
    60746915 -51 27025920789319680;11774985258039 -51 27025920787222528;-134670589697 -49 2702\
    5920657199104;-1301299129331 -50 27025920653004800;-192615962195 -49 27023794860199936;-18\
    25118417993 -50 27023794858102784;-3372217812739 -51 27023794856005632;-696658461059 -50 2\
    7023794849714176;1618362829625 -48 27023794847617024;-18873390691003 -51 27023794725982208\
    \x3b-17729090572881 -51 27023794721816576;-10266801121991 -51 27023794721787904;-626195665\
    1903 -51 27023794719690752;6981811614297 -51 27023794717593600;-7017855409339 -51 27023794\
    713399296;-581091322125 -49 27023794711302144;327776391511 -49 27023794709204992;133310634\
    049 -51 27023794646290432;8784816584281 -51 27023794642096128;1214150459647 -50 2702365768\
    9710592;-4019249276853 -51 27023657687613440;1107986289835 -47 27023657685516288;-13574498\
    108451 -51 27023657555492864;-1135627945493 -48 27023657551298560;16870587597813 -51 27023\
    657547104256;-4703246053985 -49 27023657421246464;2134481487173 -50 27023657419177984;-610\
    4176187151 -50 27023657419149312;-715457531909 -48 27023657417080832;-2634790863187 -50 27\
    023657417052160;5131532936473 -51 27023657412886528;-3023846427239 -51 27023657412857856;-\
    322697129065 -51 27023657410760704;-9755218702799 -51 27023657408663552;-1581392205121 -4\
    9 27023657349971968;-287182894051 -49 27023657345777664;1441618512493 -50 2702365734155468\
    8;310365221015 -49 27023657287028736;-8106727583495 -51 27023657282863104;13931132632551 -\
    51 27023657282834432;7108188286361 -50 27023657278668800;-1161201938095 -50 27023657278640\
    128;28401368233 -44 27023657274445824;5077894592291 -51 27023657272348672;-4342982192279 -\
    51 27023657270251520;-2796871895731 -50 27023657215754240;-2090593817679 -50 2702365721155\
    9936;1297528199435 -51 27023657207336960;-4241210516975 -51 27023657203142656;-62952527301\
    63 -50 27023648831311872;3314955540681 -50 27023648829214720;-22912170125559 -51 270236488\
    27117568;14111670679797 -51 27023648820826112;10228672503823 -51 27023648818728960;-146191\
    07291269 -51 27023648697094144;-788739724007 -50 27023648692928512;-2377021506139 -51 2702\
    3648692899840;-1199358853105 -51 27023648688705536;-23340660758713 -51 27023648684511232;9\
    422511979017 -51 27023648680316928;3357339982337 -50 27023648617402368;9432907957939 -51 2\
    7023648613208064;-334369507783 -51 27022695208062976;219496384101 -51 27022695205965824;43\
    50951473061 -50 27022695199674368;412386163993 -51 27022695197577216;4968427749693 -51 270\
    22695130468352;-3310983430047 -50 27022145720713216;10026775021711 -51 27022145718616064;1\
    2317195095461 -51 27022145651507200;9285536799357 -51 27022145452277760;-3424159393163 -5\
    0 27022145450180608;-17227884857875 -51 22518270944871424;9328363028445 -50 22518270944870\
    976;-11335817661025 -51 22518270944870920;-909594795835 -50 22518270944870913;325101602507\
    9 -50 22518270942774272;-3843546232727 -49 22518270942773824;2430072346039 -50 22518270942\
    773761;-319330468837 -47 22518270938579968;-17269829493329 -51 22518270938579464;360305716\
    7353 -50 22518270938579457;28300659421771 -52 22518270936482816;-703816644203 -51 22518270\
    936482368;-12788483057613 -51 22518270936482305;-1735526244677 -51 22518270869373504;47113\
    50468601 -51 22518270869373441"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 26 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ)
    orbit (26 : Fin 339) 26 313 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (26 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (26 : Fin 339) 26 64 249 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (26 : Fin
      339) 90 64 185 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (26 : Fin
      339) 154 64 121 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (26 : Fin
      339) 218 64 57 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 26 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 26 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows026Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows027Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 27 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "38973439203585 -52 1147;10037\
    10729697 -49 959;-11236712133555 -51 1148;-10245805412179 -51 474;831194442639 -50 673;924\
    46767007 -46 472;-454707628133 -47 671;2290354293045 -51 474;1556545106539 -49 673;-123139\
    41139869 -51 866;601476506941 -48 1151;3886501890353 -49 1156;1117448905679 -48 1155;-4012\
    11037401 -51 1156;15424901665505 -51 1157;-70539122617 -49 1153;1343971291941 -50 1152;-34\
    2790014471 -51 1153;-16033087481399 -51 1154;611668882573 -49 1191;-1165444294825 -50 1192\
    \x3b13438774230373 -51 1201;-2910475691463 -50 1202;4111888045 -42 1199;303697952025 -47 1\
    200;1619979775683 -49 1203;4523213776505 -49 1204;-758240455143 -47 1195;372942161501 -51 \
    1196;-2010222546731 -48 1193;150546282455 -48 1194;9243351286119 -50 1197;1688669429509 -4\
    9 1198;-5354300869947 -51 1205;-1480610519023 -50 1215;2115381090337 -51 1220;-50643153813\
    65 -51 1219;6301393767563 -51 1221;7166100380213 -51 1222;7310864053991 -51 1217;-10282429\
    28995 -50 1216;3093594405 -41 1218;-415104278263 -51 1223;-4023538917355 -51 1206;22433884\
    03049 -49 1212;1804113797995 -50 1211;716918974631 -49 1213;1050549805909 -47 1208;-143303\
    573787 -47 1207;-65327270423 -45 1209;-1405072955547 -49 1210;5363774677619 -51 1214;42438\
    02081853 -50 1224;1023429288453 -51 1230;4582792919503 -50 1229;-2699976265373 -51 1231;-4\
    46190579547 -48 1232;-13083488945909 -51 1226;-12722162509447 -51 1225;1012062762335 -51 1\
    227;-774689995249 -51 1228;-2130248489511 -49 1233;-36474427389 -48 1158;-1627935709349 -5\
    1 1159"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (27 : Fin 339) 27 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (27 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (27 : Fin 339)) 4503599627370496 true 27 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-1863128233269 -50 1166;353115755\
    0435 -50 1167;-3004189325055 -50 1164;1422499525981 -51 1165;-13522533595993 -51 1166;28283611\
    70173 -51 1167;2154173360837 -49 1162;-6789563448323 -51 1163;622148789827 -51 1160;-378633274\
    257 -51 1161;-10085515010709 -51 1162;-8334019886143 -51 1163;212587624325 -48 1168;-185507627\
    2045 -50 1176;9864867842201 -51 1180;3152477032181 -50 1179;-9088764557 -51 1180;754107137022\
    1 -51 1181;-6018271875447 -51 1178;-4251338118489 -51 1177;102817739835 -49 1178;1492125684729\
    9 -51 1182;-169679138903 -49 1169;10899037645763 -51 1174;7494288058137 -51 1173;-62298093491\
    3 -49 1174;-5867480752399 -51 1171;3640688169231 -50 1170;8522245217841 -51 1171;-601727478194\
    3 -50 1172;-7999942144821 -50 1175;-137056222699 -51 1183;-8002490035541 -51 1188;-93809486881\
    3 -50 1187;8507653554315 -51 1188;-3384812642753 -51 1189;-6948768018811 -51 1185;-31499545851\
    1 -49 1184;404586841425 -48 1185;-2979142184299 -51 1186;-3248226845623 -51 1190;-68105068433\
    1 -51 1234;-1333253792923 -49 1239;3640424750785 -50 1238;4453649166405 -51 1240;-103949062254\
    81 -51 1236;-490131270141 -48 1235;-1323255309549 -49 1237;6697211266349 -51 1242;-58356028031\
    99 -50 1241;5376611265293 -51 1253;2232043991667 -50 1258;-5902532858611 -50 1257;369157529217\
    3 -51 1259;-9192999447101 -51 1260;451526631083 -48 1255;9588036529839 -51 1254;3168272989525 \
    -50 1256;1235311725927 -48 1262;1403885054529 -50 1261;175710993403 -48 1243;-4258130202769 -5\
    1 1249;839601607331 -49 1248;-9952241545159 -50 1250"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (27 : Fin 339) 91 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (27 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (27 : Fin 339)) 4503599627370496 true 91 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-17588499476501 -51 1245;10408274\
    21155 -50 1244;5207182278273 -50 1246;1364280490117 -51 1247;162427158565 -48 1252;-3740588426\
    99 -49 1251;4589430290117 -51 1263;110552334165 -47 1269;5824581789563 -51 1268;117967891637 -\
    51 1270;-985242372645 -50 1271;5825097352043 -51 1265;-2004575991265 -51 1264;2934804504183 -5\
    1 1266;-4311856179775 -51 1267;-1432210148811 -49 1273;-1174544335779 -51 1272;-960888345921 -\
    49 1191;4723020195473 -51 1192;-1271468030897 -49 1203;10550063984525 -51 1204;-3709354121285 \
    -49 1199;2578209952943 -50 1200;1522668513551 -50 1201;1224349274911 -50 1202;3146856200113 -5\
    0 1197;1539927385903 -51 1198;-4090735889341 -50 1193;-13589248531443 -51 1194;5118064247153 -\
    49 1195;-7622822123309 -51 1196;-1264503661397 -51 1205;-606652088113 -49 1215;-208938750543 -\
    51 1221;-213358252061 -50 1219;-322882551441 -47 1220;-434986028529 -49 1222;2514109804513 -5\
    0 1218;-476790391233 -51 1216;-3798548488941 -50 1217;6519020478997 -51 1223;-1845979899441 -4\
    9 1206;4084033095945 -49 1213;954603734997 -50 1211;3431966648419 -51 1212;2532623491683 -49 1\
    209;-6597433527679 -51 1207;-13082270640001 -51 1208;-1046765153053 -49 1210;1328844379627 -4\
    9 1214;-6701888901123 -50 1224;6899707333 -43 1231;5092482868257 -51 1229;-1236464286079 -50 1\
    230;9127681140109 -51 1232;851870399497 -49 1227;1501164817907 -51 1225;-3118222035367 -51 122\
    6;-9047479498901 -51 1228;-1186732956731 -50 1233;7942744891185 -50 1274;4371005451677 -49 127\
    8;-4032619716937 -51 1277;4420523029391 -50 1278"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (27 : Fin 339) 155 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (27 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (27 : Fin 339)) 4503599627370496 true 155 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-1523050625901 -48 1276;-30162884\
    04371 -49 1275;-2083251901031 -49 1276;-16205994273349 -51 1279;-7144975991293 -50 1279;-10587\
    63310413 -49 1287;-674349711831 -48 1291;427878649995 -51 1290;1138202419089 -51 1291;-9598528\
    099821 -51 1292;-118250066861 -47 1289;2586637931983 -51 1288;-707864913997 -50 1289;444968477\
    3729 -50 1293;-105659422427 -46 1293;-3494538589947 -50 1280;8258928038831 -50 1285;-133492295\
    79703 -51 1284;915922150039 -50 1285;1460334179895 -50 1282;-2053274664585 -50 1281;-662096512\
    8819 -51 1282;1362980295331 -51 1283;-2276521187313 -49 1286;-6660916168767 -51 1286;-59635271\
    5649 -47 1294;-1113938297011 -50 1299;-5502765565215 -50 1298;87660661101 -48 1299;-1440357537\
    327 -51 1300;716794327991 -49 1296;-6850596647085 -51 1295;-6482295512801 -50 1296;-1116107276\
    085 -51 1297;-604775180905 -51 1301;-3454231374047 -49 1301;2158361270599 -49 1234;30054196019\
    3 -49 1240;-4222831657969 -51 1238;3444961402413 -51 1239;-594535677865 -50 1237;-107043510428\
    29 -51 1235;-9362514835239 -51 1236;-11931444406645 -51 1241;-698511146167 -47 1242;-287824979\
    6555 -51 1253;-5294505332479 -51 1259;-22089315096929 -51 1257;1509826498611 -49 1258;57920011\
    24367 -51 1260;-2587287649519 -51 1256;-5172830707475 -50 1254;2199239876435 -51 1255;29667294\
    08507 -50 1261;845506218833 -50 1262;9085619509629 -51 1243;5019494866595 -51 1250;27684223737\
    31 -50 1248;-3444194846705 -51 1249;-1766033306367 -50 1246;-2840614441739 -51 1244;-256746953\
    2903 -49 1245;3623380712733 -51 1247;-6999398700029 -51 1251"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (27 : Fin 339) 219 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (27 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (27 : Fin 339)) 4503599627370496 true 219 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-11773983333469 -51 1252;-4433970\
    14061 -48 1263;10140488644731 -51 1270;6950518365793 -51 1268;-6678818023197 -51 1269;-4510783\
    932043 -51 1271;964503514995 -48 1266;-8676488333019 -51 1264;6829578068269 -51 1265;322828831\
    0003 -51 1267;-7871442388367 -51 1272;-2679573859983 -50 1273;-4742138700545 -50 1302;40005540\
    64177 -50 1306;-7909689040457 -51 1305;4612487357751 -51 1306;15069711368157 -51 1304;-8143332\
    781781 -51 1303;6837822611289 -51 1304;5801699213641 -51 1308;-4121267051795 -50 1307;17801190\
    538261 -51 1308;-1400548520835 -49 1317;-2707448385255 -51 1321;-9722074769 -50 1320;140140005\
    5171 -50 1321;-1989319924949 -51 1322;10918123145029 -51 1319;153728634027 -47 1318;5226843214\
    83 -47 1319;-5929500484185 -51 1324;-2844468634383 -51 1323;1646737208969 -49 1324;-3588684709\
    201 -51 1309;-1152158616037 -49 1314;-4057124639 -48 1313;-3004170122311 -48 1314;419865871147\
    3 -50 1311;802892268751 -48 1310;286400204235 -49 1311;-7426614461171 -51 1312;611436217515 -5\
    1 1316;384527288923 -51 1315;6911827291201 -50 1316;6815904992519 -50 1325;-12026672223885 -5\
    1 1330;-13119914845539 -51 1329;-4361040998541 -51 1330;743361960607 -49 1331;-580786792513 -4\
    9 1327;-341301840213 -47 1326;428715798127 -51 1327;13749782061305 -51 1328;-735913222759 -51 \
    1333;-9039612799951 -51 1332;1121683690567 -48 1333"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (27 : Fin 339) 283 56 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (27 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (27 : Fin 339)) 4503599627370496 true 283 56 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "8237556301777 -51 1333;-9\
    039612799951 -51 1332;743361960607 -49 1331;-8193856611213 -50 1330;-13119914845539 -51 13\
    29;13749782061305 -51 1328;-1894431371925 -51 1327;-341301840213 -47 1326;6815904992519 -5\
    0 1325;657448351691 -51 1324;-2844468634383 -51 1323;-1989319924949 -51 1322;95351725087 -\
    51 1321;-9722074769 -50 1320;19281072288757 -51 1319;153728634027 -47 1318;-1400548520835 \
    -49 1317;14435090799917 -51 1316;384527288923 -51 1315;-7160498860659 -49 1314;-405712463\
    9 -48 1313;-7426614461171 -51 1312;4771459119943 -50 1311;802892268751 -48 1310;-358868470\
    9201 -51 1309;11801444875951 -50 1308;-4121267051795 -50 1307;12613595486105 -51 1306;-790\
    9689040457 -51 1305;10953766989723 -50 1304;-8143332781781 -51 1303;-4742138700545 -50 130\
    2;-14421700677093 -51 1301;-1440357537327 -51 1300;-763295652607 -50 1299;-5502765565215 -\
    50 1298;-1116107276085 -51 1297;-5048706856819 -50 1296;-6850596647085 -51 1295;-596352715\
    649 -47 1294;2759134014897 -50 1293;-9598528099821 -51 1292;-4256595275559 -51 1291;427878\
    649995 -51 1290;-1653865448885 -50 1289;2586637931983 -51 1288;-1058763310413 -49 1287;-15\
    767000918019 -51 1286;4587425094435 -49 1285;-13349229579703 -51 1284;1362980295331 -51 12\
    83;-3700296769029 -51 1282;-2053274664585 -50 1281;-3494538589947 -50 1280;-3049594625593\
    5 -51 1279;13162533932745 -50 1278;-4032619716937 -51 1277;-5129353152833 -49 1276;-301628\
    8404371 -49 1275;7942744891185 -50 1274;-5543994157605 -50 1273;-4522993362073 -50 1272;-6\
    481268677333 -51 1271;641153533523 -47 1270;-4909980676557 -51 1269;3193775038839 -49 1268\
    \x3b-270891967443 -49 1267;10650832624143 -51 1266;1581834427539 -48 1265;-2670266081071 -\
    49 1264;1042254177629 -51 1263;5786753122541 -50 1262;1092653615759 -48 1261;-170049916136\
    7 -50 1260;-801465020153 -50 1259;5251696988889 -50 1258;-33894380814151 -51 1257;37492583\
    29531 -51 1256;5811452925099 -51 1255;-757624885111 -51 1254;1249180734369 -50 1253;-10474\
    566064949 -51 1252;-8495634070825 -51 1251;-14884988223723 -51 1250;-3851162524737 -50 124\
    9;4447625588393 -50 1248;2493830601425 -50 1247;1720574485953 -49 1246;-27858377608113 -5\
    1 1245;-758959599429 -51 1244;10491307456853 -51 1243;-4478967072323 -51 1242;-23602650013\
    043 -51 1241;5655817007177 -51 1240;-1888053769279 -51 1239;3058017843601 -51 1238;-324104\
    6296963 -50 1237;-1234838816295 -47 1236;-14625401203957 -51 1235;7952394398065 -51 1234;-\
    5447229935753 -50 1233;5558156503733 -51 1232;-933651188125 -51 1231;-1449499283705 -51 12\
    30;14258068707263 -51 1229;-4911084747075 -50 1228;4419544360323 -51 1227;-4050427745319 -\
    49 1226;-2805249422885 -49 1225;-1229043409635 -49 1224;3051958100367 -50 1223;54261562660\
    97 -51 1222;1523113754255 -49 1221;-3050739732719 -51 1220;-5491031885487 -51 1219;4098030\
    139873 -50 1218;-286232923891 -51 1217;-2533276249223 -51 1216;-2693914695249 -50 1215;106\
    79152196127 -51 1214;300059504411 -45 1213;12405520260615 -51 1212;43104961453 -44 1211;-3\
    06479763575 -46 1210;1487387164915 -49 1209;3726526254543 -51 1208;-8890290708271 -51 1207\
    \x3b-11407458515119 -51 1206;-413675283209 -47 1205;28642919090545 -51 1204;174255872393 -\
    48 1203;-210765802069 -47 1202;16484111257475 -51 1201;5007793569143 -50 1200;-31830324515\
    25 -49 1199;8294605103939 -51 1198;1548775935779 -47 1197;-453117497613 -47 1196;208510242\
    6581 -49 1195;-12384878271803 -51 1194;-12131626076265 -50 1193;2392131605823 -51 1192;-87\
    304865837 -47 1191;-3248226845623 -51 1190;-3384812642753 -51 1189;252581759387 -50 1188;-\
    938094868813 -50 1187;-2979142184299 -51 1186;-3712073287411 -51 1185;-314995458511 -49 11\
    84;-137056222699 -51 1183;14921256847299 -51 1182;7541071370221 -51 1181;2463944769411 -4\
    9 1180;3152477032181 -50 1179;-5607000916107 -51 1178;-4251338118489 -51 1177;-18550762720\
    45 -50 1176;-7999942144821 -50 1175;8407113906111 -51 1174;7494288058137 -51 1173;-6017274\
    781943 -50 1172;1327382232721 -50 1171;3640688169231 -50 1170;-169679138903 -49 1169;21258\
    7624325 -48 1168;9890676271043 -51 1167;-17248790062531 -51 1166;1422499525981 -51 1165;-3\
    004189325055 -50 1164;-7561791667233 -50 1163;-1468821567361 -51 1162;-378633274257 -51 11\
    61;622148789827 -51 1160;-1627935709349 -51 1159;-36474427389 -48 1158;15424901665505 -51 \
    1157;15144796524011 -51 1156;1117448905679 -48 1155;-16033087481399 -51 1154;-62494650493\
    9 -51 1153;1343971291941 -50 1152;601476506941 -48 1151;-11236712133555 -51 1148;389734392\
    03585 -52 1147;1003710729697 -49 959;-12313941139869 -51 866;3944284655717 -50 673;-454707\
    628133 -47 671;-3977725559567 -50 474;92446767007 -46 472"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-8193856611213 -50 16776556;-13119914\
    845539 -51 16776555;1585781232463 -49 16776268;-14500442243359 -51 16776267;8302628913733 \
    -50 16776235;13749782061305 -51 16776203;95351725087 -51 16775532;-9722074769 -50 16775531\
    \x3b311539385007 -45 16775244;-384810489951 -51 16775243;-7591514008289 -51 16775211;-7160\
    498860659 -49 16711020;-4057124639 -48 16711019;14435090799917 -51 16710892;384527288923 -\
    51 16710891;4771459119943 -50 16710732;802892268751 -48 16710731;-3588684709201 -51 167106\
    99;-7426614461171 -51 16710667;12613595486105 -51 16709996;-7909689040457 -51 16709995;118\
    01444875951 -50 16709868;-4121267051795 -50 16709867;10953766989723 -50 16709708;-81433327\
    81781 -51 16709707;-4742138700545 -50 16709675;-5502765565215 -50 16252234;-1442170067709\
    3 -51 16252141;-5543994157605 -50 16252140;-4522993362073 -50 16252139;4365932615577 -50 1\
    6252138;-4909980676557 -51 16252136;3193775038839 -49 16252135;-1440357537327 -51 16252106\
    \x3b-6481268677333 -51 16252103;-6850596647085 -51 16252045;10650832624143 -51 16252043;-5\
    048706856819 -50 16251978;1581834427539 -48 16251976;-2670266081071 -49 16251975;-11161072\
    76085 -51 16251917;-270891967443 -49 16251915;-596352715649 -47 16251914;1042254177629 -5\
    1 16251911;2759134014897 -50 16250187;427878649995 -51 16250186;5786753122541 -50 16250092\
    \x3b1092653615759 -48 16250091;-5859525315865 -51 16250090;5251696988889 -50 16250088;-338\
    94380814151 -51 16250087;-9598528099821 -51 16250058;-1700499161367 -50 16250055;258663793\
    1983 -51 16250026;3749258329531 -51 16250023;-1653865448885 -50 16249930;5811452925099 -5\
    1 16249928;-757624885111 -51 16249927;-1058763310413 -49 16249866;1249180734369 -50 162498\
    63;-13349229579703 -51 16186698;-15767000918019 -51 16186605;-10474566064949 -51 16186604;\
    -8495634070825 -51 16186603;3464712154017 -51 16186602;-3851162524737 -50 16186600;4447625\
    588393 -50 16186599;-2053274664585 -50 16186509;1720574485953 -49 16186507;-3700296769029 \
    -51 16186442;-27858377608113 -51 16186440;-758959599429 -51 16186439;1362980295331 -51 161\
    86381;2493830601425 -50 16186379;-3494538589947 -50 16186378;10491307456853 -51 16186375;-\
    30495946255935 -51 16184651;-4032619716937 -51 16184650;-4478967072323 -51 16184556;-23602\
    650013043 -51 16184555;31980884872667 -51 16184554;-1888053769279 -51 16184552;30580178436\
    01 -51 16184551;-3016288404371 -49 16184490;-3241046296963 -50 16184487;-5129353152833 -4\
    9 16184394;-1234838816295 -47 16184392;-14625401203957 -51 16184391;7942744891185 -50 1618\
    4330;7952394398065 -51 16184327;8237556301777 -51 15727852;-9039612799951 -51 15727851;-81\
    93856611213 -50 15727848;-13119914845539 -51 15727847;743361960607 -49 15727815;-189443137\
    1925 -51 15727688;-341301840213 -47 15727687;13749782061305 -51 15727627;6815904992519 -5\
    0 15727623;657448351691 -51 15725804;-2844468634383 -51 15725803;95351725087 -51 15725800;\
    -9722074769 -50 15725799;-1989319924949 -51 15725767;19281072288757 -51 15725640;153728634\
    027 -47 15725639;-1400548520835 -49 15725575;14435090799917 -51 15662316;384527288923 -51 \
    15662315;-7160498860659 -49 15662312;-4057124639 -48 15662311;4771459119943 -50 15662152;8\
    02892268751 -48 15662151;-7426614461171 -51 15662091;-3588684709201 -51 15662087;118014448\
    75951 -50 15660268;-4121267051795 -50 15660267;12613595486105 -51 15660264;-7909689040457 \
    -51 15660263;10953766989723 -50 15660104;-8143332781781 -51 15660103;-4742138700545 -50 15\
    660039;-5447229935753 -50 8125739;-933651188125 -51 8125738;14258068707263 -51 8125737;-32\
    48226845623 -51 8125675;-944335764931 -51 8125673;-938094868813 -50 8125671;5558156503733 \
    -51 8125641;-3384812642753 -51 8125639;4419544360323 -51 8125578;-2805249422885 -49 812557\
    7;-3712073287411 -51 8125575;-4050427745319 -49 8125513;-314995458511 -49 8125511;-4911084\
    747075 -50 8125481;-2979142184299 -51 8125479;-1229043409635 -49 8125449;-137056222699 -5\
    1 8125447;3051958100367 -50 8123691;1523113754255 -49 8123690;-5491031885487 -51 8123689;1\
    4921256847299 -51 8123627;6805039344925 -51 8123625;3152477032181 -50 8123623;542615626609\
    7 -51 8123593;7541071370221 -51 8123591;4098030139873 -50 8123530;-2533276249223 -51 81235\
    29;-5607000916107 -51 8123527;-286232923891 -51 8123465;-4251338118489 -51 8123463;-269391\
    4695249 -50 8123401;-1855076272045 -50 8123399;10679152196127 -51 8060203;300059504411 -4\
    5 8060202;43104961453 -44 8060201;-7999942144821 -50 8060139;10406317083363 -50 8060137;74\
    94288058137 -51 8060135;1487387164915 -49 8060042;-8890290708271 -51 8060041;132738223272\
    1 -50 8060039;3726526254543 -51 8059977;3640688169231 -50 8059975;-306479763575 -46 805994\
    5;-6017274781943 -50 8059943;-11407458515119 -51 8059913;-169679138903 -49 8059911;-413675\
    283209 -47 8058155;28642919090545 -51 8058154;5007793569143 -50 8058153;212587624325 -48 8\
    058091;6518423437939 -51 8058089;1422499525981 -51 8058087;8294605103939 -51 8057994;-1238\
    4878271803 -51 8057993;-7561791667233 -50 8057991;-453117497613 -47 8057929;-378633274257 \
    -51 8057927;2392131605823 -51 8057865;-1627935709349 -51 8057863;-14421700677093 -51 73393\
    07;-5502765565215 -50 7339305;-5543994157605 -50 7339244;-4522993362073 -50 7339243;436593\
    2615577 -50 7339241;-4909980676557 -51 7339240;3193775038839 -49 7339239;-1440357537327 -5\
    1 7339209;-6481268677333 -51 7339207;-6850596647085 -51 7339145;10650832624143 -51 7339143\
    \x3b-5048706856819 -50 7339081;1581834427539 -48 7339080;-2670266081071 -49 7339079;-11161\
    07276085 -51 7339049;-270891967443 -49 7339047;-596352715649 -47 7339017;1042254177629 -5\
    1 7339015;2759134014897 -50 7337259;427878649995 -51 7337257;5786753122541 -50 7337196;109\
    2653615759 -48 7337195;-5859525315865 -51 7337193;5251696988889 -50 7337192;-3389438081415\
    1 -51 7337191;-9598528099821 -51 7337161;-1700499161367 -50 7337159;2586637931983 -51 7337\
    097;3749258329531 -51 7337095;-1653865448885 -50 7337033;5811452925099 -51 7337032;-757624\
    885111 -51 7337031;-1058763310413 -49 7336969;1249180734369 -50 7336967;-15767000918019 -5\
    1 7273771;-13349229579703 -51 7273769;-10474566064949 -51 7273708;-8495634070825 -51 72737\
    07;3464712154017 -51 7273705;-3851162524737 -50 7273704;4447625588393 -50 7273703;-2053274\
    664585 -50 7273609;1720574485953 -49 7273607;-3700296769029 -51 7273545;-27858377608113 -5\
    1 7273544;-758959599429 -51 7273543;1362980295331 -51 7273513;2493830601425 -50 7273511;-3\
    494538589947 -50 7273481;10491307456853 -51 7273479;-30495946255935 -51 7271723;-403261971\
    6937 -51 7271721;-4478967072323 -51 7271660;-23602650013043 -51 7271659;31980884872667 -5\
    1 7271657;-1888053769279 -51 7271656;3058017843601 -51 7271655;-3016288404371 -49 7271561;\
    -3241046296963 -50 7271559;-5129353152833 -49 7271497;-1234838816295 -47 7271496;-14625401\
    203957 -51 7271495;7942744891185 -50 7271433;7952394398065 -51 7271431;15144796524011 -51 \
    4062473;1117448905679 -48 4062472;15424901665505 -51 4062408;-624946504939 -51 4062313;134\
    3971291941 -50 4062312;-16033087481399 -51 4062248;601476506941 -48 4062216;-1123671213355\
    5 -51 3996937;38973439203585 -52 3996936;3944284655717 -50 3996777;-454707628133 -47 39967\
    76;-12313941139869 -51 3996712;-5447229935753 -50 3144971;-933651188125 -51 3144969;142580\
    68707263 -51 3144968;-3248226845623 -51 3144907;2306910369401 -50 3144904;-3384812642753 -\
    51 3144903;-938094868813 -50 3144902;4419544360323 -51 3144809;-2805249422885 -49 3144808;\
    -3712073287411 -51 3144806;-13011940237713 -50 3144744;-2979142184299 -51 3144743;-3149954\
    58511 -49 3144742;-1229043409635 -49 3144712;-137056222699 -51 3144710;3051958100367 -50 3\
    140875;1523113754255 -49 3140873;-5491031885487 -51 3140872;5426156266097 -51 3140840;1492\
    1256847299 -51 3140811;6805039344925 -51 3140808;7541071370221 -51 3140807;3152477032181 -\
    50 3140806;4098030139873 -50 3140713;-2533276249223 -51 3140712;-5607000916107 -51 3140710\
    \x3b-286232923891 -51 3140648;-4251338118489 -51 3140646;-2693914695249 -50 3140616;-18550\
    76272045 -50 3140614;10679152196127 -51 3013899;300059504411 -45 3013897;43104961453 -44 3\
    013896;-7999942144821 -50 3013835;10406317083363 -50 3013832;7494288058137 -51 3013830;148\
    7387164915 -49 3013737;-8890290708271 -51 3013736;1327382232721 -50 3013734;-306479763575 \
    -46 3013704;-6017274781943 -50 3013702;3726526254543 -51 3013672;3640688169231 -50 3013670\
    \x3b-11407458515119 -51 3013640;-169679138903 -49 3013638;-413675283209 -47 3009803;286429\
    19090545 -51 3009801;5007793569143 -50 3009800;212587624325 -48 3009739;6518423437939 -51 \
    3009736;1422499525981 -51 3009734;8294605103939 -51 3009641;-12384878271803 -51 3009640;-7\
    561791667233 -50 3009638;-453117497613 -47 3009576;-378633274257 -51 3009574;239213160582\
    3 -51 3009544;-1627935709349 -51 3009542;7642424547379 -49 1047751;1117448905679 -48 10477\
    50;-8329016993169 -50 1047591;1343971291941 -50 1047590;601476506941 -48 1047558;-11236712\
    133555 -51 523463;38973439203585 -52 523462;-12313941139869 -51 523398;3944284655717 -50 5\
    23303;-454707628133 -47 523302;1003710729697 -49 27022145720713216;-11948106329 -45 270221\
    45720680512;174255872393 -48 27022145720680456;-3004189325055 -50 27022145718583808;-31830\
    32451525 -49 27022145718583304;-3977725559567 -50 27022145452277760;2085102426581 -49 2702\
    2145452245504;-1468821567361 -51 27022145452245056;1548775935779 -47 27022145452245000;924\
    46767007 -46 27022145450180608;622148789827 -51 27022145450148352;-12131626076265 -50 2702\
    2145450147848;-36474427389 -48 27022145383039488;-87304865837 -47 27022145383038984"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 27 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ)
    orbit (27 : Fin 339) 27 312 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (27 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (27 : Fin 339) 27 64 248 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (27 : Fin
      339) 91 64 184 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (27 : Fin
      339) 155 64 120 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (27 : Fin
      339) 219 64 56 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 27 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 27 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows027Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows050Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 50 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "30951768516589 -52 2189;679781322\
    195 -49 2190;-10068111138467 -51 2191;-4911530908771 -50 2192;5410228719859 -50 1855;228056164\
    1993 -51 2025;-840425764155 -51 2193;3224316008143 -50 2194;-2552507620783 -50 2195;-820252419\
    0307 -50 2196;-9461640677523 -51 2197;132473110567 -49 2198;-348226409261 -50 2199;-9167533992\
    971 -51 2200;1437721170325 -51 2201;-8222847443171 -51 2202;-516722831363 -48 2203;-2056241658\
    979 -50 2204;9134634688651 -51 2205;-2243919983971 -51 2206;-3283336072853 -51 2207;-381863791\
    6225 -49 2208;-2913951361975 -51 2209;-1708137640667 -50 2210;-8960277341 -50 2211;-1131939789\
    8975 -51 2212;3620127192395 -49 2213;192348011927 -48 2214;509315718755 -50 2215;513411339781 \
    -48 2216;497784030299 -50 2217;-2281602392339 -49 2218;-6197853127955 -50 2219;-1195552508793 \
    -48 2220;2454872721863 -51 2221;2640258380431 -49 2222;6139492010419 -50 2223;9086339260267 -5\
    1 2224;667321234685 -51 2225;5410394225947 -50 1670;-1731131186271 -49 1769;-1651552097363 -4\
    8 2226;-11378850600985 -51 2227;5494582121859 -51 1880;-606735617697 -49 2050;-2707967399657 -\
    49 2228;148750615841 -51 2229;-1788120805709 -51 2230;7770495033585 -51 2231;3324489762971 -5\
    0 1886;1941493592767 -51 2055;3739508798153 -49 2232;-811670168751 -51 2233;3877960423165 -50 \
    2234;-3139013747719 -50 2235;498842844979 -48 2236;-4475466267 -46 2237;336197654409 -47 2238;\
    -5880316333791 -51 2239;4742111976973 -51 2240;6134848643427 -51 2241;-3532678126751 -50 2242;\
    11967741022273 -51 2243;202761281543 -47 2244"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (50 : Fin 339) 50 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (50 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (50 : Fin 339)) 4503599627370496 true 50 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "3737656443879 -51 2245;-79630\
    47269515 -51 2246;17922404234877 -51 2247;-1797869088369 -50 2248;-2416511471607 -49 2249;\
    7038018836373 -50 2250;4814112528999 -50 2251;15617295491 -48 2252;448455700639 -50 2253;-\
    1248204086429 -50 2254;314361839035 -51 2255;-2623997354297 -50 2256;-6543175566167 -51 22\
    57;19491922459497 -51 2258;6431395299201 -50 2259;669117878903 -49 2260;6221227173575 -50 \
    2261;-4866311808861 -51 2262;-5259485179663 -51 2263;1865941800199 -51 2264;-137453522668\
    5 -50 2265;5256884021741 -51 2266;-31415887703 -49 2267;-53956921683 -47 2268;414824886562\
    9 -51 2269;-935681712999 -49 2270;-4050077737321 -49 2271;825006462155 -51 2272;-590818211\
    417 -48 2273;-107707023487 -49 2274;1092328996777 -51 2275;-933922034117 -49 2276;-6250397\
    005629 -50 2277;7836801122451 -50 2278;-2898626707939 -51 2279;8583431887583 -51 2280;7126\
    958243507 -51 2281;2677966408115 -51 2282;21541292223 -45 2283;-1417782982011 -50 2284;-42\
    9139681077 -51 2285;-515999958335 -49 2286;-6343633059573 -51 2287;15810039732661 -51 2288\
    \x3b1010639076561 -50 2289;-935181595409 -48 2290;2239923370149 -51 2291;-10788815465013 -\
    50 2292;-4663423430819 -51 2293;-7172504484273 -51 2294;11639685381187 -51 2295;-132008112\
    451 -47 2296;-90645153523 -49 2297;-2421069642879 -51 2298;-5372927124105 -51 2299;-262163\
    9040503 -51 2300;7650910020489 -51 2301;-7507560090929 -50 2302;-1950907702501 -49 1674;27\
    67684738783 -51 1773;-8053304719853 -51 2228;-10231824506625 -51 2303;481368777871 -50 230\
    4;-13177013811439 -51 2305"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (50 : Fin 339) 114 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (50 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (50 : Fin 339)) 4503599627370496 true 114 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "2906598064243 -50 1884;-25589\
    00141433 -50 2053;358920240805 -49 2232;3475813027 -50 2306;2746507521021 -51 2307;1018506\
    1695433 -51 2308;-546394478961 -49 1890;-131045666963 -49 2058;15601657860745 -51 2309;-10\
    569533016499 -51 2310;-2341478004235 -51 2311;1538193309525 -51 2312;50591389915 -45 2313;\
    -8255880417 -49 2314;771423434731 -49 2315;1301056959833 -49 2316;-5102838206059 -51 2317;\
    6974080474611 -51 2318;3265049102327 -51 2319;2705979730537 -50 2320;25035581263 -48 2321;\
    1519635921825 -50 2322;-688569205735 -48 2323;1013644058713 -51 2324;10494372254685 -50 23\
    25;8348699490919 -51 2326;-5067352133373 -51 2327;596140804699 -49 2328;-2993152130475 -5\
    0 2329;1468120897423 -48 2330;5505108432073 -51 2331;5272473093603 -51 2332;616886681539 -\
    50 2333;225964653609 -51 2334;-19010723624911 -51 2335;-4556718108845 -51 2336;-1237005856\
    27 -45 2337;2329320689389 -49 2338;-2435113339255 -49 2339;-3507718236539 -51 2340;1254574\
    1599 -44 2341;-2072874407057 -51 2342;-2900164386089 -50 2343;1845722283875 -51 2344;-9162\
    487199757 -51 2345;906696013245 -48 2346;-9315736528011 -51 2347;2133134849061 -51 2348;-6\
    59278003791 -50 2349;-8767874670001 -51 2350;-373518334847 -48 2351;159760685583 -47 2352;\
    5579573660825 -51 2353;574159182355 -48 2354;-6962265887651 -51 2355;-114734381271 -48 235\
    6;4310255557749 -50 2357;1841130909869 -50 2358;-8175251601995 -51 2359;4705696466413 -51 \
    2360;-922346039393 -48 2361;-1741997183933 -50 2362;9648456509035 -51 2363;8446326202161 -\
    51 2364"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (50 : Fin 339) 178 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (50 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (50 : Fin 339)) 4503599627370496 true 178 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "11216763192541 -51 2365;-2546\
    894589943 -51 2366;269978760043 -49 2367;145327975347 -47 2368;23683666863 -45 2369;-12639\
    718892459 -51 2370;-6400558341289 -50 2371;-1784764245737 -51 2372;1446090446875 -49 2373;\
    4942508037703 -50 2374;-2085089834973 -50 2375;-1342306180323 -50 2376;-3272974431253 -51 \
    2377;-288929471673 -51 2378;2517845399059 -51 2379;822765285827 -48 2380;-587704199645 -4\
    7 2381;8516578945339 -50 2382;11978707674283 -51 2383;406505547671 -51 2384;9958171637 -4\
    9 2385;2434655703913 -51 2386;932056516143 -49 2387;-58153068585 -49 2388;1574996721369 -4\
    9 2389;-3943505385631 -51 2390;7592001858435 -51 2391;2201632114403 -51 2392;416432938774\
    1 -51 2393;-2464690018811 -51 2394;-5762520561693 -51 2395;-3980074715363 -51 2396;-431268\
    6747237 -50 2397;-4731465653417 -51 2398;537121940847 -50 2399;-2889267433559 -51 2400;798\
    463947489 -51 2401;-8137873912413 -51 2402;-1727205089539 -49 2403;418918695843 -48 2404;9\
    566858520245 -51 2405;9834343260759 -51 2406;-2551263665221 -51 2407;-1392170097223 -51 24\
    08;169731080207 -51 2409;-1111816531977 -49 2410;-3697635434149 -50 2411;-89022415743 -49 \
    2412;1743225654739 -51 2413;1300077576895 -50 2414;7031587462655 -51 2415;2947030940335 -5\
    0 2416;4353891157189 -51 2417;3724034699207 -51 2418;-4196926287279 -51 2419;1313992504316\
    1 -51 2420;-3436205551881 -49 2421;4960961947813 -51 2422;781421118469 -47 2423;-212290788\
    019 -49 2424;2193669650489 -51 2425;8940811821037 -51 2426;-5602586790781 -51 2427;9274410\
    22893 -50 2428"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (50 : Fin 339) 242 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (50 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (50 : Fin 339)) 4503599627370496 true 242 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "2928682677621 -51 2429;-244463115\
    6659 -49 2430;54550997509 -48 2431;6504113874263 -50 2432;10760613049603 -51 2433;-25604389374\
    33 -50 2434;3378140221237 -51 2435;-14253538294927 -51 2436;-8152725879039 -51 2437;-310347083\
    35 -47 2438;-241577820151 -50 2439;-3854250216235 -49 2440;-8737579371025 -51 2441;-2309730099\
    79 -50 2442;6295148519627 -51 2443;-2855128424327 -50 2444;6045018412101 -51 2445;-19882503933\
    95 -50 2446;-14545245446239 -51 2447;572804816633 -50 2448;262463059485 -48 2449;462559919977\
    1 -51 2450;8003867626167 -51 2451;7895476195749 -51 2452;-11215663470003 -51 2453;149612980615\
    57 -51 2454;-5875444973997 -51 2455;-4305113947451 -51 2456;-838221084215 -49 2457;36324245862\
    89 -51 2458;-1989448931333 -49 2459;-6077110863127 -50 2460;-9572274397815 -51 2461"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (50 : Fin 339) 306 33 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (50 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (50 : Fin 339)) 4503599627370496 true 306 33 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-9572274397815 -51 2461;-\
    6077110863127 -50 2460;-1989448931333 -49 2459;3632424586289 -51 2458;-838221084215 -49 24\
    57;-4305113947451 -51 2456;-5875444973997 -51 2455;14961298061557 -51 2454;-1121566347000\
    3 -51 2453;7895476195749 -51 2452;8003867626167 -51 2451;4625599199771 -51 2450;2624630594\
    85 -48 2449;572804816633 -50 2448;-14545245446239 -51 2447;-1988250393395 -50 2446;6045018\
    412101 -51 2445;-2855128424327 -50 2444;6295148519627 -51 2443;-230973009979 -50 2442;-873\
    7579371025 -51 2441;-3854250216235 -49 2440;-241577820151 -50 2439;-31034708335 -47 2438;-\
    8152725879039 -51 2437;-14253538294927 -51 2436;3378140221237 -51 2435;-2560438937433 -50 \
    2434;10760613049603 -51 2433;6504113874263 -50 2432;54550997509 -48 2431;-2444631156659 -4\
    9 2430;2928682677621 -51 2429;927441022893 -50 2428;-5602586790781 -51 2427;8940811821037 \
    -51 2426;2193669650489 -51 2425;-212290788019 -49 2424;781421118469 -47 2423;496096194781\
    3 -51 2422;-3436205551881 -49 2421;13139925043161 -51 2420;-4196926287279 -51 2419;3724034\
    699207 -51 2418;4353891157189 -51 2417;2947030940335 -50 2416;7031587462655 -51 2415;13000\
    77576895 -50 2414;1743225654739 -51 2413;-89022415743 -49 2412;-3697635434149 -50 2411;-11\
    11816531977 -49 2410;169731080207 -51 2409;-1392170097223 -51 2408;-2551263665221 -51 2407\
    \x3b9834343260759 -51 2406;9566858520245 -51 2405;418918695843 -48 2404;-1727205089539 -4\
    9 2403;-8137873912413 -51 2402;798463947489 -51 2401;-2889267433559 -51 2400;537121940847 \
    -50 2399;-4731465653417 -51 2398;-4312686747237 -50 2397;-3980074715363 -51 2396;-57625205\
    61693 -51 2395;-2464690018811 -51 2394;4164329387741 -51 2393;2201632114403 -51 2392;75920\
    01858435 -51 2391;-3943505385631 -51 2390;1574996721369 -49 2389;-58153068585 -49 2388;932\
    056516143 -49 2387;2434655703913 -51 2386;9958171637 -49 2385;406505547671 -51 2384;119787\
    07674283 -51 2383;8516578945339 -50 2382;-587704199645 -47 2381;822765285827 -48 2380;2517\
    845399059 -51 2379;-288929471673 -51 2378;-3272974431253 -51 2377;-1342306180323 -50 2376;\
    -2085089834973 -50 2375;4942508037703 -50 2374;1446090446875 -49 2373;-1784764245737 -51 2\
    372;-6400558341289 -50 2371;-12639718892459 -51 2370;23683666863 -45 2369;145327975347 -4\
    7 2368;269978760043 -49 2367;-2546894589943 -51 2366;11216763192541 -51 2365;844632620216\
    1 -51 2364;9648456509035 -51 2363;-1741997183933 -50 2362;-922346039393 -48 2361;470569646\
    6413 -51 2360;-8175251601995 -51 2359;1841130909869 -50 2358;4310255557749 -50 2357;-11473\
    4381271 -48 2356;-6962265887651 -51 2355;574159182355 -48 2354;5579573660825 -51 2353;1597\
    60685583 -47 2352;-373518334847 -48 2351;-8767874670001 -51 2350;-659278003791 -50 2349;21\
    33134849061 -51 2348;-9315736528011 -51 2347;906696013245 -48 2346;-9162487199757 -51 2345\
    \x3b1845722283875 -51 2344;-2900164386089 -50 2343;-2072874407057 -51 2342;12545741599 -4\
    4 2341;-3507718236539 -51 2340;-2435113339255 -49 2339;2329320689389 -49 2338;-12370058562\
    7 -45 2337;-4556718108845 -51 2336;-19010723624911 -51 2335;225964653609 -51 2334;61688668\
    1539 -50 2333;5272473093603 -51 2332;5505108432073 -51 2331;1468120897423 -48 2330;-299315\
    2130475 -50 2329;596140804699 -49 2328;-5067352133373 -51 2327;8348699490919 -51 2326;1049\
    4372254685 -50 2325;1013644058713 -51 2324;-688569205735 -48 2323;1519635921825 -50 2322;2\
    5035581263 -48 2321;2705979730537 -50 2320;3265049102327 -51 2319;6974080474611 -51 2318;-\
    5102838206059 -51 2317;1301056959833 -49 2316;771423434731 -49 2315;-8255880417 -49 2314;5\
    0591389915 -45 2313;1538193309525 -51 2312;-2341478004235 -51 2311;-10569533016499 -51 231\
    0;15601657860745 -51 2309;10185061695433 -51 2308;2746507521021 -51 2307;3475813027 -50 23\
    06;-13177013811439 -51 2305;481368777871 -50 2304;-10231824506625 -51 2303;-7507560090929 \
    -50 2302;7650910020489 -51 2301;-2621639040503 -51 2300;-5372927124105 -51 2299;-242106964\
    2879 -51 2298;-90645153523 -49 2297;-132008112451 -47 2296;11639685381187 -51 2295;-717250\
    4484273 -51 2294;-4663423430819 -51 2293;-10788815465013 -50 2292;2239923370149 -51 2291;-\
    935181595409 -48 2290;1010639076561 -50 2289;15810039732661 -51 2288;-6343633059573 -51 22\
    87;-515999958335 -49 2286;-429139681077 -51 2285;-1417782982011 -50 2284;21541292223 -45 2\
    283;2677966408115 -51 2282;7126958243507 -51 2281;8583431887583 -51 2280;-2898626707939 -5\
    1 2279;7836801122451 -50 2278;-6250397005629 -50 2277;-933922034117 -49 2276;109232899677\
    7 -51 2275;-107707023487 -49 2274;-590818211417 -48 2273;825006462155 -51 2272;-4050077737\
    321 -49 2271;-935681712999 -49 2270;4148248865629 -51 2269;-53956921683 -47 2268;-31415887\
    703 -49 2267;5256884021741 -51 2266;-1374535226685 -50 2265;1865941800199 -51 2264;-525948\
    5179663 -51 2263;-4866311808861 -51 2262;6221227173575 -50 2261;669117878903 -49 2260;6431\
    395299201 -50 2259;19491922459497 -51 2258;-6543175566167 -51 2257;-2623997354297 -50 2256\
    \x3b314361839035 -51 2255;-1248204086429 -50 2254;448455700639 -50 2253;15617295491 -48 22\
    52;4814112528999 -50 2251;7038018836373 -50 2250;-2416511471607 -49 2249;-1797869088369 -5\
    0 2248;17922404234877 -51 2247;-7963047269515 -51 2246;3737656443879 -51 2245;20276128154\
    3 -47 2244;11967741022273 -51 2243;-3532678126751 -50 2242;6134848643427 -51 2241;47421119\
    76973 -51 2240;-5880316333791 -51 2239;336197654409 -47 2238;-4475466267 -46 2237;49884284\
    4979 -48 2236;-3139013747719 -50 2235;3877960423165 -50 2234;-811670168751 -51 2233;204921\
    4519479 -48 2232;7770495033585 -51 2231;-1788120805709 -51 2230;148750615841 -51 2229;-188\
    85174318481 -51 2228;-11378850600985 -51 2227;-1651552097363 -48 2226;667321234685 -51 222\
    5;9086339260267 -51 2224;6139492010419 -50 2223;2640258380431 -49 2222;2454872721863 -51 2\
    221;-1195552508793 -48 2220;-6197853127955 -50 2219;-2281602392339 -49 2218;497784030299 -\
    50 2217;513411339781 -48 2216;509315718755 -50 2215;192348011927 -48 2214;3620127192395 -4\
    9 2213;-11319397898975 -51 2212;-8960277341 -50 2211;-1708137640667 -50 2210;-291395136197\
    5 -51 2209;-3818637916225 -49 2208;-3283336072853 -51 2207;-2243919983971 -51 2206;9134634\
    688651 -51 2205;-2056241658979 -50 2204;-516722831363 -48 2203;-8222847443171 -51 2202;143\
    7721170325 -51 2201;-9167533992971 -51 2200;-348226409261 -50 2199;132473110567 -49 2198;-\
    9461640677523 -51 2197;-8202524190307 -50 2196;-2552507620783 -50 2195;3224316008143 -50 2\
    194;-840425764155 -51 2193;-4911530908771 -50 2192;-10068111138467 -51 2191;679781322195 -\
    49 2190;30951768516589 -52 2189;-131045666963 -49 2058;1941493592767 -51 2055;-25589001414\
    33 -50 2053;-606735617697 -49 2050;2280561641993 -51 2025;-546394478961 -49 1890;332448976\
    2971 -50 1886;2906598064243 -50 1884;5494582121859 -51 1880;5410228719859 -50 1855;2767684\
    738783 -51 1773;-1731131186271 -49 1769;-1950907702501 -49 1674;5410394225947 -50 1670"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-13833240699329 -51 27030391858659336\
    \x3b-12925158734675 -51 27030391858659329;-16459335673705 -51 27030391856562177;8003867626\
    167 -51 27030391850270728;-11215663470003 -51 27030391850270721;7895476195749 -51 27030391\
    848173569;3632424586289 -51 27030391728635905;1224181078833 -47 27030391713955841;-1454524\
    5446239 -51 27030323413909512;262463059485 -48 27030323413909505;572804816633 -50 27030323\
    411812353;-3854250216235 -49 27030323407618056;-230973009979 -50 27030323407618049;-873757\
    9371025 -51 27030323405520897;6295148519627 -51 27030323139182656;-873231311331 -49 270303\
    23139182600;4463301649989 -50 27030323139182593;-18983860602559 -51 27030323137085441;2928\
    682677621 -51 27030323130793992;54550997509 -48 27030323130793985;-2444631156659 -49 27030\
    323128696833;-1988250393395 -50 27030323009159169;-241577820151 -50 27030323002867713;1857\
    888724289 -48 27030322994479105;2193669650489 -51 27030318850506760;-5602586790781 -51 270\
    30318850506753;8940811821037 -51 27030318848409601;4960961947813 -51 27030318844215304;-21\
    2290788019 -49 27030318844215297;781421118469 -47 27030318842118145;-4196926287279 -51 270\
    30318835826696;-3436205551881 -49 27030318835826689;13139925043161 -51 27030318833729537;3\
    724034699207 -51 27030318699511809;-1342306180323 -50 27025993950560320;-3272974431253 -5\
    1 27025993950560264;1446090446875 -49 27025993948463112;23683666863 -45 27025993940074504;\
    7650910020489 -51 27025993818439688;4353891157189 -51 27025993818439681;-7507560090929 -5\
    0 27025993816342536;2947030940335 -50 27025993816342529;-1784764245737 -51 270259938142454\
    40;4512088951301 -51 27025993814245384;-89022415743 -49 27025993814245377;-90645153523 -4\
    9 27025993812148232;1300077576895 -50 27025993812148225;-2421069642879 -51 270259938100510\
    80;1743225654739 -51 27025993810051073;145327975347 -47 27025993805856832;-125004188909 -4\
    8 27025993805856776;-1392170097223 -51 27025993805856769;-4663423430819 -51 27025993803759\
    624;-1111816531977 -49 27025993803759617;-7172504484273 -51 27025993801662472;16973108020\
    7 -51 27025993801662465;-2085089834973 -50 27025993747136520;-2621639040503 -51 2702599374\
    2942216;7031587462655 -51 27025993742942209;-6400558341289 -50 27025993738747912;-13200811\
    2451 -47 27025993734553608;-3697635434149 -50 27025993734553601;269978760043 -49 270259936\
    71639048;-10788815465013 -50 27025993667444744;-2551263665221 -51 27025993667444737;112167\
    63192541 -51 27025925499519040;-2546894589943 -51 27025925499518984;-8175251601995 -51 270\
    25925497421832;-935181595409 -48 27025925367398408;9834343260759 -51 27025925367398401;223\
    9923370149 -51 27025925365301256;9566858520245 -51 27025925365301249;1841130909869 -50 270\
    25925363204160;534569598167 -48 27025925363204104;-4731465653417 -51 27025925363204097;215\
    41292223 -45 27025925361106952;-2889267433559 -51 27025925361106945;-1417782982011 -50 270\
    25925359009800;537121940847 -50 27025925359009793;-6962265887651 -51 27025925231083584;-11\
    4734381271 -48 27025925231083528;2095579292959 -51 27025925228986376;159760685583 -47 2702\
    5925224792128;20403313191501 -51 27025925224792072;798463947489 -51 27025925224792065;-659\
    278003791 -50 27025925220597768;8583431887583 -51 27025925098962952;-3980074715363 -51 270\
    25925098962945;7126958243507 -51 27025925096865800;-5762520561693 -51 27025925096865793;-9\
    22346039393 -48 27025925094768704;843728725137 -48 27025925094768648;2201632114403 -51 270\
    25925094768641;-515999958335 -49 27025925092671552;-6250397005629 -50 27025925092671496;-9\
    373510376967 -51 27025925092671489;9329969185329 -51 27025925090574344;-31043316599 -44 27\
    025925090574337;2133134849061 -51 27025925086380096;-959443209153 -48 27025925086380040;-5\
    8153068585 -49 27025925086380033;-590818211417 -48 27025925084282888;-3943505385631 -51 27\
    025925084282881;-107707023487 -49 27025925082185736;1574996721369 -49 27025925082185729;84\
    46326202161 -51 27025925027659784;1010639076561 -50 27025925023465480;418918695843 -48 270\
    25925023465473;-373518334847 -48 27025925019271176;-933922034117 -49 27025925015076872;759\
    2001858435 -51 27025925015076865;4310255557749 -50 27025924960550920;2677966408115 -51 270\
    25924956356616;-4312686747237 -50 27025924956356609;-9315736528011 -51 27025924952162312;8\
    25006462155 -51 27025924947968008;932056516143 -49 27025924947968001;-9162487199757 -51 27\
    025920936116288;906696013245 -48 27025920936116232;-2900164386089 -50 27025920934019080;-3\
    507718236539 -51 27025920925630472;-935681712999 -49 27025920803995656;2434655703913 -51 2\
    7025920803995649;-4050077737321 -49 27025920801898504;9958171637 -49 27025920801898497;-20\
    72874407057 -51 27025920799801408;93655799211 -45 27025920799801352;8516578945339 -50 2702\
    5920799801345;-31415887703 -49 27025920797704200;406505547671 -51 27025920797704193;-53956\
    921683 -47 27025920795607048;11978707674283 -51 27025920795607041;-2435113339255 -49 27025\
    920791412800;6862738946413 -51 27025920791412744;2517845399059 -51 27025920791412737;18659\
    41800199 -51 27025920789315592;-587704199645 -47 27025920789315585;-1374535226685 -50 2702\
    5920787218440;822765285827 -48 27025920787218433;2329320689389 -49 27025920657195016;-5259\
    485179663 -51 27025920653000712;-288929471673 -51 27025920653000705;667321234685 -51 27023\
    794860195904;-123700585627 -45 27023794860195841;6139492010419 -50 27023794858098752;61688\
    6681539 -50 27023794858098689;2640258380431 -49 27023794856001600;225964653609 -51 2702379\
    4856001537;-6197853127955 -50 27023794849710144;-2993152130475 -50 27023794849710081;-2281\
    602392339 -49 27023794847612992;1468120897423 -48 27023794847612929;-4866311808861 -51 270\
    23794725978113;2454872721863 -51 27023794721784320;9086339260267 -51 27023794721783872;194\
    91922459497 -51 27023794721783816;-652842819317 -46 27023794721783809;6221227173575 -50 27\
    023794719686657;6431395299201 -50 27023794717589505;497784030299 -50 27023794713395712;-11\
    95552508793 -48 27023794713395264;-1248204086429 -50 27023794713395208;2764793408541 -50 2\
    7023794713395201;-6543175566167 -51 27023794711298049;314361839035 -51 27023794709200897;5\
    13411339781 -48 27023794646286400;596140804699 -49 27023794646286337;448455700639 -50 2702\
    3794642092033;509315718755 -50 27023657689678336;-5067352133373 -51 27023657689677825;-170\
    8137640667 -50 27023657687581184;2705979730537 -50 27023657687580673;-2913951361975 -51 27\
    023657685484032;25035581263 -48 27023657685483521;15617295491 -48 27023657555460097;-38186\
    37916225 -49 27023657551266304;3737656443879 -51 27023657551265800;20961676078527 -51 2702\
    3657551265793;-7963047269515 -51 27023657547071489;-2243919983971 -51 27023657421242880;69\
    74080474611 -51 27023657421242369;23615143458231 -51 27023657419145728;-688569205735 -48 2\
    7023657419145224;771423434731 -49 27023657419145217;-15431881216933 -51 27023657417048576;\
    6217871898045 -51 27023657417048065;-516722831363 -48 27023657412854272;-1797869088369 -5\
    0 27023657412853768;8973199466687 -51 27023657412853761;1437721170325 -51 2702365741075712\
    0;-2341478004235 -51 27023657410756609;-9167533992971 -51 27023657408659968;1538193309525 \
    -51 27023657408659457;192348011927 -48 27023657349939712;8348699490919 -51 270236573499392\
    01;4814112528999 -50 27023657345744897;-8222847443171 -51 27023657341551104;-8255880417 -4\
    9 27023657341550593;11967741022273 -51 27023657287024641;-8960277341 -50 27023657282830848\
    \x3b4742111976973 -51 27023657282830344;3480847063967 -49 27023657282830337;-353119724300\
    1 -51 27023657278636033;-348226409261 -50 27023657274442240;498842844979 -48 2702365727444\
    1736;538563214069 -47 27023657274441729;-5880316333791 -51 27023657272344577;-4475466267 -\
    46 27023657270247425;-3283336072853 -51 27023657215721984;3265049102327 -51 27023657215721\
    473;202761281543 -47 27023657211527169;132473110567 -49 27023657207333376;-10569533016499 \
    -51 27023657207332865;-3139013747719 -50 27023657203138561;-9461640677523 -51 270236488313\
    08288;15601657860745 -51 27023648831307777;-8202524190307 -50 27023648829211136;347581302\
    7 -50 27023648829210625;3224316008143 -50 27023648827113984;10185061695433 -51 27023648827\
    113473;-4911530908771 -50 27023648820822528;-10231824506625 -51 27023648820822017;67978132\
    2195 -49 27023648818725376;-13177013811439 -51 27023648818724865;3877960423165 -50 2702364\
    8697090049;2280561641993 -51 27023648692896256;7770495033585 -51 27023648692895752;-133585\
    2836603 -51 27023648692895745;1941493592767 -51 27023648688701441;-11378850600985 -51 2702\
    3648684507144;-4969049667025 -51 27023648684507137;-606735617697 -49 27023648680312833;276\
    7684738783 -51 27023648617398273;-1731131186271 -49 27023648613203969;-1788120805709 -51 2\
    2518270944870472;5410228719859 -50 22518270944870416;3552034559997 -49 22518270944870409;-\
    2552507620783 -50 22518270944870402;3324489762971 -50 22518270942773313;2746507521021 -51 \
    22518270942773257;-840425764155 -51 22518270942773250;-1651552097363 -48 22518270938579016\
    \x3b-13071978189995 -51 22518270938578953;-10068111138467 -51 22518270938578946;5494582121\
    859 -51 22518270936481857;481368777871 -50 22518270936481801;30951768516589 -52 2251827093\
    6481794;5410394225947 -50 22518270869372993;-1950907702501 -49 22518270869372937"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 50 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ)
    orbit (50 : Fin 339) 50 289 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (50 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (50 : Fin 339) 50 64 225 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (50 : Fin
      339) 114 64 161 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (50 : Fin
      339) 178 64 97 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (50 : Fin
      339) 242 64 33 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 50 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 50 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows050Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows051Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 51 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "29262233766277 -52 2462;174205524\
    5727 -49 2192;9777210854441 -51 2463;1371978676289 -50 1856;1496403222983 -51 2026;-9785868192\
    251 -51 2194;469546363119 -46 2464;638772105323 -51 2196;4947096633797 -51 2465;1850468679347 \
    -49 2466;-1550856466939 -51 2467;1127942647979 -49 2468;-1592420861631 -48 2469;-333494492769\
    9 -50 2470;-1988288069915 -49 2471;3339412242479 -50 2472;-2644623468151 -51 2473;481874944830\
    5 -50 2474;-1684818691601 -49 2475;-433264427181 -49 2476;11156007867519 -51 2477;-29190841984\
    07 -51 2478;-1669628802075 -50 2479;-991094536757 -50 2480;-9693560976797 -51 2481;71377973375\
    1 -48 2482;-3507532101505 -49 2483;1500540492855 -50 2484;373945661241 -47 2485;4681463490575 \
    -51 2486;-9240722038315 -51 2487;727536321087 -49 2488;4897088699027 -50 2489;-1627592713955 -\
    49 2490;-536751944161 -50 2491;13248451580185 -51 2492;-84827246999 -47 2493;8502515789463 -5\
    1 2494;-12736282021 -46 1671;1415593181913 -50 1770;-4788802282573 -50 2227;7603368873419 -51 \
    2495;-1146979912281 -49 1881;-6642263801661 -50 2051;-108077879217 -49 2303;5843455681001 -50 \
    2496;-17064305471229 -51 2231;1237391229417 -51 2497;3819000295799 -50 1887;2013186752105 -51 \
    2056;-4016209290501 -51 2306;-1778547581971 -51 2498;3660662086417 -50 2499;-3609536204477 -5\
    0 2500;50615400375 -43 2501;-1443751579285 -50 2502;-5081601773687 -51 2503;-3384331599887 -5\
    0 2504;-2623819696379 -51 2505;-3071509268537 -50 2506;857273516023 -51 2507;2130007799961 -5\
    0 2508;7155948892165 -51 2509;688053270169 -50 2510"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (51 : Fin 339) 51 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (51 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (51 : Fin 339)) 4503599627370496 true 51 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-3137404819579 -50 2511;130875581\
    21989 -51 2512;-607138120007 -50 2513;3164911732965 -50 2514;-1076552951243 -51 2515;176168793\
    4021 -51 2516;6005247719439 -51 2517;-2894338671375 -50 2518;4093562131193 -51 2519;-243159223\
    4569 -51 2520;3157588420077 -51 2521;-11545013602811 -51 2522;-3721878204877 -51 2523;-1111274\
    11159 -50 2524;1193945149653 -49 2525;-371514342191 -47 2526;-3673318419 -51 2527;29437607570\
    5 -47 2528;-6093940053251 -51 2529;4300157127153 -51 2530;1354520258283 -49 2531;-134107982744\
    47 -51 2532;-7585912662001 -51 2533;2745262002079 -50 2534;-1584702036119 -50 2535;-1770017947\
    793 -49 2536;4477690147995 -51 2537;200380253479 -50 2538;-1956807126795 -51 2539;667072365450\
    7 -50 2540;-2824732931813 -50 2541;-6878455459009 -50 2542;-3915083325547 -49 2543;-9442208176\
    557 -51 2544;5490557850871 -51 2545;-232264405299 -47 2546;-884771117699 -50 2547;122421435156\
    85 -51 2548;-5037889003353 -51 2549;-6963703664525 -51 2550;2300504080095 -50 2551;74709236089\
    71 -51 2552;-1016109393559 -49 2553;-76620217321 -51 2554;5643220104971 -51 2555;229549834309 \
    -51 2556;-612751882689 -48 2557;-1801043587009 -51 2558;-315307229069 -47 2559;-2648303463813 \
    -50 2560;-6745425969519 -51 2561;4139691453759 -51 2562;918000374869 -50 2563;6424169277377 -5\
    1 2564;4838330880385 -51 2565;404450486145 -47 2566;-8106194747177 -51 2567;-115229408181 -51 \
    1675;-2078935735863 -51 1774;7688756668121 -51 2229;15592160994075 -51 2496;10010264559853 -5\
    1 2305;354547610981 -51 2568;-5074724784933 -51 1885"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (51 : Fin 339) 115 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (51 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (51 : Fin 339)) 4503599627370496 true 115 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "220195715737 -47 2054;-1038479448\
    273 -51 2233;1363332000871 -50 2498;-167744463325 -50 2308;6159835119651 -51 2569;808022985159\
    3 -51 1891;-1350615239797 -50 2059;5605412404163 -50 2570;-187687203279 -46 2571;356078140195\
    7 -51 2572;-2575810402081 -49 2573;-1256526648507 -50 2574;4335538065225 -49 2575;-27173446499\
    41 -51 2576;-154423062397 -51 2577;3330603498409 -50 2578;12172102341441 -51 2579;29546127444\
    7 -48 2580;305330510343 -48 2581;1125498417129 -49 2582;-33518570711 -49 2583;8106423221 -48 2\
    584;4454011679617 -51 2585;1060324201287 -49 2586;-928330675913 -50 2587;10262900122749 -51 25\
    88;13589808119725 -51 2589;-11312139404011 -51 2590;8403762998005 -51 2591;-7415244831403 -51 \
    2592;-403242303227 -47 2593;-2335127153999 -51 2594;449848052239 -48 2595;-3985034415317 -51 2\
    596;-4392435513907 -51 2597;2622140170139 -50 2598;151229624187 -49 2599;1528629349179 -51 260\
    0;-5472949945359 -50 2601;7687863512753 -51 2602;16522445895271 -51 2603;16840966074533 -51 26\
    04;1635299976313 -50 2605;-1193573789947 -51 2606;-3293590460807 -51 2607;-5071738550639 -51 2\
    608;3105779485455 -51 2609;2964652700261 -50 2610;-3377358091467 -51 2611;1349104322051 -49 26\
    12;-160175631133 -47 2613;5670398250589 -50 2614;-1036201552731 -50 2615;12502687856579 -51 26\
    16;11553989368707 -51 2617;-12081433473773 -51 2618;4057014956287 -51 2619;-1877502013329 -49 \
    2620;-887534936457 -50 2621;-3640974302815 -51 2622;1346789852909 -51 2623;1305083039447 -49 2\
    624;-3768755759915 -49 2625;3983384227295 -51 2626"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (51 : Fin 339) 179 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (51 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (51 : Fin 339)) 4503599627370496 true 179 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "5025052591193 -50 2627;2730572406\
    993 -50 2628;227130052425 -48 2629;276743268673 -51 2630;-8060135167811 -51 2631;713417009990\
    1 -51 2632;-3695343838025 -49 2633;1542528706065 -50 2634;-1711362903955 -50 2635;-39209320754\
    91 -51 2636;-7372338264719 -51 2637;13658317613973 -51 2638;7018421042751 -51 2639;-1586716024\
    753 -51 2640;2669554159181 -50 2641;-3394152066589 -51 2642;-882004623757 -49 2643;-2267118716\
    269 -49 2644;-12230610103111 -51 2645;-178273866383 -51 2646;-11106568402605 -51 2647;67634688\
    9503 -50 2648;-767704399485 -51 2649;-27649215469 -44 2650;-2508824324285 -50 2651;71204834912\
    57 -50 2652;-561290944939 -50 2653;-603975231491 -49 2654;-1452866187459 -48 2655;-5580174856\
    7 -47 2656;-2741342219967 -50 2657;-16824584316609 -51 2658;7499318715747 -51 2659;17824149921\
    67 -49 2660;-125751959141 -51 2661;2628902721841 -51 2662;-345935558863 -51 2663;-29308690883 \
    -44 2664;8008705301361 -51 2665;1876047843123 -49 2666;1247584977591 -51 2667;9354703568685 -5\
    1 2668;5306940891005 -51 2669;12057743169861 -51 2670;5030914988399 -51 2671;-11932990133191 -\
    51 2672;-4772175982523 -51 2673;-1643517811261 -49 2674;6029147260063 -51 2675;-4470352577615 \
    -50 2676;6816152568509 -51 2677;-2158977275607 -51 2678;8587537252825 -51 2679;6170476889635 -\
    51 2680;-373972214285 -50 2681;-9638724096787 -51 2682;1326561753913 -49 2683;-405386245089 -5\
    0 2684;-9430760076037 -50 2685;-1152173382151 -51 2686;-4502551044835 -50 2687;-1121710719054\
    7 -51 2688;2889965643325 -49 2689;-18096452406379 -51 2690"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (51 : Fin 339) 243 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (51 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (51 : Fin 339)) 4503599627370496 true 243 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-8664508548505 -51 2691;293572476\
    99 -49 2692;8785122487179 -51 2693;9715061041551 -51 2694;-1181356195017 -49 2695;-73290543889\
    3 -49 2696;-964654137377 -51 2697;-10297911197881 -51 2698;776670141877 -48 2699;388378637153\
    5 -50 2700;-6980927341141 -50 2701;13372443515757 -51 2702;-739975453913 -50 2703;757294589855\
    3 -51 2704;-368431597393 -51 2705;14636747756543 -51 2706;-1652855458165 -48 2707;51813552215\
    9 -48 2708;3357506690875 -50 2709;12113122993985 -51 2710;1845314142535 -50 2711;-187848003561\
    3 -50 2712;6166931379609 -51 2713;5476129573555 -51 2714;-5089747090145 -51 2715;-138448648451\
    41 -51 2716;-1595188826083 -48 2717;159671704567 -49 2718;75416128333 -44 2719;-584545386001 -\
    47 2720;-2430223998057 -49 2721;77244908205 -50 2722"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (51 : Fin 339) 307 32 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (51 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (51 : Fin 339)) 4503599627370496 true 307 32 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "77244908205 -50 2722;-243\
    0223998057 -49 2721;-584545386001 -47 2720;75416128333 -44 2719;159671704567 -49 2718;-159\
    5188826083 -48 2717;-13844864845141 -51 2716;-5089747090145 -51 2715;5476129573555 -51 271\
    4;6166931379609 -51 2713;-1878480035613 -50 2712;1845314142535 -50 2711;12113122993985 -5\
    1 2710;3357506690875 -50 2709;518135522159 -48 2708;-1652855458165 -48 2707;1463674775654\
    3 -51 2706;-368431597393 -51 2705;7572945898553 -51 2704;-739975453913 -50 2703;1337244351\
    5757 -51 2702;-6980927341141 -50 2701;3883786371535 -50 2700;776670141877 -48 2699;-102979\
    11197881 -51 2698;-964654137377 -51 2697;-732905438893 -49 2696;-1181356195017 -49 2695;97\
    15061041551 -51 2694;8785122487179 -51 2693;29357247699 -49 2692;-8664508548505 -51 2691;-\
    18096452406379 -51 2690;2889965643325 -49 2689;-11217107190547 -51 2688;-4502551044835 -5\
    0 2687;-1152173382151 -51 2686;-9430760076037 -50 2685;-405386245089 -50 2684;132656175391\
    3 -49 2683;-9638724096787 -51 2682;-373972214285 -50 2681;6170476889635 -51 2680;858753725\
    2825 -51 2679;-2158977275607 -51 2678;6816152568509 -51 2677;-4470352577615 -50 2676;60291\
    47260063 -51 2675;-1643517811261 -49 2674;-4772175982523 -51 2673;-11932990133191 -51 2672\
    \x3b5030914988399 -51 2671;12057743169861 -51 2670;5306940891005 -51 2669;9354703568685 -5\
    1 2668;1247584977591 -51 2667;1876047843123 -49 2666;8008705301361 -51 2665;-29308690883 -\
    44 2664;-345935558863 -51 2663;2628902721841 -51 2662;-125751959141 -51 2661;178241499216\
    7 -49 2660;7499318715747 -51 2659;-16824584316609 -51 2658;-2741342219967 -50 2657;-558017\
    48567 -47 2656;-1452866187459 -48 2655;-603975231491 -49 2654;-561290944939 -50 2653;71204\
    83491257 -50 2652;-2508824324285 -50 2651;-27649215469 -44 2650;-767704399485 -51 2649;676\
    346889503 -50 2648;-11106568402605 -51 2647;-178273866383 -51 2646;-12230610103111 -51 264\
    5;-2267118716269 -49 2644;-882004623757 -49 2643;-3394152066589 -51 2642;2669554159181 -5\
    0 2641;-1586716024753 -51 2640;7018421042751 -51 2639;13658317613973 -51 2638;-73723382647\
    19 -51 2637;-3920932075491 -51 2636;-1711362903955 -50 2635;1542528706065 -50 2634;-369534\
    3838025 -49 2633;7134170099901 -51 2632;-8060135167811 -51 2631;276743268673 -51 2630;2271\
    30052425 -48 2629;2730572406993 -50 2628;5025052591193 -50 2627;3983384227295 -51 2626;-37\
    68755759915 -49 2625;1305083039447 -49 2624;1346789852909 -51 2623;-3640974302815 -51 2622\
    \x3b-887534936457 -50 2621;-1877502013329 -49 2620;4057014956287 -51 2619;-12081433473773 \
    -51 2618;11553989368707 -51 2617;12502687856579 -51 2616;-1036201552731 -50 2615;567039825\
    0589 -50 2614;-160175631133 -47 2613;1349104322051 -49 2612;-3377358091467 -51 2611;296465\
    2700261 -50 2610;3105779485455 -51 2609;-5071738550639 -51 2608;-3293590460807 -51 2607;-1\
    193573789947 -51 2606;1635299976313 -50 2605;16840966074533 -51 2604;16522445895271 -51 26\
    03;7687863512753 -51 2602;-5472949945359 -50 2601;1528629349179 -51 2600;151229624187 -49 \
    2599;2622140170139 -50 2598;-4392435513907 -51 2597;-3985034415317 -51 2596;449848052239 -\
    48 2595;-2335127153999 -51 2594;-403242303227 -47 2593;-7415244831403 -51 2592;84037629980\
    05 -51 2591;-11312139404011 -51 2590;13589808119725 -51 2589;10262900122749 -51 2588;-9283\
    30675913 -50 2587;1060324201287 -49 2586;4454011679617 -51 2585;8106423221 -48 2584;-33518\
    570711 -49 2583;1125498417129 -49 2582;305330510343 -48 2581;295461274447 -48 2580;1217210\
    2341441 -51 2579;3330603498409 -50 2578;-154423062397 -51 2577;-2717344649941 -51 2576;433\
    5538065225 -49 2575;-1256526648507 -50 2574;-2575810402081 -49 2573;3560781401957 -51 2572\
    \x3b-187687203279 -46 2571;5605412404163 -50 2570;6159835119651 -51 2569;354547610981 -51 \
    2568;-8106194747177 -51 2567;404450486145 -47 2566;4838330880385 -51 2565;6424169277377 -5\
    1 2564;918000374869 -50 2563;4139691453759 -51 2562;-6745425969519 -51 2561;-264830346381\
    3 -50 2560;-315307229069 -47 2559;-1801043587009 -51 2558;-612751882689 -48 2557;229549834\
    309 -51 2556;5643220104971 -51 2555;-76620217321 -51 2554;-1016109393559 -49 2553;74709236\
    08971 -51 2552;2300504080095 -50 2551;-6963703664525 -51 2550;-5037889003353 -51 2549;1224\
    2143515685 -51 2548;-884771117699 -50 2547;-232264405299 -47 2546;5490557850871 -51 2545;-\
    9442208176557 -51 2544;-3915083325547 -49 2543;-6878455459009 -50 2542;-2824732931813 -50 \
    2541;6670723654507 -50 2540;-1956807126795 -51 2539;200380253479 -50 2538;4477690147995 -5\
    1 2537;-1770017947793 -49 2536;-1584702036119 -50 2535;2745262002079 -50 2534;-75859126620\
    01 -51 2533;-13410798274447 -51 2532;1354520258283 -49 2531;4300157127153 -51 2530;-609394\
    0053251 -51 2529;294376075705 -47 2528;-3673318419 -51 2527;-371514342191 -47 2526;1193945\
    149653 -49 2525;-111127411159 -50 2524;-3721878204877 -51 2523;-11545013602811 -51 2522;31\
    57588420077 -51 2521;-2431592234569 -51 2520;4093562131193 -51 2519;-2894338671375 -50 251\
    8;6005247719439 -51 2517;1761687934021 -51 2516;-1076552951243 -51 2515;3164911732965 -50 \
    2514;-607138120007 -50 2513;13087558121989 -51 2512;-3137404819579 -50 2511;688053270169 -\
    50 2510;7155948892165 -51 2509;2130007799961 -50 2508;857273516023 -51 2507;-307150926853\
    7 -50 2506;-2623819696379 -51 2505;-3384331599887 -50 2504;-5081601773687 -51 2503;-144375\
    1579285 -50 2502;50615400375 -43 2501;-3609536204477 -50 2500;3660662086417 -50 2499;94811\
    6419771 -51 2498;1237391229417 -51 2497;27279072356077 -51 2496;7603368873419 -51 2495;850\
    2515789463 -51 2494;-84827246999 -47 2493;13248451580185 -51 2492;-536751944161 -50 2491;-\
    1627592713955 -49 2490;4897088699027 -50 2489;727536321087 -49 2488;-9240722038315 -51 248\
    7;4681463490575 -51 2486;373945661241 -47 2485;1500540492855 -50 2484;-3507532101505 -49 2\
    483;713779733751 -48 2482;-9693560976797 -51 2481;-991094536757 -50 2480;-1669628802075 -5\
    0 2479;-2919084198407 -51 2478;11156007867519 -51 2477;-433264427181 -49 2476;-16848186916\
    01 -49 2475;4818749448305 -50 2474;-2644623468151 -51 2473;3339412242479 -50 2472;-1988288\
    069915 -49 2471;-3334944927699 -50 2470;-1592420861631 -48 2469;1127942647979 -49 2468;-15\
    50856466939 -51 2467;1850468679347 -49 2466;4947096633797 -51 2465;469546363119 -46 2464;9\
    777210854441 -51 2463;29262233766277 -52 2462;-167744463325 -50 2308;-4016209290501 -51 23\
    06;10010264559853 -51 2305;-108077879217 -49 2303;-1038479448273 -51 2233;-17064305471229 \
    -51 2231;7688756668121 -51 2229;-4788802282573 -50 2227;638772105323 -51 2196;-97858681922\
    51 -51 2194;1742055245727 -49 2192;-1350615239797 -50 2059;2013186752105 -51 2056;22019571\
    5737 -47 2054;-6642263801661 -50 2051;1496403222983 -51 2026;8080229851593 -51 1891;381900\
    0295799 -50 1887;-5074724784933 -51 1885;-1146979912281 -49 1881;1371978676289 -50 1856;-2\
    078935735863 -51 1774;1415593181913 -50 1770;-115229408181 -51 1675;-12736282021 -46 1671"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "159671704567 -49 62651694;-1595188826\
    083 -48 62651693;5476129573555 -51 62651690;6166931379609 -51 62651689;-13844864845141 -5\
    1 62651629;-1878480035613 -50 62651625;1845314142535 -50 62651593;77244908205 -50 62651530\
    \x3b-2430223998057 -49 62651529;-584545386001 -47 62651465;75416128333 -44 62651405;-50897\
    47090145 -51 62651401;-739975453913 -50 62649774;13372443515757 -51 62649773;-698092734114\
    1 -50 62649709;11705126000971 -51 62649646;-5093856377461 -51 62649645;9715061041551 -51 6\
    2649643;29357247699 -49 62649642;-8664508548505 -51 62649641;7572945898553 -51 62649581;-1\
    8096452406379 -51 62649577;3883786371535 -50 62649549;2889965643325 -49 62649545;121131229\
    93985 -51 62649486;3357506690875 -50 62649485;776670141877 -48 62649482;-10297911197881 -5\
    1 62649481;518135522159 -48 62649421;-964654137377 -51 62649417;-1652855458165 -48 6264935\
    7;8785122487179 -51 62649353;-9430760076037 -50 62648622;-405386245089 -50 62648621;-96387\
    24096787 -51 62648618;-373972214285 -50 62648617;1326561753913 -49 62648557;6170476889635 \
    -51 62648553;8587537252825 -51 62648521;-11217107190547 -51 62648458;-4502551044835 -50 62\
    648457;-1152173382151 -51 62648393;6029147260063 -51 62647598;-1643517811261 -49 62647597;\
    5030914988399 -51 62647594;12057743169861 -51 62647593;-4772175982523 -51 62647533;5306940\
    891005 -51 62647529;9354703568685 -51 62647497;-2158977275607 -51 62647434;6816152568509 -\
    51 62647433;-4470352577615 -50 62647309;-11932990133191 -51 62647305;-125751959141 -51 626\
    45678;1782414992167 -49 62645677;7499318715747 -51 62645613;-1921805241587 -48 62645550;-2\
    761836484827 -51 62645549;-561290944939 -50 62645547;-2508824324285 -50 62645546;-27649215\
    469 -44 62645545;2628902721841 -51 62645485;-767704399485 -51 62645481;-16824584316609 -5\
    1 62645453;676346889503 -50 62645449;1247584977591 -51 62645390;1876047843123 -49 62645389\
    \x3b-2741342219967 -50 62645386;-55801748567 -47 62645385;8008705301361 -51 62645261;71204\
    83491257 -50 62645257;-12230610103111 -51 62644526;-2267118716269 -49 62644525;-3394152066\
    589 -51 62644522;2669554159181 -50 62644521;-882004623757 -49 62644461;-1586716024753 -51 \
    62644457;7018421042751 -51 62644425;-11106568402605 -51 62644362;-178273866383 -51 6264436\
    1;396588317339 -50 62643338;-5620601650223 -49 62643337;5476129573555 -51 62643333;6166931\
    379609 -51 62643332;-23197591021157 -51 62643273;-1878480035613 -50 62643268;75416128333 -\
    44 62643213;-1399118805075 -51 62643204;12113122993985 -51 62577966;3357506690875 -50 6257\
    7965;-739975453913 -50 62577962;13372443515757 -51 62577961;518135522159 -48 62577901;-698\
    0927341141 -50 62577897;17918487135987 -51 62577802;-7695883787671 -50 62577801;4375203452\
    087 -50 62577799;29357247699 -49 62577797;-8664508548505 -51 62577796;7572945898553 -51 62\
    577737;-18096452406379 -51 62577732;-1652855458165 -48 62577677;3883786371535 -50 62577673\
    \x3b20344985060479 -51 62577668;-2158977275607 -51 60546190;6816152568509 -51 60546189;602\
    9147260063 -51 60546186;-1643517811261 -49 60546185;5030914988399 -51 60546181;12057743169\
    861 -51 60546180;-4772175982523 -51 60546121;5306940891005 -51 60546116;-4470352577615 -5\
    0 60546089;-11932990133191 -51 60546084;9354703568685 -51 60546052;1247584977591 -51 60480\
    814;1876047843123 -49 60480813;-125751959141 -51 60480810;1782414992167 -49 60480809;74993\
    18715747 -51 60480745;-2741342219967 -50 60480654;-55801748567 -47 60480653;-192180524158\
    7 -48 60480650;-2761836484827 -51 60480649;-561290944939 -50 60480647;-2508824324285 -50 6\
    0480645;-27649215469 -44 60480644;2628902721841 -51 60480585;-767704399485 -51 60480580;80\
    08705301361 -51 60480553;7120483491257 -50 60480548;-16824584316609 -51 60480521;676346889\
    503 -50 60480516;13658317613973 -51 50060461;-7372338264719 -51 50060459;1542528706065 -5\
    0 50060458;276743268673 -51 50060453;-8106194747177 -51 50060429;404450486145 -47 50060427\
    \x3b3001443469467 -51 50060426;918000374869 -50 50060425;-13356742095437 -51 50060421;-315\
    307229069 -47 50060420;-3695343838025 -49 50060362;4139691453759 -51 50060361;22713005242\
    5 -48 50060357;-1801043587009 -51 50060356;-3920932075491 -51 50060330;4838330880385 -51 5\
    0060329;7134170099901 -51 50060325;-6745425969519 -51 50060324;2730572406993 -50 50060293;\
    -612751882689 -48 50060292;5025052591193 -50 49995085;3983384227295 -51 49995083;-18775020\
    13329 -49 49995082;229549834309 -51 49995053;5643220104971 -51 49995051;-8738773537439 -5\
    1 49995050;-5037889003353 -51 49995049;4057014956287 -51 49994986;12242143515685 -51 49994\
    985;11553989368707 -51 49994925;12502687856579 -51 49994923;12687586354087 -51 49994922;-3\
    068420339849 -50 49994921;-160175631133 -47 49994919;2964652700261 -50 49994917;-232264405\
    299 -47 49994893;5490557850871 -51 49994891;-4221876018769 -51 49994890;-8189409693217 -5\
    1 49994889;-6878455459009 -50 49994887;9964089217547 -51 49994885;-1956807126795 -51 49994\
    884;-3640974302815 -51 49994826;2300504080095 -50 49994825;3105779485455 -51 49994821;2003\
    80253479 -50 49994820;-3768755759915 -49 49994794;-76620217321 -51 49994793;1349104322051 \
    -49 49994789;-2824732931813 -50 49994788;-12081433473773 -51 49994762;-884771117699 -50 49\
    994761;-5071738550639 -51 49994757;4477690147995 -51 49994756;-3293590460807 -51 49992877;\
    -1193573789947 -51 49992875;16840966074533 -51 49992874;-5472949945359 -50 49992869;-17700\
    17947793 -49 49992845;-1584702036119 -50 49992843;547570247299 -47 49992842;-758591266200\
    1 -51 49992841;13105944545885 -51 49992837;4300157127153 -51 49992836;16522445895271 -51 4\
    9992778;-13410798274447 -51 49992777;1528629349179 -51 49992773;-6093940053251 -51 4999277\
    2;151229624187 -49 49992709;294376075705 -47 49992708;8587537252825 -51 49213679;-11217107\
    190547 -51 49213677;-9430760076037 -50 49213676;-9638724096787 -51 49213675;-450255104483\
    5 -50 49213673;-405386245089 -50 49213672;-373972214285 -50 49213671;-1152173382151 -51 49\
    213575;1326561753913 -49 49213512;6170476889635 -51 49213511;7018421042751 -51 49197295;-1\
    1106568402605 -51 49197293;-12230610103111 -51 49197292;-3394152066589 -51 49197291;-17827\
    3866383 -51 49197289;-2267118716269 -49 49197288;2669554159181 -50 49197287;-882004623757 \
    -49 49197128;-1586716024753 -51 49197127;2622140170139 -50 46001325;449848052239 -48 46001\
    322;8403762998005 -51 46001317;-3673318419 -51 46001293;790746183295 -51 46001290;-1111274\
    11159 -50 46001289;-2128828205663 -50 46001285;-2431592234569 -51 46001284;-2335127153999 \
    -51 46001258;-3721878204877 -51 46001257;-11312139404011 -51 46001253;4093562131193 -51 46\
    001252;-4392435513907 -51 46001194;-371514342191 -47 46001193;-403242303227 -47 46001189;-\
    11545013602811 -51 46001188;13589808119725 -51 46001157;-2894338671375 -50 46001156;102629\
    00122749 -51 45935949;1125498417129 -49 45935946;6005247719439 -51 45935917;1295348383914\
    5 -51 45935914;-3137404819579 -50 45935913;305330510343 -48 45935882;688053270169 -50 4593\
    5881;12172102341441 -51 45935789;1074897154305 -49 45935786;5584654045575 -51 45935785;-27\
    17344649941 -51 45935784;-2575810402081 -49 45935781;2130007799961 -50 45935757;5098570321\
    171 -51 45935754;23350616107 -48 45935753;-2623819696379 -51 45935752;-7594655070701 -51 4\
    5935749;-1443751579285 -50 45935748;8106423221 -48 45935722;-607138120007 -50 45935721;356\
    0781401957 -51 45935717;50615400375 -43 45935716;-928330675913 -50 45935658;1761687934021 \
    -51 45935657;4335538065225 -49 45935653;-3384331599887 -50 45935652;295461274447 -48 45935\
    626;7155948892165 -51 45935625;-187687203279 -46 45935621;-3609536204477 -50 45935620;5605\
    412404163 -50 45933741;6159835119651 -51 45933738;354547610981 -51 45933733;3660662086417 \
    -50 45933679;-1753114059823 -51 45933674;1237391229417 -51 45933673;2013186752105 -51 4593\
    3672;30802203807869 -51 45933669;7603368873419 -51 45933668;-6642263801661 -50 45933667;-2\
    078935735863 -51 45933573;1415593181913 -50 45933571;13658317613973 -51 45595823;-73723382\
    64719 -51 45595819;1542528706065 -50 45595818;276743268673 -51 45595813;-8106194747177 -5\
    1 45595759;404450486145 -47 45595755;3001443469467 -51 45595754;918000374869 -50 45595752;\
    -13356742095437 -51 45595749;-315307229069 -47 45595747;-3920932075491 -51 45595722;483833\
    0880385 -51 45595720;7134170099901 -51 45595717;-6745425969519 -51 45595715;-369534383802\
    5 -49 45595690;4139691453759 -51 45595688;227130052425 -48 45595685;-1801043587009 -51 455\
    95683;2730572406993 -50 45595653;-612751882689 -48 45595651;5025052591193 -50 45067695;-18\
    77502013329 -49 45067693;229549834309 -51 45067631;-8738773537439 -51 45067629;-5037889003\
    353 -51 45067627;11553989368707 -51 45067567;12687586354087 -51 45067565;-3068420339849 -5\
    0 45067563;2964652700261 -50 45067561;-3768755759915 -49 45067533;-76620217321 -51 4506753\
    1;1349104322051 -49 45067529;-232264405299 -47 45067503;-4221876018769 -51 45067501;-81894\
    09693217 -51 45067499;9964089217547 -51 45067497;-2824732931813 -50 45067496;-195680712679\
    5 -51 45067495;-12081433473773 -51 45067469;-884771117699 -50 45067467;-5071738550639 -51 \
    45067465;4477690147995 -51 45067463;3983384227295 -51 45067373;5643220104971 -51 45067371;\
    12502687856579 -51 45067369;5490557850871 -51 45067367;4057014956287 -51 45067309;12242143\
    515685 -51 45067307;-160175631133 -47 45067305;-6878455459009 -50 45067303;-3640974302815 \
    -51 45067277;2300504080095 -50 45067275;3105779485455 -51 45067273;200380253479 -50 450672\
    71;2622140170139 -50 43498671;449848052239 -48 43498666;8403762998005 -51 43498661;-367331\
    8419 -51 43498575;-900422332653 -49 43498570;-371514342191 -47 43498568;-111127411159 -50 \
    43498567;-5354766631479 -50 43498565;-11545013602811 -51 43498563;-2431592234569 -51 43498\
    562;-2335127153999 -51 43498538;-3721878204877 -51 43498535;-11312139404011 -51 43498533;4\
    093562131193 -51 43498530;13589808119725 -51 43498501;-2894338671375 -50 43498498;10262900\
    122749 -51 43236687;1125498417129 -49 43236682;6005247719439 -51 43236591;12953483839145 -\
    51 43236586;-3137404819579 -50 43236583;305330510343 -48 43236554;688053270169 -50 4323655\
    1;12172102341441 -51 43236527;1074897154305 -49 43236522;5584654045575 -51 43236519;-27173\
    44649941 -51 43236518;-2575810402081 -49 43236517;-928330675913 -50 43236458;176168793402\
    1 -51 43236455;4335538065225 -49 43236453;2130007799961 -50 43236431;5098570321171 -51 432\
    36426;23350616107 -48 43236423;-2623819696379 -51 43236422;-7594655070701 -51 43236421;-33\
    84331599887 -50 43236419;-1443751579285 -50 43236418;8106423221 -48 43236394;-60713812000\
    7 -50 43236391;3560781401957 -51 43236389;50615400375 -43 43236386;295461274447 -48 432363\
    62;7155948892165 -51 43236359;-187687203279 -46 43236357;-3609536204477 -50 43236354;85025\
    15789463 -51 41671819;13248451580185 -51 41671818;-536751944161 -50 41671817;727536321087 \
    -49 41671813;-9240722038315 -51 41671812;-1966901701951 -49 41671721;14475640888629 -51 41\
    671716;373945661241 -47 41671684;1500540492855 -50 41540907;-1669628802075 -50 41540906;-2\
    919084198407 -51 41540905;11156007867519 -51 41540809;-1684818691601 -49 41540747;76738683\
    83309 -50 41540746;-3084546111237 -49 41540745;3339412242479 -50 41540742;-3334944927699 -\
    50 41540741;-1592420861631 -48 41540740;-3507532101505 -49 41540681;-1988288069915 -49 415\
    40676;-991094536757 -50 41540649;1127942647979 -49 41540644;-433264427181 -49 41540617;-15\
    50856466939 -51 41540612;1850468679347 -49 41536651;4947096633797 -51 41536650;46954636311\
    9 -46 41536649;9777210854441 -51 41536645;29262233766277 -52 41536644;1496403222983 -51 41\
    536553;16840966074533 -51 40622479;-5472949945359 -50 40622476;151229624187 -49 40622444;-\
    3293590460807 -51 40622380;547570247299 -47 40622287;13105944545885 -51 40622284;294376075\
    705 -47 40622283;-1770017947793 -49 40622281;-7585912662001 -51 40622279;4300157127153 -5\
    1 40622278;-1193573789947 -51 40622220;-1584702036119 -50 40622214;16522445895271 -51 4062\
    2127;1528629349179 -51 40622124;-13410798274447 -51 40622119;-6093940053251 -51 40622118;6\
    159835119651 -51 40606095;354547610981 -51 40606092;-2078935735863 -51 40606060;5605412404\
    163 -50 40605868;-1753114059823 -51 40605743;30802203807869 -51 40605740;1415593181913 -5\
    0 40605739;1237391229417 -51 40605735;7603368873419 -51 40605734;3660662086417 -50 4060573\
    3;2013186752105 -51 40605730;-6642263801661 -50 40605729;8502515789463 -51 8117387;1324845\
    1580185 -51 8117386;-536751944161 -50 8117385;727536321087 -49 8117381;-9240722038315 -51 \
    8117380;-84827246999 -47 8117321;4897088699027 -50 8117316;-1627592713955 -49 8117289;4681\
    463490575 -51 8117284;373945661241 -47 8117252;-1669628802075 -50 7327084;-2919084198407 -\
    51 7327083;-3507532101505 -49 7327019;7673868383309 -50 7326956;-3084546111237 -49 7326955\
    \x3b-1988288069915 -49 7326953;-3334944927699 -50 7326952;-1592420861631 -48 7326951;-4332\
    64427181 -49 7326923;-1550856466939 -51 7326919;1500540492855 -50 7326859;-1684818691601 -\
    49 7326855;11156007867519 -51 7326763;3339412242479 -50 7326759;-991094536757 -50 7326731;\
    1127942647979 -49 7326727;4947096633797 -51 6802668;469546363119 -46 6802667;977721085444\
    1 -51 6802664;29262233766277 -52 6802663;1850468679347 -49 6802567;1496403222983 -51 68024\
    43;638772105323 -51 27023648829211136;1016005140273 -49 27023648829210625;-9785868192251 -\
    51 27023648827113984;3819000295799 -50 27023648827113480;-167744463325 -50 270236488271134\
    73;1742055245727 -49 27023648820822528;-5507036301801 -51 27023648820822017;-114697991228\
    1 -49 27023648818724872;10010264559853 -51 27023648818724865;1371978676289 -50 27023648692\
    896256;-17064305471229 -51 27023648692895752;-1038479448273 -51 27023648692895745;-4788802\
    282573 -50 27023648684507144;7688756668121 -51 27023648684507137;-12736282021 -46 27023648\
    617398280;-115229408181 -51 27023648617398273"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 51 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ)
    orbit (51 : Fin 339) 51 288 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (51 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (51 : Fin 339) 51 64 224 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (51 : Fin
      339) 115 64 160 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (51 : Fin
      339) 179 64 96 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (51 : Fin
      339) 243 64 32 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 51 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 51 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows051Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows052Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 52 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "12264849900845 -51 2189;32409\
    52659137 -49 2190;-5999241880011 -50 1855;402455315875 -47 2025;-6778455512841 -50 2195;-2\
    30296753245 -49 2196;-347516025163 -48 2193;10665334465393 -51 2194;-937855288121 -48 2197\
    \x3b22481401807 -50 2198;-2449632765791 -51 2199;853716699211 -51 2201;-5705383388105 -51 \
    2200;3464414908505 -51 2202;5902215067413 -51 2203;823061864289 -51 2205;2013297994821 -5\
    1 2204;-644167959583 -50 2206;129859736539 -48 2207;10572742855065 -51 2208;619426988837 -\
    48 2210;17494620835707 -51 2209;718947184397 -51 2211;3447683444717 -49 2213;-551974458692\
    5 -51 2212;148264692585 -48 2214;5514959491481 -50 2215;3950494510663 -51 2216;31699543803\
    31 -50 2217;710578783213 -49 2219;6236195787041 -51 2218;-908093169967 -50 2220;7144964157\
    435 -51 2221;-9922221187785 -51 2223;-5329719307953 -51 2222;-3825209851 -43 2224;-4697414\
    773215 -51 2225;-4754051204491 -51 1674;2272521683357 -51 1773;615298527449 -49 2228;-2894\
    31152457 -51 2303;-8230117999027 -50 1884;-11547520507229 -51 2053;-5129302769777 -51 2304\
    \x3b-1479325957145 -51 2305;-172874941673 -51 2232;-6451657821533 -51 2306;5491888642985 -\
    51 1890;4761630052393 -50 2058;-8252531821385 -51 2307;3870189840965 -51 2308;-96400678624\
    3 -49 2309;-692032268015 -49 2310;689935824599 -48 2311;6331225937251 -51 2313;-1170926053\
    2839 -51 2312;6053455889817 -51 2314;-2645283359663 -51 2315;-729678230371 -51 2317;581549\
    567521 -47 2316;654479751479 -50 2318;-3521905187979 -51 2319;-314964936809 -49 2320;58940\
    47872107 -51 2322"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (52 : Fin 339) 52 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (52 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (52 : Fin 339)) 4503599627370496 true 52 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-2518109489885 -50 2321;-38256762\
    0719 -48 2323;3647369918203 -51 2325;-3340004602153 -51 2324;-2301878849371 -49 2326;-10357661\
    09759 -49 2327;391646821757 -50 2328;3849679386451 -50 2329;-3141470412273 -51 2331;9277479177\
    925 -50 2330;-1036659030013 -48 2332;2335451756853 -51 2333;-1113592606299 -51 2335;-250541260\
    9079 -50 2334;-666016816989 -48 2336;-3872667341425 -51 2337;155576065899 -46 2338;82924179009\
    03 -51 2339;-3657245234691 -51 2341;4855630171007 -51 2340;-5371701137849 -50 2342;31562901979\
    7 -51 2344;-9780432300851 -51 2343;-358975939497 -46 2345;377809824693 -50 2346;1646773085625 \
    -49 2347;-1883914890139 -51 2348;-65964246723 -47 2350;816588032963 -49 2349;-523018607459 -5\
    1 2351;1814453269523 -50 2352;-15036808958239 -51 2354;1622094922589 -50 2353;-1167335409191 -\
    50 2355;-2546982952939 -50 2356;-8547847114043 -51 2357;-107898849533 -50 2358;-1129728466533 \
    -50 2360;-5363502248321 -51 2359;-1120912395169 -48 2361;-1712009726077 -50 2363;-526771081792\
    1 -51 2362;-11778637994517 -51 2364;-232308786461 -49 2365;-3262436987487 -50 2366;17853869481\
    53 -50 2367;-2159542331631 -51 2368;1766778787545 -50 2370;-1410570721937 -49 2369;10265979456\
    305 -51 2371;-1607487824165 -50 2372;65166018517 -46 2374;6614341942243 -51 2373;139607114837 \
    -48 2375;149882795869 -46 2376;3333128897439 -51 2377;217992402941 -50 1670;8944991057935 -51 \
    1769;-3419577102637 -51 2226;1260335361035 -50 2227;172557722353 -47 2228;-3604419029151 -51 2\
    229;3302435815761 -50 1880;897444382325 -49 2050"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (52 : Fin 339) 116 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (52 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (52 : Fin 339)) 4503599627370496 true 116 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "42957984601 -46 2230;20314554063\
    1 -47 2231;3837304875 -44 2232;-6478812856969 -51 2233;3723644282727 -50 1886;-1552874197313 -\
    48 2055;207189744193 -50 2234;2310458010567 -50 2235;-2059361780445 -51 2236;3756033158507 -5\
    1 2238;10652907459571 -51 2237;689874476103 -48 2239;1140513290841 -49 2240;733720926959 -50 2\
    242;5076187623589 -51 2241;-6450839981443 -51 2243;-2139954655293 -50 2244;-2686637001805 -50 \
    2245;2654660990863 -51 2247;1840987360659 -51 2246;1150910489931 -48 2248;-476431018851 -50 22\
    50;-460376660605 -48 2249;-3295837382083 -49 2251;-5351472407225 -51 2252;4794887673267 -50 22\
    53;821743734491 -49 2254;-2870445240861 -50 2256;2128651955637 -50 2255;951525625099 -50 2257;\
    8313977054995 -51 2258;-192998454595 -49 2260;52061719431 -45 2259;-68816862183 -47 2261;76674\
    48055525 -51 2262;-440404464097 -51 2263;1775930343447 -48 2264;6538152146219 -51 2266;2685882\
    038945 -50 2265;-133955441297 -49 2267;3969066248215 -50 2269;-9356230889665 -51 2268;60065307\
    7693 -48 2270;-3168266397473 -49 2271;2903276103965 -51 2272;-1120086201023 -49 2273;643429543\
    143 -51 2275;4971315942271 -50 2274;-89313717101 -50 2276;-2946922815771 -50 2277;35999911259 \
    -46 2279;8910946926813 -51 2278;6540348605933 -51 2280;2174746731529 -51 2281;-11825416453193 \
    -51 2282;773868374557 -51 2283;-4708422757025 -51 2285;-1055958335441 -51 2284;595275025459 -4\
    9 2286;-3308236366197 -50 2288;-8353853297809 -51 2287;-12036774265941 -51 2289;-237194528466\
    7 -48 2290;8168553507283 -51 2291"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (52 : Fin 339) 180 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (52 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (52 : Fin 339)) 4503599627370496 true 180 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-9314932464751 -51 2292;42816\
    6864951 -47 2293;-2532239686313 -51 2295;-1064297689321 -49 2294;4939052691111 -51 2296;-7\
    530276239661 -51 2297;-12240976520279 -51 2299;-15841343478131 -51 2298;1310038615217 -51 \
    2300;-2663177033503 -50 2301;4844061084117 -51 2302;3727204068245 -50 2378;-5318172798677 \
    -51 2379;2138288372179 -50 2381;325813439135 -49 2380;-1846868048465 -49 2382;-85891987715\
    51 -51 2384;-270907086031 -51 2383;-17589437788061 -51 2386;-770809452823 -47 2385;-667704\
    9449159 -51 2387;2507475587091 -49 2388;-13632478690475 -51 2390;-5453781700455 -51 2389;-\
    859302436027 -51 2391;-4887618260729 -51 2392;713405065863 -51 2394;-54216461351 -48 2393;\
    2696107958159 -50 2396;3010058887027 -51 2395;752260565461 -51 2397;-737297454725 -50 2398\
    \x3b-383454091389 -48 2400;3804482940455 -51 2399;821040537801 -51 2401;-330157721513 -49 \
    2403;316655136467 -51 2402;4729698774977 -51 2404;-189913951817 -46 2406;-1083123960531 -5\
    1 2405;4596894219859 -50 2407;-805727357357 -51 2408;11963884059231 -51 2410;453577092978\
    5 -50 2409;-920704546011 -51 2411;4714904152269 -51 2412;1263487233269 -49 2414;2802752943\
    121 -51 2413;-5836579102597 -50 2415;-3169538489805 -51 2417;-1268958011083 -48 2416;76158\
    85668149 -51 2418;4309500150113 -51 2419;-4009654613937 -51 2421;3747235406137 -50 2420;82\
    8694171395 -49 2422;-3508525989697 -51 2424;224670882955 -48 2423;-1019117979971 -50 2425;\
    4111184426911 -50 2427;-23882571757 -46 2426;961925132323 -50 2428;1263003835537 -51 2429;\
    3858231045043 -50 2431"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (52 : Fin 339) 244 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (52 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (52 : Fin 339)) 4503599627370496 true 244 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-71610393463 -50 2430;-1282056910\
    551 -48 2432;-981753156637 -51 2433;3231813725407 -49 2435;3901273250063 -50 2434;-10733867465\
    91 -49 2436;689925608105 -50 2438;4271597727231 -50 2437;689657713859 -50 2439;9426904130899 -\
    51 2440;-1502895150307 -51 2442;2040143330107 -50 2441;-2340247305153 -51 2443;-1063288829011 \
    -51 2445;5435854395571 -51 2444;946697167765 -50 2446;1490472299335 -49 2447;1607552523597 -4\
    9 2449;4434529308057 -51 2448;397690031757 -51 2450;-4617800987289 -50 2451;-12937544275751 -5\
    1 2453;-1444884382321 -51 2452;-17491800221467 -51 2454;-3856354627227 -51 2455;-905216185655 \
    -51 2457;13117601965 -44 2456;634429629567 -48 2458;-8844458138033 -51 2459;2413815161407 -50 \
    2461;8503272657247 -51 2460"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (52 : Fin 339) 308 31 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (52 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (52 : Fin 339)) 4503599627370496 true 308 31 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "2413815161407 -50 2461;85\
    03272657247 -51 2460;-8844458138033 -51 2459;634429629567 -48 2458;-905216185655 -51 2457;\
    13117601965 -44 2456;-3856354627227 -51 2455;-17491800221467 -51 2454;-12937544275751 -51 \
    2453;-1444884382321 -51 2452;-4617800987289 -50 2451;397690031757 -51 2450;1607552523597 -\
    49 2449;4434529308057 -51 2448;1490472299335 -49 2447;946697167765 -50 2446;-106328882901\
    1 -51 2445;5435854395571 -51 2444;-2340247305153 -51 2443;-1502895150307 -51 2442;20401433\
    30107 -50 2441;9426904130899 -51 2440;689657713859 -50 2439;689925608105 -50 2438;42715977\
    27231 -50 2437;-1073386746591 -49 2436;3231813725407 -49 2435;3901273250063 -50 2434;-9817\
    53156637 -51 2433;-1282056910551 -48 2432;3858231045043 -50 2431;-71610393463 -50 2430;126\
    3003835537 -51 2429;961925132323 -50 2428;4111184426911 -50 2427;-23882571757 -46 2426;-10\
    19117979971 -50 2425;-3508525989697 -51 2424;224670882955 -48 2423;828694171395 -49 2422;-\
    4009654613937 -51 2421;3747235406137 -50 2420;4309500150113 -51 2419;7615885668149 -51 241\
    8;-3169538489805 -51 2417;-1268958011083 -48 2416;-5836579102597 -50 2415;1263487233269 -4\
    9 2414;2802752943121 -51 2413;4714904152269 -51 2412;-920704546011 -51 2411;1196388405923\
    1 -51 2410;4535770929785 -50 2409;-805727357357 -51 2408;4596894219859 -50 2407;-189913951\
    817 -46 2406;-1083123960531 -51 2405;4729698774977 -51 2404;-330157721513 -49 2403;3166551\
    36467 -51 2402;821040537801 -51 2401;-383454091389 -48 2400;3804482940455 -51 2399;-737297\
    454725 -50 2398;752260565461 -51 2397;2696107958159 -50 2396;3010058887027 -51 2395;713405\
    065863 -51 2394;-54216461351 -48 2393;-4887618260729 -51 2392;-859302436027 -51 2391;-1363\
    2478690475 -51 2390;-5453781700455 -51 2389;2507475587091 -49 2388;-6677049449159 -51 2387\
    \x3b-17589437788061 -51 2386;-770809452823 -47 2385;-8589198771551 -51 2384;-270907086031 \
    -51 2383;-1846868048465 -49 2382;2138288372179 -50 2381;325813439135 -49 2380;-53181727986\
    77 -51 2379;3727204068245 -50 2378;3333128897439 -51 2377;149882795869 -46 2376;1396071148\
    37 -48 2375;65166018517 -46 2374;6614341942243 -51 2373;-1607487824165 -50 2372;1026597945\
    6305 -51 2371;1766778787545 -50 2370;-1410570721937 -49 2369;-2159542331631 -51 2368;17853\
    86948153 -50 2367;-3262436987487 -50 2366;-232308786461 -49 2365;-11778637994517 -51 2364;\
    -1712009726077 -50 2363;-5267710817921 -51 2362;-1120912395169 -48 2361;-1129728466533 -5\
    0 2360;-5363502248321 -51 2359;-107898849533 -50 2358;-8547847114043 -51 2357;-25469829529\
    39 -50 2356;-1167335409191 -50 2355;-15036808958239 -51 2354;1622094922589 -50 2353;181445\
    3269523 -50 2352;-523018607459 -51 2351;-65964246723 -47 2350;816588032963 -49 2349;-18839\
    14890139 -51 2348;1646773085625 -49 2347;377809824693 -50 2346;-358975939497 -46 2345;3156\
    29019797 -51 2344;-9780432300851 -51 2343;-5371701137849 -50 2342;-3657245234691 -51 2341;\
    4855630171007 -51 2340;8292417900903 -51 2339;155576065899 -46 2338;-3872667341425 -51 233\
    7;-666016816989 -48 2336;-1113592606299 -51 2335;-2505412609079 -50 2334;2335451756853 -5\
    1 2333;-1036659030013 -48 2332;-3141470412273 -51 2331;9277479177925 -50 2330;384967938645\
    1 -50 2329;391646821757 -50 2328;-1035766109759 -49 2327;-2301878849371 -49 2326;364736991\
    8203 -51 2325;-3340004602153 -51 2324;-382567620719 -48 2323;5894047872107 -51 2322;-25181\
    09489885 -50 2321;-314964936809 -49 2320;-3521905187979 -51 2319;654479751479 -50 2318;-72\
    9678230371 -51 2317;581549567521 -47 2316;-2645283359663 -51 2315;6053455889817 -51 2314;6\
    331225937251 -51 2313;-11709260532839 -51 2312;689935824599 -48 2311;-692032268015 -49 231\
    0;-964006786243 -49 2309;3870189840965 -51 2308;-8252531821385 -51 2307;-6451657821533 -5\
    1 2306;-1479325957145 -51 2305;-5129302769777 -51 2304;-289431152457 -51 2303;484406108411\
    7 -51 2302;-2663177033503 -50 2301;1310038615217 -51 2300;-12240976520279 -51 2299;-158413\
    43478131 -51 2298;-7530276239661 -51 2297;4939052691111 -51 2296;-2532239686313 -51 2295;-\
    1064297689321 -49 2294;428166864951 -47 2293;-9314932464751 -51 2292;8168553507283 -51 229\
    1;-2371945284667 -48 2290;-12036774265941 -51 2289;-3308236366197 -50 2288;-8353853297809 \
    -51 2287;595275025459 -49 2286;-4708422757025 -51 2285;-1055958335441 -51 2284;77386837455\
    7 -51 2283;-11825416453193 -51 2282;2174746731529 -51 2281;6540348605933 -51 2280;35999911\
    259 -46 2279;8910946926813 -51 2278;-2946922815771 -50 2277;-89313717101 -50 2276;64342954\
    3143 -51 2275;4971315942271 -50 2274;-1120086201023 -49 2273;2903276103965 -51 2272;-31682\
    66397473 -49 2271;600653077693 -48 2270;3969066248215 -50 2269;-9356230889665 -51 2268;-13\
    3955441297 -49 2267;6538152146219 -51 2266;2685882038945 -50 2265;1775930343447 -48 2264;-\
    440404464097 -51 2263;7667448055525 -51 2262;-68816862183 -47 2261;-192998454595 -49 2260;\
    52061719431 -45 2259;8313977054995 -51 2258;951525625099 -50 2257;-2870445240861 -50 2256;\
    2128651955637 -50 2255;821743734491 -49 2254;4794887673267 -50 2253;-5351472407225 -51 225\
    2;-3295837382083 -49 2251;-476431018851 -50 2250;-460376660605 -48 2249;1150910489931 -48 \
    2248;2654660990863 -51 2247;1840987360659 -51 2246;-2686637001805 -50 2245;-2139954655293 \
    -50 2244;-6450839981443 -51 2243;733720926959 -50 2242;5076187623589 -51 2241;114051329084\
    1 -49 2240;689874476103 -48 2239;3756033158507 -51 2238;10652907459571 -51 2237;-205936178\
    0445 -51 2236;2310458010567 -50 2235;207189744193 -50 2234;-6478812856969 -51 2233;3183000\
    82327 -51 2232;203145540631 -47 2231;42957984601 -46 2230;-3604419029151 -51 2229;13055294\
    16861 -49 2228;1260335361035 -50 2227;-3419577102637 -51 2226;-4697414773215 -51 2225;-382\
    5209851 -43 2224;-9922221187785 -51 2223;-5329719307953 -51 2222;7144964157435 -51 2221;-9\
    08093169967 -50 2220;710578783213 -49 2219;6236195787041 -51 2218;3169954380331 -50 2217;3\
    950494510663 -51 2216;5514959491481 -50 2215;148264692585 -48 2214;3447683444717 -49 2213;\
    -5519744586925 -51 2212;718947184397 -51 2211;619426988837 -48 2210;17494620835707 -51 220\
    9;10572742855065 -51 2208;129859736539 -48 2207;-644167959583 -50 2206;823061864289 -51 22\
    05;2013297994821 -51 2204;5902215067413 -51 2203;3464414908505 -51 2202;853716699211 -51 2\
    201;-5705383388105 -51 2200;-2449632765791 -51 2199;22481401807 -50 2198;-937855288121 -4\
    8 2197;-230296753245 -49 2196;-6778455512841 -50 2195;10665334465393 -51 2194;-34751602516\
    3 -48 2193;3240952659137 -49 2190;12264849900845 -51 2189;4761630052393 -50 2058;-15528741\
    97313 -48 2055;-11547520507229 -51 2053;897444382325 -49 2050;402455315875 -47 2025;549188\
    8642985 -51 1890;3723644282727 -50 1886;-8230117999027 -50 1884;3302435815761 -50 1880;-59\
    99241880011 -50 1855;2272521683357 -51 1773;8944991057935 -51 1769;-4754051204491 -51 1674\
    \x3b217992402941 -50 1670"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-3175203191315 -49 27030391858659336;\
    3922414137159 -51 27030391858659329;10182325708767 -51 27030391856562177;-4617800987289 -5\
    0 27030391850270728;-12937544275751 -51 27030391850270721;-1444884382321 -51 2703039184817\
    3569;634429629567 -48 27030391728635905;-8547055094855 -50 27030391713955841;149047229933\
    5 -49 27030323413909512;1607552523597 -49 27030323413909505;4434529308057 -51 270303234118\
    12353;9426904130899 -51 27030323407618056;-1502895150307 -51 27030323407618049;20401433301\
    07 -50 27030323405520897;-2340247305153 -51 27030323139182656;-5275300143001 -51 270303231\
    39182600;13243817288827 -51 27030323139182593;21781596350159 -51 27030323137085441;1263003\
    835537 -51 27030323130793992;3858231045043 -50 27030323130793985;-71610393463 -50 27030323\
    128696833;946697167765 -50 27030323009159169;689657713859 -50 27030323002867713;-416630250\
    9881 -50 27030322994479105;-1019117979971 -50 27030318850506760;4111184426911 -50 27030318\
    850506753;-23882571757 -46 27030318848409601;828694171395 -49 27030318844215304;-350852598\
    9697 -51 27030318844215297;224670882955 -48 27030318842118145;4309500150113 -51 2703031883\
    5826696;-4009654613937 -51 27030318835826689;3747235406137 -50 27030318833729537;761588566\
    8149 -51 27030318699511809;149882795869 -46 27025993950560320;3333128897439 -51 2702599395\
    0560264;6614341942243 -51 27025993948463112;-1410570721937 -49 27025993940074504;-26631770\
    33503 -50 27025993818439688;-3169538489805 -51 27025993818439681;4844061084117 -51 2702599\
    3816342536;-1268958011083 -48 27025993816342529;-1607487824165 -50 27025993814245440;-1015\
    5663927735 -51 27025993814245384;4714904152269 -51 27025993814245377;-7530276239661 -51 27\
    025993812148232;1263487233269 -49 27025993812148225;-15841343478131 -51 27025993810051080;\
    2802752943121 -51 27025993810051073;-2159542331631 -51 27025993805856832;1001317888777 -5\
    1 27025993805856776;-805727357357 -51 27025993805856769;428166864951 -47 27025993803759624\
    \x3b11963884059231 -51 27025993803759617;-1064297689321 -49 27025993801662472;453577092978\
    5 -50 27025993801662465;139607114837 -48 27025993747136520;1310038615217 -51 2702599374294\
    2216;-5836579102597 -50 27025993742942209;10265979456305 -51 27025993738747912;49390526911\
    11 -51 27025993734553608;-920704546011 -51 27025993734553601;1785386948153 -50 27025993671\
    639048;-9314932464751 -51 27025993667444744;4596894219859 -50 27025993667444737;-232308786\
    461 -49 27025925499519040;-3262436987487 -50 27025925499518984;-5363502248321 -51 27025925\
    497421832;-2371945284667 -48 27025925367398408;-189913951817 -46 27025925367398401;8168553\
    507283 -51 27025925365301256;-1083123960531 -51 27025925365301249;-107898849533 -50 270259\
    25363204160;-6967879690091 -51 27025925363204104;-737297454725 -50 27025925363204097;77386\
    8374557 -51 27025925361106952;-383454091389 -48 27025925361106945;-1055958335441 -51 27025\
    925359009800;3804482940455 -51 27025925359009793;-1167335409191 -50 27025925231083584;-254\
    6982952939 -50 27025925231083528;-2023520972743 -51 27025925228986376;1814453269523 -50 27\
    025925224792128;-21653281690633 -51 27025925224792072;821040537801 -51 27025925224792065;8\
    16588032963 -49 27025925220597768;6540348605933 -51 27025925098962952;2696107958159 -50 27\
    025925098962945;2174746731529 -51 27025925096865800;3010058887027 -51 27025925096865793;-1\
    120912395169 -48 27025925094768704;-1136011145933 -50 27025925094768648;-4887618260729 -5\
    1 27025925094768641;595275025459 -49 27025925092671552;-2946922815771 -50 2702592509267149\
    6;-607225820189 -51 27025925092671489;139273407251 -49 27025925090574344;-117076554341 -5\
    1 27025925090574337;-1883914890139 -51 27025925086380096;-411998404425 -51 270259250863800\
    40;2507475587091 -49 27025925086380033;-1120086201023 -49 27025925084282888;-1363247869047\
    5 -51 27025925084282881;4971315942271 -50 27025925082185736;-5453781700455 -51 27025925082\
    185729;-11778637994517 -51 27025925027659784;-12036774265941 -51 27025925023465480;4729698\
    774977 -51 27025925023465473;-523018607459 -51 27025925019271176;-89313717101 -50 27025925\
    015076872;-859302436027 -51 27025925015076865;-8547847114043 -51 27025924960550920;-118254\
    16453193 -51 27025924956356616;752260565461 -51 27025924956356609;1646773085625 -49 270259\
    24952162312;2903276103965 -51 27025924947968008;-6677049449159 -51 27025924947968001;-3589\
    75939497 -46 27025920936116288;377809824693 -50 27025920936116232;-9780432300851 -51 27025\
    920934019080;4855630171007 -51 27025920925630472;600653077693 -48 27025920803995656;-17589\
    437788061 -51 27025920803995649;-3168266397473 -49 27025920801898504;-770809452823 -47 270\
    25920801898497;-5371701137849 -50 27025920799801408;8253761516227 -51 27025920799801352;-1\
    846868048465 -49 27025920799801345;-133955441297 -49 27025920797704200;-8589198771551 -51 \
    27025920797704193;-9356230889665 -51 27025920795607048;-270907086031 -51 27025920795607041\
    \x3b8292417900903 -51 27025920791412800;360113363941 -48 27025920791412744;-5318172798677 \
    -51 27025920791412737;1775930343447 -48 27025920789315592;2138288372179 -50 27025920789315\
    585;2685882038945 -50 27025920787218440;325813439135 -49 27025920787218433;155576065899 -4\
    6 27025920657195016;-440404464097 -51 27025920653000712;3727204068245 -50 2702592065300070\
    5;-4697414773215 -51 27023794860195904;-3872667341425 -51 27023794860195841;-992222118778\
    5 -51 27023794858098752;2335451756853 -51 27023794858098689;-5329719307953 -51 27023794856\
    001600;-2505412609079 -50 27023794856001537;710578783213 -49 27023794849710144;38496793864\
    51 -50 27023794849710081;6236195787041 -51 27023794847612992;9277479177925 -50 27023794847\
    612929;7667448055525 -51 27023794725978113;7144964157435 -51 27023794721784320;-382520985\
    1 -43 27023794721783872;8313977054995 -51 27023794721783816;-7213720960591 -51 27023794721\
    783809;-68816862183 -47 27023794719686657;52061719431 -45 27023794717589505;3169954380331 \
    -50 27023794713395712;-908093169967 -50 27023794713395264;821743734491 -49 270237947133952\
    08;-17175633134099 -51 27023794713395201;951525625099 -50 27023794711298049;2128651955637 \
    -50 27023794709200897;3950494510663 -51 27023794646286400;391646821757 -50 270237946462863\
    37;4794887673267 -50 27023794642092033;5514959491481 -50 27023657689678336;-1035766109759 \
    -49 27023657689677825;619426988837 -48 27023657687581184;-314964936809 -49 270236576875806\
    73;17494620835707 -51 27023657685484032;-2518109489885 -50 27023657685483521;-535147240722\
    5 -51 27023657555460097;10572742855065 -51 27023657551266304;-2686637001805 -50 2702365755\
    1265800;4274354431485 -50 27023657551265793;1840987360659 -51 27023657547071489;-644167959\
    583 -50 27023657421242880;654479751479 -50 27023657421242369;14613795643157 -51 2702365741\
    9145728;-382567620719 -48 27023657419145224;-2645283359663 -51 27023657419145217;-43830582\
    4013 -48 27023657417048576;5964788478183 -51 27023657417048065;5902215067413 -51 270236574\
    12854272;1150910489931 -48 27023657412853768;-1682540268073 -51 27023657412853761;85371669\
    9211 -51 27023657410757120;689935824599 -48 27023657410756609;-5705383388105 -51 270236574\
    08659968;-11709260532839 -51 27023657408659457;148264692585 -48 27023657349939712;-2301878\
    849371 -49 27023657349939201;-3295837382083 -49 27023657345744897;3464414908505 -51 270236\
    57341551104;6053455889817 -51 27023657341550593;-6450839981443 -51 27023657287024641;71894\
    7184397 -51 27023657282830848;1140513290841 -49 27023657282830344;5114811772121 -51 270236\
    57282830337;1393174338749 -51 27023657278636033;-2449632765791 -51 27023657274442240;-2059\
    361780445 -51 27023657274441736;5043629547879 -50 27023657274441729;689874476103 -48 27023\
    657272344577;10652907459571 -51 27023657270247425;129859736539 -48 27023657215721984;-3521\
    905187979 -51 27023657215721473;-2139954655293 -50 27023657211527169;22481401807 -50 27023\
    657207333376;-692032268015 -49 27023657207332865;2310458010567 -50 27023657203138561;-9378\
    55288121 -48 27023648831308288;-964006786243 -49 27023648831307777;-230296753245 -49 27023\
    648829211136;-6451657821533 -51 27023648829210625;10665334465393 -51 27023648827113984;387\
    0189840965 -51 27023648827113473;-289431152457 -51 27023648820822017;3240952659137 -49 270\
    23648818725376;-1479325957145 -51 27023648818724865;207189744193 -50 27023648697090049;402\
    455315875 -47 27023648692896256;203145540631 -47 27023648692895752;3044447247817 -51 27023\
    648692895745;-1552874197313 -48 27023648688701441;1260335361035 -50 27023648684507144;-378\
    7984884095 -49 27023648684507137;897444382325 -49 27023648680312833;2272521683357 -51 2702\
    3648617398273;8944991057935 -51 27023648613203969;42957984601 -46 22518270944870472;-59992\
    41880011 -50 22518270944870416;90784198833 -45 22518270944870409;-6778455512841 -50 225182\
    70944870402;3723644282727 -50 22518270942773313;-8252531821385 -51 22518270942773257;-3475\
    16025163 -48 22518270942773250;-3419577102637 -51 22518270938579016;-5619059165305 -50 225\
    18270938578953;3302435815761 -50 22518270936481857;-5129302769777 -51 22518270936481801;12\
    264849900845 -51 22518270936481794;217992402941 -50 22518270869372993;-4754051204491 -51 2\
    2518270869372937"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 52 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ)
    orbit (52 : Fin 339) 52 287 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (52 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (52 : Fin 339) 52 64 223 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (52 : Fin
      339) 116 64 159 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (52 : Fin
      339) 180 64 95 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (52 : Fin
      339) 244 64 31 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 52 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 52 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows052Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource334UpperRows053Count001



open ReplayOrbitCoefficients.Generated.UpperBlock334

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock334.termSlice 53 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "51304575796121 -52 2462;-11284179\
    614865 -51 1856;-2603476805389 -50 2026;-4788512671851 -51 2196;5836736581239 -51 2465;6912899\
    895693 -51 2194;1003527063635 -47 2464;3528637703901 -49 2466;-4254602480599 -50 2467;60495866\
    17841 -51 2468;-7690451578735 -51 2470;-2178515453173 -51 2469;-1902247272853 -51 2471;3096892\
    975487 -50 2472;8944364377219 -50 2474;5653224362331 -51 2473;439205029959 -48 2475;-565833088\
    4697 -51 2476;1789152347161 -48 2477;3476270250141 -50 2479;2368654899331 -49 2478;37021357832\
    23 -50 2480;12221829494819 -51 2482;-775549928915 -50 2481;139822187727 -49 2483;-213714634907\
    7 -49 2484;6249143690317 -51 2485;-7357569274921 -51 2486;9165321170547 -51 2488;1362467135151\
    3 -51 2487;451148000783 -49 2489;-6276536242149 -49 2490;-15957394445043 -51 2492;-32343704049\
    33 -49 2491;499534748969 -50 2493;1876318367917 -50 2494;-10267448463353 -50 1675;179762425124\
    1 -50 1774;493560959091 -46 2229;3712308591183 -51 2496;632386759 -45 1885;1072147459957 -51 2\
    054;-16641892905183 -51 2305;1834494777609 -50 2568;2668475051161 -51 2233;-5685465792543 -51 \
    2498;11964613768605 -51 1891;1889331578251 -51 2059;-13962702778855 -51 2308;1546530305499 -4\
    9 2569;-3342067271503 -50 2570;-583452742191 -47 2571;14527016381599 -51 2572;1133908970099 -4\
    7 2574;172244503225 -48 2573;16534539690559 -51 2575;-4754781971887 -51 2576;-1825342567427 -4\
    8 2578;11680614327085 -51 2577;3737578217405 -50 2579;940005041121 -51 2580;-1102628001749 -5\
    0 2581;1375088986115 -50 2583;-4873104862609 -51 2582"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (53 : Fin 339) 53 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (53 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (53 : Fin 339)) 4503599627370496 true 53 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "18322464902047 -51 2584;247045451\
    469 -47 2586;-3950408669763 -50 2585;-313953799153 -47 2587;-1805563744491 -48 2588;-893244511\
    4877 -51 2589;3230591304343 -51 2590;1184013359071 -48 2592;1243605793177 -47 2591;-2647380952\
    465 -50 2593;-725874229507 -48 2594;-2470660059355 -51 2596;-16718456484973 -51 2595;-17573213\
    017315 -51 2597;2344855533411 -50 2598;-10698443461621 -51 2599;17987419160769 -51 2600;623009\
    358535 -47 2602;9023249453899 -50 2601;-7854696940195 -51 2603;1949474822587 -50 2605;96252495\
    1577 -50 2604;6490807904573 -49 2606;-4661548350273 -51 2607;543181657605 -50 2608;-3112877677\
    621 -51 2609;-7601068611743 -51 2611;5774151719825 -51 2610;-18742794238833 -51 2612;-34728740\
    42723 -49 2613;-2125560197739 -48 2615;54854444445 -46 2614;2161541214837 -51 2616;63027502226\
    73 -51 2617;2353269661309 -50 2618;285067087609 -50 2619;-6683518164929 -51 2621;-213519151686\
    65 -51 2620;-4753238849709 -49 2622;-30084435031 -51 2624;-1067264738389 -49 2623;73445528856\
    5 -49 2625;-901352771467 -49 2626;-2060353129091 -51 2627;13740270780277 -50 2628;-12154170287\
    21 -49 2629;11591271774531 -51 2631;-3716547151289 -50 2630;2229063946245 -50 2632;12259385897\
    393 -51 2633;6617193152763 -50 2635;-1293483968463 -50 2634;-46887512315 -45 2636;-5789142464\
    5 -49 2637;3544532367987 -50 2638;99468071119 -46 1671;4241062114407 -50 1770;-926497002585 -4\
    8 2227;3549266828209 -48 2495;-4203463469 -46 2303;4021429534949 -50 2496;-11296407946037 -51 \
    1881;1706297661595 -49 2051;-147660998283 -47 2231"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (53 : Fin 339) 117 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (53 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (53 : Fin 339)) 4503599627370496 true 117 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-907981277775 -49 2497;-501588918\
    7057 -51 2306;-3323278766249 -49 2498;16845648244005 -51 1887;-16952798906559 -51 2056;-183136\
    34603001 -51 2499;5108731313483 -50 2500;-5896436693897 -51 2501;-15265279967813 -51 2503;1362\
    900720855 -50 2502;969586845065 -48 2504;-3729660647909 -50 2505;44434663369 -48 2507;-7070568\
    09029 -48 2506;2673228087493 -50 2508;-8192570639725 -51 2509;2882004594435 -50 2510;553999882\
    163 -48 2512;9599922801797 -51 2511;-2922055499851 -51 2513;445015311933 -50 2515;-90293489577\
    85 -50 2514;-9734880200859 -50 2516;-1273100249225 -49 2517;1793281245943 -51 2518;80592309593\
    53 -51 2519;-1251990814005 -50 2521;-8767742042309 -51 2520;-1669284845671 -51 2522;-251526070\
    881 -50 2523;-5246080175573 -49 2525;2396441785609 -51 2524;-16797370055025 -50 2526;116556709\
    4281 -48 2527;1196510920921 -49 2528;9890036888121 -50 2529;738165127781 -50 2531;115071133939\
    67 -50 2530;-1949539153493 -51 2532;-5935824624421 -50 2534;-14852648652373 -51 2533;-12849437\
    36795 -51 2535;-4802076770005 -51 2536;-9857977413167 -51 2537;-243427890617 -45 2538;31965579\
    8853 -47 2540;1656904214997 -49 2539;1301574457071 -48 2541;-532210464715 -47 2542;-9153799726\
    489 -51 2544;-400224769949 -49 2543;14491205527313 -51 2545;-114205040397 -49 2546;-5115604606\
    477 -50 2547;585136962869 -47 2548;-136975060649 -45 2550;6616025729375 -51 2549;-133049392757\
    7 -50 2551;-2576146151491 -50 2553;1105273506407 -50 2552;-10347255899305 -51 2554;-2130833431\
    389 -49 2555;-9573731657137 -51 2556;226442214527 -50 2557"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (53 : Fin 339) 181 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (53 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (53 : Fin 339)) 4503599627370496 true 181 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-965259086581 -49 2558;-704401008\
    127 -50 2560;-7116057661935 -51 2559;3893798372421 -50 2561;-3537342634841 -51 2562;-982607473\
    9697 -50 2564;-24970756402719 -51 2563;-13403553389807 -51 2565;-8187914670627 -51 2566;-32227\
    2912591 -49 2567;820638677773 -51 2639;-745599427223 -48 2640;-2299843186033 -49 2642;-6198735\
    665453 -50 2641;267489380831 -49 2643;-1539150543051 -47 2645;-14520841631443 -50 2644;-212858\
    58291563 -51 2647;137418106853 -48 2646;-1918175201781 -50 2648;-212344315651 -46 2649;-255272\
    34396797 -51 2651;-2300396734837 -51 2650;3241725284265 -50 2652;322984349011 -49 2653;-505660\
    2980449 -51 2655;-16001370003731 -51 2654;-4458058961191 -51 2657;458410025789 -49 2656;-12055\
    74587059 -50 2658;4518108547395 -50 2659;-2952342019379 -51 2661;-14425846454229 -51 2660;2020\
    516462493 -50 2662;-387743928815 -48 2664;-652136143759 -49 2663;6068793622571 -51 2665;-62908\
    17031039 -51 2667;1784221254545 -50 2666;5889327754219 -50 2668;-5776892353049 -51 2669;432706\
    4175237 -50 2671;-5732301323291 -51 2670;313887289395 -49 2672;-4951158461149 -50 2673;1322678\
    64039 -47 2675;7004657024153 -51 2674;-966948008163 -49 2676;-9570940277797 -51 2678;222482761\
    507 -49 2677;346500177797 -51 2679;-10796363483799 -51 2680;-15946053272743 -51 2682;778878022\
    6195 -51 2681;12062353574759 -51 2683;-34642897003079 -51 2685;3997263609765 -50 2684;70147836\
    28317 -51 2686;-283390358141 -46 2688;2931545510103 -51 2687;-6632141983587 -51 2689;-32168882\
    29579 -51 2690;-625438708677 -51 2692;-3192796291347 -50 2691"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (53 : Fin 339) 245 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (53 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (53 : Fin 339)) 4503599627370496 true 245 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-10217759693735 -51 2693;11406803\
    886737 -51 2694;8464492168591 -51 2696;3763942876783 -50 2695;-658774740593 -48 2697;260969160\
    0575 -50 2699;8483996679635 -51 2698;3041172253759 -50 2700;6860005182993 -51 2701;61891897256\
    19 -50 2703;-3333264431897 -50 2702;5226912182567 -51 2704;4532723135875 -51 2706;11230591169 \
    -44 2705;-8214335945411 -51 2707;16793606275725 -51 2708;3562319103169 -50 2710;1675768642502\
    3 -51 2709;-3794854961591 -50 2711;409764488939 -51 2712;-9771698796769 -50 2714;967817862616\
    1 -51 2713;-397106656669 -49 2715;13713185335133 -51 2716;-4252889732919 -50 2718;-63911961590\
    87 -51 2717;89122040345 -45 2719;761468132559 -51 2720;-4565332742545 -51 2722;1665813885931 -\
    50 2721"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (53 : Fin 339) 309 30 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block334.matrixQ orbit (53 : Fin 339)
    (ReplaySquareRows.Block334.matrixRow (53 : Fin 339)) 4503599627370496 true 309 30 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-4565332742545 -51 2722;16658\
    13885931 -50 2721;761468132559 -51 2720;89122040345 -45 2719;-4252889732919 -50 2718;-63911961\
    59087 -51 2717;13713185335133 -51 2716;-397106656669 -49 2715;-9771698796769 -50 2714;96781786\
    26161 -51 2713;409764488939 -51 2712;-3794854961591 -50 2711;3562319103169 -50 2710;1675768642\
    5023 -51 2709;16793606275725 -51 2708;-8214335945411 -51 2707;4532723135875 -51 2706;112305911\
    69 -44 2705;5226912182567 -51 2704;6189189725619 -50 2703;-3333264431897 -50 2702;686000518299\
    3 -51 2701;3041172253759 -50 2700;2609691600575 -50 2699;8483996679635 -51 2698;-658774740593 \
    -48 2697;8464492168591 -51 2696;3763942876783 -50 2695;11406803886737 -51 2694;-1021775969373\
    5 -51 2693;-625438708677 -51 2692;-3192796291347 -50 2691;-3216888229579 -51 2690;-66321419835\
    87 -51 2689;-283390358141 -46 2688;2931545510103 -51 2687;7014783628317 -51 2686;-346428970030\
    79 -51 2685;3997263609765 -50 2684;12062353574759 -51 2683;-15946053272743 -51 2682;7788780226\
    195 -51 2681;-10796363483799 -51 2680;346500177797 -51 2679;-9570940277797 -51 2678;2224827615\
    07 -49 2677;-966948008163 -49 2676;132267864039 -47 2675;7004657024153 -51 2674;-495115846114\
    9 -50 2673;313887289395 -49 2672;4327064175237 -50 2671;-5732301323291 -51 2670;-577689235304\
    9 -51 2669;5889327754219 -50 2668;-6290817031039 -51 2667;1784221254545 -50 2666;606879362257\
    1 -51 2665;-387743928815 -48 2664;-652136143759 -49 2663;2020516462493 -50 2662;-295234201937\
    9 -51 2661;-14425846454229 -51 2660;4518108547395 -50 2659;-1205574587059 -50 2658;-4458058961\
    191 -51 2657;458410025789 -49 2656;-5056602980449 -51 2655;-16001370003731 -51 2654;3229843490\
    11 -49 2653;3241725284265 -50 2652;-25527234396797 -51 2651;-2300396734837 -51 2650;-212344315\
    651 -46 2649;-1918175201781 -50 2648;-21285858291563 -51 2647;137418106853 -48 2646;-153915054\
    3051 -47 2645;-14520841631443 -50 2644;267489380831 -49 2643;-2299843186033 -49 2642;-61987356\
    65453 -50 2641;-745599427223 -48 2640;820638677773 -51 2639;3544532367987 -50 2638;-5789142464\
    5 -49 2637;-46887512315 -45 2636;6617193152763 -50 2635;-1293483968463 -50 2634;1225938589739\
    3 -51 2633;2229063946245 -50 2632;11591271774531 -51 2631;-3716547151289 -50 2630;-12154170287\
    21 -49 2629;13740270780277 -50 2628;-2060353129091 -51 2627;-901352771467 -49 2626;73445528856\
    5 -49 2625;-30084435031 -51 2624;-1067264738389 -49 2623;-4753238849709 -49 2622;-668351816492\
    9 -51 2621;-21351915168665 -51 2620;285067087609 -50 2619;2353269661309 -50 2618;630275022267\
    3 -51 2617;2161541214837 -51 2616;-2125560197739 -48 2615;54854444445 -46 2614;-3472874042723 \
    -49 2613;-18742794238833 -51 2612;-7601068611743 -51 2611;5774151719825 -51 2610;-311287767762\
    1 -51 2609;543181657605 -50 2608;-4661548350273 -51 2607;6490807904573 -49 2606;1949474822587 \
    -50 2605;962524951577 -50 2604;-7854696940195 -51 2603;623009358535 -47 2602;9023249453899 -5\
    0 2601;17987419160769 -51 2600;-10698443461621 -51 2599;2344855533411 -50 2598;-1757321301731\
    5 -51 2597;-2470660059355 -51 2596;-16718456484973 -51 2595;-725874229507 -48 2594;-2647380952\
    465 -50 2593;1184013359071 -48 2592;1243605793177 -47 2591;3230591304343 -51 2590;-89324451148\
    77 -51 2589;-1805563744491 -48 2588;-313953799153 -47 2587;247045451469 -47 2586;-395040866976\
    3 -50 2585;18322464902047 -51 2584;1375088986115 -50 2583;-4873104862609 -51 2582;-11026280017\
    49 -50 2581;940005041121 -51 2580;3737578217405 -50 2579;-1825342567427 -48 2578;1168061432708\
    5 -51 2577;-4754781971887 -51 2576;16534539690559 -51 2575;1133908970099 -47 2574;17224450322\
    5 -48 2573;14527016381599 -51 2572;-583452742191 -47 2571;-3342067271503 -50 2570;154653030549\
    9 -49 2569;1834494777609 -50 2568;-322272912591 -49 2567;-8187914670627 -51 2566;-134035533898\
    07 -51 2565;-9826074739697 -50 2564;-24970756402719 -51 2563;-3537342634841 -51 2562;389379837\
    2421 -50 2561;-704401008127 -50 2560;-7116057661935 -51 2559;-965259086581 -49 2558;2264422145\
    27 -50 2557;-9573731657137 -51 2556;-2130833431389 -49 2555;-10347255899305 -51 2554;-25761461\
    51491 -50 2553;1105273506407 -50 2552;-1330493927577 -50 2551;-136975060649 -45 2550;661602572\
    9375 -51 2549;585136962869 -47 2548;-5115604606477 -50 2547;-114205040397 -49 2546;14491205527\
    313 -51 2545;-9153799726489 -51 2544;-400224769949 -49 2543;-532210464715 -47 2542;13015744570\
    71 -48 2541;319655798853 -47 2540;1656904214997 -49 2539;-243427890617 -45 2538;-985797741316\
    7 -51 2537;-4802076770005 -51 2536;-1284943736795 -51 2535;-5935824624421 -50 2534;-1485264865\
    2373 -51 2533;-1949539153493 -51 2532;738165127781 -50 2531;11507113393967 -50 2530;9890036888\
    121 -50 2529;1196510920921 -49 2528;1165567094281 -48 2527;-16797370055025 -50 2526;-524608017\
    5573 -49 2525;2396441785609 -51 2524;-251526070881 -50 2523;-1669284845671 -51 2522;-125199081\
    4005 -50 2521;-8767742042309 -51 2520;8059230959353 -51 2519;1793281245943 -51 2518;-127310024\
    9225 -49 2517;-9734880200859 -50 2516;445015311933 -50 2515;-9029348957785 -50 2514;-292205549\
    9851 -51 2513;553999882163 -48 2512;9599922801797 -51 2511;2882004594435 -50 2510;-81925706397\
    25 -51 2509;2673228087493 -50 2508;44434663369 -48 2507;-707056809029 -48 2506;-3729660647909 \
    -50 2505;969586845065 -48 2504;-15265279967813 -51 2503;1362900720855 -50 2502;-5896436693897 \
    -51 2501;5108731313483 -50 2500;-18313634603001 -51 2499;-18978580857539 -51 2498;-90798127777\
    5 -49 2497;11755167661081 -51 2496;3549266828209 -48 2495;1876318367917 -50 2494;499534748969 \
    -50 2493;-15957394445043 -51 2492;-3234370404933 -49 2491;-6276536242149 -49 2490;45114800078\
    3 -49 2489;9165321170547 -51 2488;13624671351513 -51 2487;-7357569274921 -51 2486;624914369031\
    7 -51 2485;-2137146349077 -49 2484;139822187727 -49 2483;12221829494819 -51 2482;-77554992891\
    5 -50 2481;3702135783223 -50 2480;3476270250141 -50 2479;2368654899331 -49 2478;1789152347161 \
    -48 2477;-5658330884697 -51 2476;439205029959 -48 2475;8944364377219 -50 2474;5653224362331 -5\
    1 2473;3096892975487 -50 2472;-1902247272853 -51 2471;-7690451578735 -51 2470;-2178515453173 -\
    51 2469;6049586617841 -51 2468;-4254602480599 -50 2467;3528637703901 -49 2466;5836736581239 -5\
    1 2465;1003527063635 -47 2464;51304575796121 -52 2462;-13962702778855 -51 2308;-5015889187057 \
    -51 2306;-16641892905183 -51 2305;-4203463469 -46 2303;2668475051161 -51 2233;-147660998283 -4\
    7 2231;493560959091 -46 2229;-926497002585 -48 2227;-4788512671851 -51 2196;6912899895693 -51 \
    2194;1889331578251 -51 2059;-16952798906559 -51 2056;1072147459957 -51 2054;1706297661595 -49 \
    2051;-2603476805389 -50 2026;11964613768605 -51 1891;16845648244005 -51 1887;632386759 -45 188\
    5;-11296407946037 -51 1881;-11284179614865 -51 1856;1797624251241 -50 1774;4241062114407 -50 1\
    770;-10267448463353 -50 1675;99468071119 -46 1671"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-4252889732919 -50 62651694;-639119615908\
    7 -51 62651693;-9771698796769 -50 62651690;9678178626161 -51 62651689;13713185335133 -51 62651\
    629;409764488939 -51 62651625;-3794854961591 -50 62651593;-4565332742545 -51 62651530;16658138\
    85931 -50 62651529;761468132559 -51 62651465;89122040345 -45 62651405;-397106656669 -49 626514\
    01;6189189725619 -50 62649774;-3333264431897 -50 62649773;6860005182993 -51 62649709;649860765\
    2233 -50 62649646;4482700711599 -50 62649645;11406803886737 -51 62649643;-625438708677 -51 626\
    49642;-3192796291347 -50 62649641;5226912182567 -51 62649581;-3216888229579 -51 62649577;30411\
    72253759 -50 62649549;-6632141983587 -51 62649545;3562319103169 -50 62649486;16757686425023 -5\
    1 62649485;2609691600575 -50 62649482;8483996679635 -51 62649481;16793606275725 -51 62649421;-\
    658774740593 -48 62649417;-8214335945411 -51 62649357;-10217759693735 -51 62649353;-3464289700\
    3079 -51 62648622;3997263609765 -50 62648621;-15946053272743 -51 62648618;7788780226195 -51 62\
    648617;12062353574759 -51 62648557;-10796363483799 -51 62648553;346500177797 -51 62648521;-283\
    390358141 -46 62648458;2931545510103 -51 62648457;7014783628317 -51 62648393;132267864039 -47 \
    62647598;7004657024153 -51 62647597;4327064175237 -50 62647594;-5732301323291 -51 62647593;-49\
    51158461149 -50 62647533;-5776892353049 -51 62647529;5889327754219 -50 62647497;-957094027779\
    7 -51 62647434;222482761507 -49 62647433;-966948008163 -49 62647309;313887289395 -49 62647305;\
    -2952342019379 -51 62645678;-14425846454229 -51 62645677;4518108547395 -50 62645613;-815855441\
    0969 -51 62645550;-18609914578767 -51 62645549;322984349011 -49 62645547;-25527234396797 -51 6\
    2645546;-2300396734837 -51 62645545;2020516462493 -50 62645485;-212344315651 -46 62645481;-120\
    5574587059 -50 62645453;-1918175201781 -50 62645449;-6290817031039 -51 62645390;1784221254545 \
    -50 62645389;-4458058961191 -51 62645386;458410025789 -49 62645385;6068793622571 -51 62645261;\
    3241725284265 -50 62645257;-1539150543051 -47 62644526;-14520841631443 -50 62644525;-229984318\
    6033 -49 62644522;-6198735665453 -50 62644521;267489380831 -49 62644461;-745599427223 -48 6264\
    4457;820638677773 -51 62644425;-21285858291563 -51 62644362;137418106853 -48 62644361;-1307111\
    2208383 -51 62643338;-3059568387225 -51 62643337;-9771698796769 -50 62643333;9678178626161 -5\
    1 62643332;3618663366923 -49 62643273;409764488939 -51 62643268;89122040345 -45 62643213;-4589\
    068274929 -50 62643204;3562319103169 -50 62577966;16757686425023 -51 62577965;6189189725619 -5\
    0 62577962;-3333264431897 -50 62577961;16793606275725 -51 62577901;6860005182993 -51 62577897;\
    1138537406601 -47 62577802;17449398102833 -51 62577801;6136605961993 -51 62577799;-62543870867\
    7 -51 62577797;-3192796291347 -50 62577796;5226912182567 -51 62577737;-3216888229579 -51 62577\
    732;-8214335945411 -51 62577677;3041172253759 -50 62577673;-8424950838661 -50 62577668;-957094\
    0277797 -51 60546190;222482761507 -49 60546189;132267864039 -47 60546186;7004657024153 -51 605\
    46185;4327064175237 -50 60546181;-5732301323291 -51 60546180;-4951158461149 -50 60546121;-5776\
    892353049 -51 60546116;-966948008163 -49 60546089;313887289395 -49 60546084;5889327754219 -50 \
    60546052;-6290817031039 -51 60480814;1784221254545 -50 60480813;-2952342019379 -51 60480810;-1\
    4425846454229 -51 60480809;4518108547395 -50 60480745;-4458058961191 -51 60480654;45841002578\
    9 -49 60480653;-8158554410969 -51 60480650;-18609914578767 -51 60480649;322984349011 -49 60480\
    647;-25527234396797 -51 60480645;-2300396734837 -51 60480644;2020516462493 -50 60480585;-21234\
    4315651 -46 60480580;6068793622571 -51 60480553;3241725284265 -50 60480548;-1205574587059 -50 \
    60480521;-1918175201781 -50 60480516;3544532367987 -50 50060461;-57891424645 -49 50060459;-129\
    3483968463 -50 50060458;-3716547151289 -50 50060453;-322272912591 -49 50060429;-8187914670627 \
    -51 50060427;-1604440793467 -49 50060426;-24970756402719 -51 50060425;10182469758277 -51 50060\
    421;-7116057661935 -51 50060420;12259385897393 -51 50060362;-3537342634841 -51 50060361;-12154\
    17028721 -49 50060357;-965259086581 -49 50060356;-46887512315 -45 50060330;-13403553389807 -5\
    1 50060329;2229063946245 -50 50060325;3893798372421 -50 50060324;13740270780277 -50 50060293;2\
    26442214527 -50 50060292;-2060353129091 -51 49995085;-901352771467 -49 49995083;-2135191516866\
    5 -51 49995082;-9573731657137 -51 49995053;-2130833431389 -49 49995051;-15449922046465 -51 499\
    95050;6616025729375 -51 49995049;285067087609 -50 49994986;585136962869 -47 49994985;630275022\
    2673 -51 49994925;2161541214837 -51 49994923;-628429182829 -49 49994922;-11078386942447 -50 49\
    994921;-3472874042723 -49 49994919;5774151719825 -51 49994917;-114205040397 -49 49994893;14491\
    205527313 -51 49994891;-573992760095 -47 49994890;304823966509 -50 49994889;-532210464715 -47 \
    49994887;-2486575830095 -51 49994885;1656904214997 -49 49994884;-4753238849709 -49 49994826;-1\
    330493927577 -50 49994825;-3112877677621 -51 49994821;-243427890617 -45 49994820;734455288565 \
    -49 49994794;-10347255899305 -51 49994793;-18742794238833 -51 49994789;1301574457071 -48 49994\
    788;2353269661309 -50 49994762;-5115604606477 -50 49994761;543181657605 -50 49994757;-98579774\
    13167 -51 49994756;-4661548350273 -51 49992877;6490807904573 -49 49992875;962524951577 -50 499\
    92874;9023249453899 -50 49992869;-4802076770005 -51 49992845;-1284943736795 -51 49992843;-1993\
    174900917 -49 49992842;-14852648652373 -51 49992841;5722239996061 -50 49992837;11507113393967 \
    -50 49992836;-7854696940195 -51 49992778;-1949539153493 -51 49992777;17987419160769 -51 499927\
    73;9890036888121 -50 49992772;-10698443461621 -51 49992709;1196510920921 -49 49992708;34650017\
    7797 -51 49213679;-283390358141 -46 49213677;-34642897003079 -51 49213676;-15946053272743 -51 \
    49213675;2931545510103 -51 49213673;3997263609765 -50 49213672;7788780226195 -51 49213671;7014\
    783628317 -51 49213575;12062353574759 -51 49213512;-10796363483799 -51 49213511;820638677773 -\
    51 49197295;-21285858291563 -51 49197293;-1539150543051 -47 49197292;-2299843186033 -49 491972\
    91;137418106853 -48 49197289;-14520841631443 -50 49197288;-6198735665453 -50 49197287;26748938\
    0831 -49 49197128;-745599427223 -48 49197127;2344855533411 -50 46001325;-16718456484973 -51 46\
    001322;1243605793177 -47 46001317;1165567094281 -48 46001293;-23454980761647 -51 46001290;2396\
    441785609 -51 46001289;3484062622279 -50 46001285;-8767742042309 -51 46001284;-725874229507 -4\
    8 46001258;-251526070881 -50 46001257;3230591304343 -51 46001253;8059230959353 -51 46001252;-1\
    7573213017315 -51 46001194;-16797370055025 -50 46001193;-2647380952465 -50 46001189;-166928484\
    5671 -51 46001188;-8932445114877 -51 46001157;1793281245943 -51 46001156;-1805563744491 -48 45\
    935949;-4873104862609 -51 45935946;-1273100249225 -49 45935917;3591088514767 -50 45935914;9599\
    922801797 -51 45935913;-1102628001749 -50 45935882;2882004594435 -50 45935881;3737578217405 -5\
    0 45935789;3779796987559 -51 45935786;-6856354957775 -50 45935785;-4754781971887 -51 45935784;\
    172244503225 -48 45935781;2673228087493 -50 45935757;538525566307 -48 45935754;-1185757619390\
    1 -50 45935753;-3729660647909 -50 45935752;2877263553771 -51 45935749;1362900720855 -50 459357\
    48;18322464902047 -51 45935722;-2922055499851 -51 45935721;14527016381599 -51 45935717;-589643\
    6693897 -51 45935716;-313953799153 -47 45935658;-9734880200859 -50 45935657;16534539690559 -5\
    1 45935653;969586845065 -48 45935652;940005041121 -51 45935626;-8192570639725 -51 45935625;-58\
    3452742191 -47 45935621;5108731313483 -50 45935620;-3342067271503 -50 45933741;1546530305499 -\
    49 45933738;1834494777609 -50 45933733;-18313634603001 -51 45933679;-2136156159911 -48 4593367\
    4;-907981277775 -49 45933673;-16952798906559 -51 45933672;6413657560519 -50 45933669;354926682\
    8209 -48 45933668;1706297661595 -49 45933667;1797624251241 -50 45933573;4241062114407 -50 4593\
    3571;3544532367987 -50 45595823;-57891424645 -49 45595819;-1293483968463 -50 45595818;-3716547\
    151289 -50 45595813;-322272912591 -49 45595759;-8187914670627 -51 45595755;-1604440793467 -49 \
    45595754;-24970756402719 -51 45595752;10182469758277 -51 45595749;-7116057661935 -51 45595747;\
    -46887512315 -45 45595722;-13403553389807 -51 45595720;2229063946245 -50 45595717;389379837242\
    1 -50 45595715;12259385897393 -51 45595690;-3537342634841 -51 45595688;-1215417028721 -49 4559\
    5685;-965259086581 -49 45595683;13740270780277 -50 45595653;226442214527 -50 45595651;-2060353\
    129091 -51 45067695;-21351915168665 -51 45067693;-9573731657137 -51 45067631;-15449922046465 -\
    51 45067629;6616025729375 -51 45067627;6302750222673 -51 45067567;-628429182829 -49 45067565;-\
    11078386942447 -50 45067563;5774151719825 -51 45067561;734455288565 -49 45067533;-103472558993\
    05 -51 45067531;-18742794238833 -51 45067529;-114205040397 -49 45067503;-573992760095 -47 4506\
    7501;304823966509 -50 45067499;-2486575830095 -51 45067497;1301574457071 -48 45067496;16569042\
    14997 -49 45067495;2353269661309 -50 45067469;-5115604606477 -50 45067467;543181657605 -50 450\
    67465;-9857977413167 -51 45067463;-901352771467 -49 45067373;-2130833431389 -49 45067371;21615\
    41214837 -51 45067369;14491205527313 -51 45067367;285067087609 -50 45067309;585136962869 -47 4\
    5067307;-3472874042723 -49 45067305;-532210464715 -47 45067303;-4753238849709 -49 45067277;-13\
    30493927577 -50 45067275;-3112877677621 -51 45067273;-243427890617 -45 45067271;2344855533411 \
    -50 43498671;-16718456484973 -51 43498666;1243605793177 -47 43498661;1165567094281 -48 4349857\
    5;-20514096889481 -50 43498570;-16797370055025 -50 43498568;2396441785609 -51 43498567;4183408\
    34907 -49 43498565;-1669284845671 -51 43498563;-8767742042309 -51 43498562;-725874229507 -48 4\
    3498538;-251526070881 -50 43498535;3230591304343 -51 43498533;8059230959353 -51 43498530;-8932\
    445114877 -51 43498501;1793281245943 -51 43498498;-1805563744491 -48 43236687;-4873104862609 -\
    51 43236682;-1273100249225 -49 43236591;3591088514767 -50 43236586;9599922801797 -51 43236583;\
    -1102628001749 -50 43236554;2882004594435 -50 43236551;3737578217405 -50 43236527;377979698755\
    9 -51 43236522;-6856354957775 -50 43236519;-4754781971887 -51 43236518;172244503225 -48 432365\
    17;-313953799153 -47 43236458;-9734880200859 -50 43236455;16534539690559 -51 43236453;26732280\
    87493 -50 43236431;538525566307 -48 43236426;-11857576193901 -50 43236423;-3729660647909 -50 4\
    3236422;2877263553771 -51 43236421;969586845065 -48 43236419;1362900720855 -50 43236418;183224\
    64902047 -51 43236394;-2922055499851 -51 43236391;14527016381599 -51 43236389;-5896436693897 -\
    51 43236386;940005041121 -51 43236362;-8192570639725 -51 43236359;-583452742191 -47 43236357;5\
    108731313483 -50 43236354;1876318367917 -50 41671819;-15957394445043 -51 41671818;-32343704049\
    33 -49 41671817;9165321170547 -51 41671813;13624671351513 -51 41671812;-12053537735329 -50 416\
    71721;-5552977271789 -51 41671716;6249143690317 -51 41671684;-2137146349077 -49 41540907;34762\
    70250141 -50 41540906;2368654899331 -49 41540905;1789152347161 -48 41540809;439205029959 -48 4\
    1540747;30110558249257 -51 41540746;4102124504501 -51 41540745;3096892975487 -50 41540742;-769\
    0451578735 -51 41540741;-2178515453173 -51 41540740;139822187727 -49 41540681;-1902247272853 -\
    51 41540676;3702135783223 -50 41540649;6049586617841 -51 41540644;-5658330884697 -51 41540617;\
    -4254602480599 -50 41540612;3528637703901 -49 41536651;5836736581239 -51 41536650;100352706363\
    5 -47 41536649;51304575796121 -52 41536644;-2603476805389 -50 41536553;962524951577 -50 406224\
    79;9023249453899 -50 40622476;-10698443461621 -51 40622444;-4661548350273 -51 40622380;-199317\
    4900917 -49 40622287;5722239996061 -50 40622284;1196510920921 -49 40622283;-4802076770005 -51 \
    40622281;-14852648652373 -51 40622279;11507113393967 -50 40622278;6490807904573 -49 40622220;-\
    1284943736795 -51 40622214;-7854696940195 -51 40622127;17987419160769 -51 40622124;-1949539153\
    493 -51 40622119;9890036888121 -50 40622118;1546530305499 -49 40606095;1834494777609 -50 40606\
    092;1797624251241 -50 40606060;-3342067271503 -50 40605868;-2136156159911 -48 40605743;6413657\
    560519 -50 40605740;4241062114407 -50 40605739;-907981277775 -49 40605735;3549266828209 -48 40\
    605734;-18313634603001 -51 40605733;-16952798906559 -51 40605730;1706297661595 -49 40605729;18\
    76318367917 -50 8117387;-15957394445043 -51 8117386;-3234370404933 -49 8117385;9165321170547 -\
    51 8117381;13624671351513 -51 8117380;499534748969 -50 8117321;451148000783 -49 8117316;-62765\
    36242149 -49 8117289;-7357569274921 -51 8117284;6249143690317 -51 8117252;3476270250141 -50 73\
    27084;2368654899331 -49 7327083;139822187727 -49 7327019;30110558249257 -51 7326956;4102124504\
    501 -51 7326955;-1902247272853 -51 7326953;-7690451578735 -51 7326952;-2178515453173 -51 73269\
    51;-5658330884697 -51 7326923;-4254602480599 -50 7326919;-2137146349077 -49 7326859;4392050299\
    59 -48 7326855;1789152347161 -48 7326763;3096892975487 -50 7326759;3702135783223 -50 7326731;6\
    049586617841 -51 7326727;5836736581239 -51 6802668;1003527063635 -47 6802667;51304575796121 -5\
    2 6802663;3528637703901 -49 6802567;-2603476805389 -50 6802443;-4788512671851 -51 270236488292\
    11136;1737181145387 -49 27023648829210625;6912899895693 -51 27023648827113984;16845648244005 -\
    51 27023648827113480;-13962702778855 -51 27023648827113473;-2938689951 -46 27023648820822017;-\
    11296407946037 -51 27023648818724872;-16641892905183 -51 27023648818724865;-11284179614865 -5\
    1 27023648692896256;-147660998283 -47 27023648692895752;2668475051161 -51 27023648692895745;-9\
    26497002585 -48 27023648684507144;493560959091 -46 27023648684507137;99468071119 -46 270236486\
    17398280;-10267448463353 -50 27023648617398273"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 53 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ)
    orbit (53 : Fin 339) 53 286 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block334.matrixQ orbit (53 : Fin 339)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit
    (53 : Fin 339) 53 64 222 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (53 : Fin
      339) 117 64 158 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (53 : Fin
      339) 181 64 94 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block334.matrixQ) orbit (53 : Fin
      339) 245 64 30 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 53 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 53 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource334UpperRows053Count001
end
end
end
