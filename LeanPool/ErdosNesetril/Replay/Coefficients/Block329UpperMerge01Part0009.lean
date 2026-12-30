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
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock329
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.ZipColumns
public import LeanPool.ErdosNesetril.Replay.Coefficients.Block329UpperMerge00Part0018
public import LeanPool.ErdosNesetril.Replay.Coefficients.Block329UpperMerge01Part0011

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Block329UpperMerge02Part0013 -/
section
section
namespace EN.Certificate.ReplayResidualRows.BlockSource329UpperRows104Count001



open ReplayOrbitCoefficients.Generated.UpperBlock329

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock329.termSlice 104 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "23915357373915 -52 3791;828597\
    5499775 -51 3792;3657166167399 -50 3793;-141472431947 -51 3794;-1564524853991 -51 3795;-371593\
    5472651 -50 3796;7396398820351 -51 3797;-224057846207 -48 3798;14715551331531 -50 3799;1763463\
    3742479 -51 3800;-18530189587835 -51 3801;550405006029 -48 3802"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1564524853991 -51 27055681175552001;8285\
    975499775 -51 27055681171358208;-141472431947 -51 27055681171357697;23915357373915 -52 2705568\
    1169260552;-3715935472651 -50 27055680569475136;-224057846207 -48 27055680569475080;3657166167\
    399 -50 27055680565281280;7396398820351 -51 27055680565280776;-3715935472651 -50 2705567841150\
    9760;-224057846207 -48 27055678411505672;-1564524853991 -51 27055678409408576;3657166167399 -5\
    0 27055678403149824;7396398820351 -51 27055678403117064;8285975499775 -51 27055678401052672;-1\
    41472431947 -51 27055678401019968;23915357373915 -52 27055678398923264;550405006029 -48 225190\
    61493579777;17634633742479 -51 22519061489385984;-18530189587835 -51 22519061489385473;1471555\
    1331531 -50 22519061487288328"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 104 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block329.matrixQ orbit (104 : Fin
    116)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block329.matrixQ orbit (104 : Fin 116)
    (ReplaySquareRows.Block329.matrixRow (104 : Fin 116)) 4503599627370496 true 104 12 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 104 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 104 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource329UpperRows104Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource329UpperRows105Count001



open ReplayOrbitCoefficients.Generated.UpperBlock329

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock329.termSlice 105 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "19457849498217 -51 3791;696674\
    5717531 -51 3793;12078730638117 -51 3795;1325918230649 -49 3794;-1622002585223 -51 3796;591966\
    8154103 -50 3798;-1794724861731 -50 3797;2469317764907 -48 3800;31419833732263 -51 3799;202048\
    95986631 -50 3802;36726891079387 -51 3801"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "12078730638117 -51 27055681175552001;\
    1325918230649 -49 27055681171357697;19457849498217 -51 27055681169260552;-1622002585223 -5\
    1 27055680569475136;5919668154103 -50 27055680569475080;6966745717531 -51 2705568056528128\
    0;-1794724861731 -50 27055680565280776;-1622002585223 -51 27055678411509760;5919668154103 \
    -50 27055678411505672;12078730638117 -51 27055678409408576;6966745717531 -51 2705567840314\
    9824;-1794724861731 -50 27055678403117064;1325918230649 -49 27055678401019968;194578494982\
    17 -51 27055678398923264;20204895986631 -50 22519061493579777;2469317764907 -48 2251906148\
    9385984;36726891079387 -51 22519061489385473;31419833732263 -51 22519061487288328"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 105 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block329.matrixQ orbit (105 : Fin
    116)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block329.matrixQ orbit (105 : Fin 116)
    (ReplaySquareRows.Block329.matrixRow (105 : Fin 116)) 4503599627370496 true 105 11 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 105 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 105 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource329UpperRows105Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0052



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows104Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows105Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "5257102892063 -50 27055681175552001;82859\
    75499775 -51 27055681171358208;5162200490649 -51 27055681171357697;62831056370349 -52 27055681\
    169260552;-9053873530525 -51 27055680569475136;5023436769275 -50 27055680569475080;14281078052\
    329 -51 27055680565281280;3806949096889 -51 27055680565280776;-9053873530525 -51 2705567841150\
    9760;5023436769275 -50 27055678411505672;5257102892063 -50 27055678409408576;14281078052329 -5\
    1 27055678403149824;3806949096889 -51 27055678403117064;8285975499775 -51 27055678401052672;51\
    62200490649 -51 27055678401019968;62831056370349 -52 27055678398923264;22406516010747 -50 2251\
    9061493579777;37389175861735 -51 22519061489385984;568646921611 -46 22519061489385473;60850936\
    395325 -51 22519061487288328"

theorem rowsMatch : ReplayPlan326337.merge 38 732873534114
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows104Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows105Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource329UpperRows104Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows105Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows104Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows105Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource329UpperRows104Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows105Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows104Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows105Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0052
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource329UpperRows106Count001



open ReplayOrbitCoefficients.Generated.UpperBlock329

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock329.termSlice 106 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "9941280335081 -50 3803;-172815\
    445185 -48 3804;-4749287425063 -51 3804;453630953577 -46 3805;2699429326007 -51 3806;-63497038\
    05287 -50 3806;-3929255774215 -51 3807;25507484052591 -51 3807;10393928591241 -50 3808;7467127\
    395943 -51 3808"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "28254984578425 -51 3808;26972\
    78534797 -48 3807;-9999978284567 -51 3806;453630953577 -46 3805;-6131810986543 -51 3804;994128\
    0335081 -50 3803"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-6131810986543 -51 27055680569475584;-999\
    9978284567 -51 27055680558989320;453630953577 -46 27055680556892224;9941280335081 -50 27055680\
    554795520;-6131810986543 -51 27055678411509760;-9999978284567 -51 27055678411505672;4536309535\
    77 -46 27055678409408576;9941280335081 -50 27055678401052672;28254984578425 -51 22519061155938\
    816;2697278534797 -48 22519061151744512"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 106 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block329.matrixQ orbit (106 : Fin
    116)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block329.matrixQ orbit (106 : Fin 116)
    (ReplaySquareRows.Block329.matrixRow (106 : Fin 116)) 4503599627370496 true 106 10 (by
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
    expand_routedSlice 106 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 106 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource329UpperRows106Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource329UpperRows107Count001



open ReplayOrbitCoefficients.Generated.UpperBlock329

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock329.termSlice 107 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "25124755463225 -52 3809;-24403\
    61341805 -51 3810;752769667375 -50 3811;149633368067 -46 3812;-2153057896275 -51 3813;92873083\
    98453 -51 3814;879996784223 -51 3815;11416183315833 -50 3816;-336270856837 -47 3817"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-2440361341805 -51 27055681171357760;2512\
    4755463225 -52 27055681169260545;-2153057896275 -51 27055680569475073;752769667375 -50 2705568\
    0565280832;149633368067 -46 27055680565280769;-2153057896275 -51 27055678411505665;75276966737\
    5 -50 27055678403121152;149633368067 -46 27055678403117057;-2440361341805 -51 2705567840102400\
    0;25124755463225 -52 27055678398922816;879996784223 -51 22519061493579777;-336270856837 -47 22\
    519061489385536;9287308398453 -51 22519061489385473;11416183315833 -50 22519061487288321"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 107 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block329.matrixQ orbit (107 : Fin
    116)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block329.matrixQ orbit (107 : Fin 116)
    (ReplaySquareRows.Block329.matrixRow (107 : Fin 116)) 4503599627370496 true 107 9 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 107 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 107 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource329UpperRows107Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0053



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows106Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows107Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-2440361341805 -51 27055681171357760;2512\
    4755463225 -52 27055681169260545;-6131810986543 -51 27055680569475584;-2153057896275 -51 27055\
    680569475073;752769667375 -50 27055680565280832;149633368067 -46 27055680565280769;-9999978284\
    567 -51 27055680558989320;453630953577 -46 27055680556892224;9941280335081 -50 270556805547955\
    20;-6131810986543 -51 27055678411509760;-9999978284567 -51 27055678411505672;-2153057896275 -5\
    1 27055678411505665;453630953577 -46 27055678409408576;752769667375 -50 27055678403121152;1496\
    33368067 -46 27055678403117057;9941280335081 -50 27055678401052672;-2440361341805 -51 27055678\
    401024000;25124755463225 -52 27055678398922816;879996784223 -51 22519061493579777;-33627085683\
    7 -47 22519061489385536;9287308398453 -51 22519061489385473;11416183315833 -50 225190614872883\
    21;28254984578425 -51 22519061155938816;2697278534797 -48 22519061151744512"

theorem rowsMatch : ReplayPlan326337.merge 24 5862970099013
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows106Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows107Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource329UpperRows106Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows107Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows106Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows107Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource329UpperRows106Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows107Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows106Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows107Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0053
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0026



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0052.source ++
    EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0053.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "5257102892063 -50 27055681175552001;82859\
    75499775 -51 27055681171358208;-2440361341805 -51 27055681171357760;5162200490649 -51 27055681\
    171357697;62831056370349 -52 27055681169260552;25124755463225 -52 27055681169260545;-613181098\
    6543 -51 27055680569475584;-9053873530525 -51 27055680569475136;5023436769275 -50 270556805694\
    75080;-2153057896275 -51 27055680569475073;14281078052329 -51 27055680565281280;752769667375 -\
    50 27055680565280832;3806949096889 -51 27055680565280776;149633368067 -46 27055680565280769;-9\
    999978284567 -51 27055680558989320;453630953577 -46 27055680556892224;9941280335081 -50 270556\
    80554795520;-3796421129267 -49 27055678411509760;46895253983 -51 27055678411505672;-2153057896\
    275 -51 27055678411505665;12515198149295 -50 27055678409408576;14281078052329 -51 270556784031\
    49824;752769667375 -50 27055678403121152;3806949096889 -51 27055678403117064;149633368067 -46 \
    27055678403117057;28168536169937 -51 27055678401052672;-2440361341805 -51 27055678401024000;51\
    62200490649 -51 27055678401019968;62831056370349 -52 27055678398923264;25124755463225 -52 2705\
    5678398922816;45693028805717 -51 22519061493579777;37389175861735 -51 22519061489385984;-33627\
    0856837 -47 22519061489385536;27484009890005 -51 22519061489385473;60850936395325 -51 22519061\
    487288328;11416183315833 -50 22519061487288321;28254984578425 -51 22519061155938816;2697278534\
    797 -48 22519061151744512"

theorem rowsMatch : ReplayPlan326337.merge 44 168621827166763750416
    EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0052.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0053.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0052.checked.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0053.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0052.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0053.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0052.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0053.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0052.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0053.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0026
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource329UpperRows108Count001



open ReplayOrbitCoefficients.Generated.UpperBlock329

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock329.termSlice 108 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "38709989524155 -52 3809;289128\
    2145707 -50 3811;-1137817115205 -48 3813;1732829247623 -49 3812;1656323150597 -51 3815;-174709\
    12431123 -51 3814;-15964280568593 -51 3817;59715386845425 -51 3816"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "38709989524155 -52 27055681169260545;-113\
    7817115205 -48 27055680569475073;2891282145707 -50 27055680565280832;1732829247623 -49 2705568\
    0565280769;-1137817115205 -48 27055678411505665;2891282145707 -50 27055678403121152;1732829247\
    623 -49 27055678403117057;38709989524155 -52 27055678398922816;1656323150597 -51 2251906149357\
    9777;-15964280568593 -51 22519061489385536;-17470912431123 -51 22519061489385473;5971538684542\
    5 -51 22519061487288321"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 108 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block329.matrixQ orbit (108 : Fin
    116)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block329.matrixQ orbit (108 : Fin 116)
    (ReplaySquareRows.Block329.matrixRow (108 : Fin 116)) 4503599627370496 true 108 8 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 108 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 108 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource329UpperRows108Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource329UpperRows109Count001



open ReplayOrbitCoefficients.Generated.UpperBlock329

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock329.termSlice 109 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "25553855469645 -51 3818;124597\
    8450211 -48 3819;-1910172512635 -51 3819;-2366542689433 -49 3820;-4973509756809 -49 3820;47648\
    239392905 -51 3821;2676839189051 -47 3821"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "90477666417721 -51 3821;-3670\
    026223121 -48 3820;8057655089053 -51 3819;25553855469645 -51 3818"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "8057655089053 -51 27055680558989313;25553\
    855469645 -51 27055680554795072;8057655089053 -51 27055678411505665;25553855469645 -51 2705567\
    8401024000;-3670026223121 -48 22519061155938368;90477666417721 -51 22519061151744064"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 109 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block329.matrixQ orbit (109 : Fin
    116)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block329.matrixQ orbit (109 : Fin 116)
    (ReplaySquareRows.Block329.matrixRow (109 : Fin 116)) 4503599627370496 true 109 7 (by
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
    expand_routedSlice 109 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 109 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource329UpperRows109Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0054



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows108Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows109Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "38709989524155 -52 27055681169260545;-113\
    7817115205 -48 27055680569475073;2891282145707 -50 27055680565280832;1732829247623 -49 2705568\
    0565280769;8057655089053 -51 27055680558989313;25553855469645 -51 27055680554795072;-104488183\
    2587 -51 27055678411505665;2891282145707 -50 27055678403121152;1732829247623 -49 2705567840311\
    7057;25553855469645 -51 27055678401024000;38709989524155 -52 27055678398922816;1656323150597 -\
    51 22519061493579777;-15964280568593 -51 22519061489385536;-17470912431123 -51 225190614893854\
    73;59715386845425 -51 22519061487288321;-3670026223121 -48 22519061155938368;90477666417721 -5\
    1 22519061151744064"

theorem rowsMatch : ReplayPlan326337.merge 18 271616
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows108Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows109Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource329UpperRows108Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows109Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows108Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows109Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource329UpperRows108Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows109Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows108Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows109Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0054
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource329UpperRows110Count001



open ReplayOrbitCoefficients.Generated.UpperBlock329

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock329.termSlice 110 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "48676375580257 -52 3822;229182\
    6618301 -50 3823;6915491586323 -51 3824;35858310084261 -51 3825;36576286939629 -51 3826;-39047\
    066099709 -51 3827"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2291826618301 -50 27055680556892161;48676\
    375580257 -52 27055680554795009;2291826618301 -50 27055678409408513;48676375580257 -52 2705567\
    8401019905;35858310084261 -51 22519061155938312;-39047066099709 -51 22519061155938305;69154915\
    86323 -51 22519061151744008;36576286939629 -51 22519061151744001"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 110 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block329.matrixQ orbit (110 : Fin
    116)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block329.matrixQ orbit (110 : Fin 116)
    (ReplaySquareRows.Block329.matrixRow (110 : Fin 116)) 4503599627370496 true 110 6 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 110 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 110 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource329UpperRows110Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource329UpperRows111Count001



open ReplayOrbitCoefficients.Generated.UpperBlock329

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock329.termSlice 111 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "39813419551779 -52 3822;915245\
    5165193 -50 3825;-1979643801753 -47 3824;-12511013318579 -49 3827;52084235236899 -51 3826"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "39813419551779 -52 27055680554795009;3981\
    3419551779 -52 27055678401019905;9152455165193 -50 22519061155938312;-12511013318579 -49 22519\
    061155938305;-1979643801753 -47 22519061151744008;52084235236899 -51 22519061151744001"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 111 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block329.matrixQ orbit (111 : Fin
    116)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block329.matrixQ orbit (111 : Fin 116)
    (ReplaySquareRows.Block329.matrixRow (111 : Fin 116)) 4503599627370496 true 111 5 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 111 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 111 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource329UpperRows111Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0055



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows110Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows111Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2291826618301 -50 27055680556892161;22122\
    448783009 -50 27055680554795009;2291826618301 -50 27055678409408513;22122448783009 -50 2705567\
    8401019905;54163220414647 -51 22519061155938312;-89091119374025 -51 22519061155938305;-2475880\
    9241725 -51 22519061151744008;5541282636033 -47 22519061151744001"

theorem rowsMatch : ReplayPlan326337.merge 14 43656
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows110Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows111Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource329UpperRows110Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows111Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows110Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows111Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource329UpperRows110Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows111Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows110Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows111Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0055
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0027



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0054.source ++
    EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0055.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "38709989524155 -52 27055681169260545;-113\
    7817115205 -48 27055680569475073;2891282145707 -50 27055680565280832;1732829247623 -49 2705568\
    0565280769;8057655089053 -51 27055680558989313;2291826618301 -50 27055680556892161;25553855469\
    645 -51 27055680554795072;22122448783009 -50 27055680554795009;-1044881832587 -51 270556784115\
    05665;2291826618301 -50 27055678409408513;2891282145707 -50 27055678403121152;1732829247623 -4\
    9 27055678403117057;25553855469645 -51 27055678401024000;22122448783009 -50 27055678401019905;\
    38709989524155 -52 27055678398922816;1656323150597 -51 22519061493579777;-15964280568593 -51 2\
    2519061489385536;-17470912431123 -51 22519061489385473;59715386845425 -51 22519061487288321;-3\
    670026223121 -48 22519061155938368;54163220414647 -51 22519061155938312;-89091119374025 -51 22\
    519061155938305;90477666417721 -51 22519061151744064;-24758809241725 -51 22519061151744008;554\
    1282636033 -47 22519061151744001"

theorem rowsMatch : ReplayPlan326337.merge 25 5497625527296
    EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0054.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0055.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0054.checked.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0055.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0054.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0055.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0054.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0055.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0054.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0055.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0027
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0013



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0026.source ++
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0027.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "5257102892063 -50 27055681175552001;82859\
    75499775 -51 27055681171358208;-2440361341805 -51 27055681171357760;5162200490649 -51 27055681\
    171357697;62831056370349 -52 27055681169260552;15958686246845 -50 27055681169260545;-613181098\
    6543 -51 27055680569475584;-9053873530525 -51 27055680569475136;5023436769275 -50 270556805694\
    75080;-11255594817915 -51 27055680569475073;14281078052329 -51 27055680565281280;182202590654\
    1 -49 27055680565280832;3806949096889 -51 27055680565280776;2929896192159 -49 2705568056528076\
    9;-9999978284567 -51 27055680558989320;8057655089053 -51 27055680558989313;453630953577 -46 27\
    055680556892224;2291826618301 -50 27055680556892161;9941280335081 -50 27055680554795520;255538\
    55469645 -51 27055680554795072;22122448783009 -50 27055680554795009;-3796421129267 -49 2705567\
    8411509760;46895253983 -51 27055678411505672;-1598969864431 -50 27055678411505665;125151981492\
    95 -50 27055678409408576;2291826618301 -50 27055678409408513;14281078052329 -51 27055678403149\
    824;1822025906541 -49 27055678403121152;3806949096889 -51 27055678403117064;2929896192159 -49 \
    27055678403117057;28168536169937 -51 27055678401052672;722296691495 -46 27055678401024000;5162\
    200490649 -51 27055678401019968;22122448783009 -50 27055678401019905;62831056370349 -52 270556\
    78398923264;15958686246845 -50 27055678398922816;23674675978157 -50 22519061493579777;37389175\
    861735 -51 22519061489385984;-21344614277985 -51 22519061489385536;5006548729441 -50 225190614\
    89385473;60850936395325 -51 22519061487288328;82547753477091 -51 22519061487288321;28254984578\
    425 -51 22519061155938816;-3670026223121 -48 22519061155938368;54163220414647 -51 225190611559\
    38312;-89091119374025 -51 22519061155938305;2697278534797 -48 22519061151744512;9047766641772\
    1 -51 22519061151744064;-24758809241725 -51 22519061151744008;5541282636033 -47 22519061151744\
    001"

theorem rowsMatch : ReplayPlan326337.merge 63 1635235176296550872746821632
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0026.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0027.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0026.checked.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0027.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0026.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0027.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0026.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0027.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0026.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0027.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0013
end
end

/- ENReplay.Coefficients.Block329UpperMerge01Part0009 -/
section
/- ENReplay.Coefficients.Block329UpperMerge01Part0009 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0009Slice000



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "5004490598961 -51 27036851902615552;-\
    6542927329541 -50 27036851835506688;4691860764425 -50 27036851833405952;10008667541291 -5\
    1 27036851829211648;3370384180373 -49 27036851827118080;6192079855919 -50 2703685182502092\
    8;980013550329 -49 27036851701285376;-5262542531989 -51 27036851692900352;719879761663 -4\
    7 27036851690803200;-1069483157301 -50 27036851690799616;-2452197312307 -51 27036851686605\
    312;660756363889 -49 27036851497861632;4591938786151 -51 27036851493667328;10835798409587 \
    -50 27036851491573760;13183451874585 -51 27036851489476608;-12400262443 -48 27036851485282\
    304;2845988911115 -51 27036851485278720;-793414863897 -46 27036851363643904;1414293173226\
    7 -51 27036851359449600;9415176572299 -51 27036851357356032;11692650284855 -51 27036851355\
    258880;2947166768065 -50 27036851351064576;3357132061509 -50 27036851351060992;-2621663937\
    875 -49 27036847808970816;-1431135390497 -49 27036847672656384;-3398500636519 -51 27036847\
    672655936;5714728924933 -51 27036847668461632;4253220667495 -50 27036847339208768;-9439936\
    94523 -49 27036847337144320;8619276679757 -49 27036847332950016;5481586240935 -49 27036847\
    332917312;13158670203011 -51 27036847322464256;20677271347467 -51 27036847270035456;-71731\
    09626137 -51 27036847270003200;9075247574441 -51 27036847265841152;956270902383 -49 270368\
    47265808896;-3835187332477 -51 27036847263715328;9330187331283 -51 27036847261618176;-1344\
    5792006413 -51 27036847255355392;2631754288113 -48 27036847204991040;511021116199 -51 2703\
    6847202926592;13490538429785 -51 27036847202894336;-46006098123 -51 27036847202893888;-564\
    379825399 -48 27036847198732288;-5625502188721 -50 27036847198700032;6716975335865 -50 270\
    36847198699584;-1252308300229 -51 27036847196635136;11493194357137 -51 27036847196606464;2\
    30694444757 -50 27036847196602432;14810504793401 -51 27036847194509312;235710026207 -50 27\
    036847190315008;2954625710093 -50 27036847190310976;7123290650457 -51 27036847188246528;-1\
    1966743052455 -51 27036847188213824;-1692993285667 -50 27036847186149376;-255138430485 -4\
    8 27036847184052224;2366275304401 -51 27036847184019520;-5896081571597 -49 270368470686766\
    08;5625247097975 -51 27036847064481856;1436408501063 -48 27036847054028800;15316198243219 \
    -51 27036847051931648;8893613499239 -51 27036847049834496;12104044131071 -51 2703684704980\
    1792;568533128445 -49 27036845181239297;2918203162849 -51 27036845174947841;1630613047722\
    7 -51 27036845055410177;-1468843299003 -51 27036845047025664;5247182038423 -49 27036845047\
    021632;8783513361523 -51 27036845042831360;17941244297031 -50 27036845042827328;-336146991\
    4287 -49 27036845040762880;1058648452587 -50 27036845040730176;-20604109882665 -51 2703684\
    5040730113;-10486005281523 -51 27036845038665728;-554586322337 -47 27036845036535872;-2075\
    305180603 -49 27034513355833856;2404066075965 -49 27034513288724992;137317458467 -48 27034\
    513091592256;2125977510691 -50 27034513087398400;3362723988009 -51 27034513085301248;-1197\
    907037795 -50 27034513083204096;7752564543011 -51 27034513079009344;4852076023259 -51 2703\
    4513076912640;-899848579151 -51 27034513020289536;542639430481 -47 27034513018224640;96469\
    11564593 -50 27034513016127488;5703899301417 -51 27034513009836032;-523288956941 -51 27034\
    513009803776;36460721840407 -51 27034513007738880;-1186367559409 -48 27034512951115776;126\
    83298776483 -50 27034512949018624;12904704706307 -51 27034512942727168;-2859640911007 -51 \
    27034512940630016;16656434765 -49 27034512823156800;585838573851 -48 27034512818962944;315\
    1906409073 -51 27034512816898048;-28130755219 -50 27034512816865792;-4843676767243 -50 270\
    34512814800896;-198835657407 -48 27034512814768640;1622119120835 -50 27034512810606592;-25\
    06468574295 -49 27034512810574336;-665248021703 -49 27034512810573888;4737685346755 -50 27\
    034512808509440;476802133203 -51 27034512808477184;36408479996025 -51 27034512806412288;42\
    49540740591 -51 27034512806380032;17341005480997 -50 27034512804315136;-2003873055713 -50 \
    27034512802217984;11765806229603 -51 27034512802185280;2234492765755 -51 27034512800120832\
    \x3b-7057660420309 -50 27034512800088576;5004490598961 -51 27034506582065152;660756363889 \
    -49 27034506577870848;10835798409587 -50 27034506575773696;-6542927329541 -50 270345065149\
    56288;4591938786151 -51 27034506510761984;13183451874585 -51 27034506508664832;46918607644\
    25 -50 27034506506539008;10008667541291 -51 27034506502344704;3370384180373 -49 2703450649\
    8179072;6192079855919 -50 27034506496081920;-793414863897 -46 27034506372321280;1414293173\
    2267 -51 27034506368126976;9415176572299 -51 27034506363961344;11692650284855 -51 27034506\
    361864192;980013550329 -49 27034506313601024;-12400262443 -48 27034506307338240;2845988911\
    115 -51 27034506307309568;-5262542531989 -51 27034506296852480;719879761663 -47 2703450629\
    4755328;-1069483157301 -50 27034506294726656;2947166768065 -50 27034506290561024;335713206\
    1509 -50 27034506290532352;-2452197312307 -51 27034506288435200;2847296303527 -49 27034504\
    765899264;23603257910891 -51 27034504430354944;5749899407583 -51 27034504428290048;9424900\
    535497 -51 27034504428257792;-7362234882521 -50 27034504426164224;-12419922279203 -51 2703\
    4504417804288;-8220070811917 -50 27034504361181184;17833841613097 -51 27034504361148928;75\
    20248054151 -49 27034504359084032;-18929415906801 -51 27034504359055360;-5339902522983 -4\
    9 27034504354861056;-931439148171 -47 27034504350695424;202801850931 -51 27034504229028352\
    \x3b575328491619 -46 27034504226963456;-3578382284859 -51 27034504226931200;-279200916250\
    9 -48 27034504224866304;5017360511813 -51 27034504224837632;11206226702725 -51 27034504224\
    834048;-3623856763541 -49 27034504220672000;1069270784651 -48 27034504220643328;8300462442\
    461 -51 27034504220639744;-6828083668055 -50 27034504218546176;2788161399925 -50 270345042\
    18542592;15031331280673 -50 27034504216477696;-1129269912663 -48 27034504216445440;8639752\
    037073 -50 27034504214380544;-10086169310129 -50 27034504214348288;-214406120733 -50 27034\
    504210186240;-2982864467099 -51 27034504210153984;-3375116138491 -50 27034375577174016;426\
    3439258155 -51 27034375570850304;26329745080483 -51 27034375568785408;-756485219021 -48 27\
    034375447118336;-31531797701325 -51 27034375442956288;150300681559 -47 27034375436664832;-\
    3711581238453 -51 27034375436632576;1460866307415 -48 27034375434567680;43297101380701 -5\
    1 27034375432470528;964170630085 -48 27034375375815168;440546813175 -50 27034375367458816;\
    -11133827820233 -51 27034375367426560;-4544000267359 -50 27034375363264512;7332652008753 -\
    51 27034375363232256;16750929647093 -51 27034375361135104;-7173109626137 -51 2703437370648\
    5760;3003882678285 -51 27034373700194304;956270902383 -49 27034373505159168;-1464950501396\
    1 -51 27034373498867712;-1431135390497 -49 27034373496770560;5714728924933 -51 27034373490\
    479104;-3835187332477 -51 27034373438078976;8042616426151 -49 27034373431787520;9075247574\
    441 -51 27034373423398912;9330187331283 -51 27034373303861248;14810504793401 -51 270343732\
    99666944;-943993694523 -49 27034373297569792;-7538942475699 -50 27034373295443968;86192766\
    79757 -49 27034373289181184;27551592061715 -51 27034373289152512;935203118403 -50 27034373\
    287084032;1436408501063 -48 27034373284986880;13158670203011 -51 27034373282889728;-125230\
    8300229 -51 27034373169643520;230694444757 -50 27034373169614848;982441168613 -51 27034373\
    163352064;5863245322063 -51 27034373163323392;2631754288113 -48 27034373161226240;-5643798\
    25399 -48 27034373154963456;6716975335865 -50 27034373154934784;-1692993285667 -50 2703437\
    3152866304;250264127339 -45 27034373148672000;17162634827 -48 27034373148643328;-255138430\
    485 -48 27034373144477696;2366275304401 -51 27034373144449024;20452329459943 -51 270343562\
    58177088;-5986255529307 -50 27034356253983232;5247182038423 -49 27034356115574784;-1468843\
    299003 -51 27034356115570752;568533128445 -49 27034356109279296;49436697775 -48 2703435610\
    7214848;-11626917636035 -51 27034356107182144;2918203162849 -51 27034356102987840;20756024\
    420137 -51 27034355985580032;2846337304871 -51 27034355985551360;33036151289191 -51 270343\
    55985547776;-1036549745679 -49 27034355983450176;-10486005281523 -51 27034355972997120;-34\
    60343309837 -49 27034355968802816;1058648452587 -50 27034355968774144;-4488596123315 -50 2\
    7034355968770112;-554586322337 -47 27034355964579840;-42404172466357 -50 27025925499519040\
    \x3b-3663177247801 -50 27025925499518984;-41388764061001 -51 27025925363204160;-2481443936\
    1337 -50 27025925363204104;-40011405116801 -51 27025925094768704;-507695242723 -51 2702592\
    5094768648;12845134142315 -51 27025925027659784;-22572888902235 -50 27025924960550920;5862\
    267897641 -50 27025923352035392;-4463726951737 -48 27025923352035336;42536094251921 -51 27\
    025923219914760;4125479195739 -51 27025923217817664;-3663809871803 -46 27025923215720512;-\
    150228926341091 -51 27025923215720456;-13259030160177 -51 27025923213623304;2060847824013\
    9 -51 27025923211526208;-2159701934305 -49 27025923083599936;167127791487 -47 270259230773\
    08480;5970592624499 -49 27025922951479304;606392856975 -49 27025922949382208;-154284261803\
    33 -51 27025922947285056;-47434047968505 -51 27025922947285000;7488075698571 -51 270259229\
    45187904;12699628799435 -51 27025922945187848;3504710147713 -49 27025922943090752;39843295\
    45453 -49 27025922938896448;11900586848271 -51 27025922936799240;9749497113483 -51 2702592\
    2934702144;-1803348832697 -47 27025922880176136;-77839730647335 -50 27025920936116288;-106\
    6028994867 -44 27025920936116232;-2661533849173 -47 27025920799801408;-8461079021433 -49 2\
    7025920799801352;-76197811029895 -51 27025920791412800;-12805276329069 -49 270259207914127\
    44;8870118063201 -51 27025920657195016;2404066075965 -49 27025715048222720;137317458467 -4\
    8 27025715046125568;-2075305180603 -49 27025714909810688;-1197907037795 -50 27025714846896\
    128;7752564543011 -51 27025714844798976;2125977510691 -50 27025714842701824;3362723988009 \
    -51 27025714838507520;4852076023259 -51 27025714836410368;12683298776483 -50 2702571477981\
    5936;-9278742748171 -51 27025714779783232;-76669662458563 -51 27025714779783176;-410165225\
    4599 -51 27025714777718784;-24306634613653 -50 27025714777686080;-8360185034839 -49 270257\
    14777686024;-1186367559409 -48 27025714771427328;-44250768096163 -51 27025714771394624;-86\
    312417833957 -51 27025714771394568;8503178480453 -50 27025714769330176;-29397566372361 -5\
    0 27025714769297472;10715472614399 -49 27025714769297416;9646911564593 -50 270257147127070\
    72;3463245020527 -50 27025714710609920;-899848579151 -51 27025714708484096;542639430481 -4\
    7 27025714704318464;-1222590739637 -51 27025714702221312;-523288956941 -51 270257147021926\
    40;-2859640911007 -51 27025714700124160;23950960538943 -51 27025714700091456;-106664299648\
    579 -51 27025714700091400;36460721840407 -51 27025714698027008;16656434765 -49 27025714641\
    375232;-665248021703 -49 27025714635083776;9694280122115 -50 27025714633015296;-4616673191\
    4717 -51 27025714632982592;-92843483633343 -51 27025714632982536;16332264079131 -51 270257\
    14630918144;-4843676767243 -50 27025714511380480;-198835657407 -48 27025714511351808;16221\
    19120835 -50 27025714509283328;-2506468574295 -49 27025714509254656;585838573851 -48 27025\
    714507157504;3151906409073 -51 27025714502991872;-28130755219 -50 27025714502963200;473768\
    5346755 -50 27025714500894720;476802133203 -51 27025714500866048;3823362679441 -49 2702571\
    4498797568;-9055470032007 -50 27025714498764864;-1708806247891 -48 27025714498764808;10038\
    107958447 -50 27025714496700416;4249540740591 -51 27025714496671744;-2003873055713 -50 270\
    25714494603264;11765806229603 -51 27025714494574592;2234492765755 -51 27025714490408960;-7\
    057660420309 -50 27025714490380288;-106248699066831 -51 27025712766517312;-98516816482643 \
    -51 27025712764420160;-14509494411889 -51 27025712762323008;-2507953797293 -51 27025712758\
    128704;-26001338343489 -51 27025712563093568;1295675493513 -47 27025712563093505;-12983500\
    503671 -49 27025712560996416;-61830413163363 -51 27025712560996353;-2369714872353 -50 2702\
    5712556802112;9861444583561 -50 27025712556802049;44158294814153 -51 27025712554704960;318\
    53883700703 -51 27025712554704897;748684162491 -48 27025712552607808;15863683695621 -51 27\
    025712552607745;-60829278442965 -51 27025712493887552;-58299689362001 -50 2702571248969324\
    8;-165937418453181 -51 27025712483401792;43603951147685 -51 27025712483401729;-57867276229\
    451 -51 27025712481304640;17164035967861 -51 27025646060306496;28618323477359 -51 27025646\
    060306440;-90552445172173 -51 27025646058209344;4016579715239 -47 27025646058209288;-21977\
    758033869 -50 27025646051917888;59629163442615 -51 27025646051917832;-10351465810543 -50 2\
    7025645980614720;-884794398037 -46 27025645980614664;1133419786727 -47 27025645913505856;-\
    48555530053245 -51 27025645913505800;8939885016169 -51 27025645779288128;5844765467487 -4\
    9 27025645779288072;-5339902522983 -49 27025642033775104;-18929415906801 -51 2702564189956\
    0960;7520248054151 -49 27025641899557376;-7362234882521 -50 27025641897460224;-93143914817\
    1 -47 27025641895366656;-12419922279203 -51 27025641891172352;23603257910891 -51 270256416\
    96165888;17833841613097 -51 27025641694068736;-8220070811917 -50 27025641694040064;9424900\
    535497 -51 27025641689874432;5749899407583 -51 27025641689845760;2847296303527 -49 2702564\
    1685680128;8300462442461 -51 27025641496936448;-3623856763541 -49 27025641496907776;106927\
    0784651 -48 27025641496904192;11206226702725 -51 27025641494839296;-2792009162509 -48 2702\
    5641494810624;5017360511813 -51 27025641494807040;-10086169310129 -50 27025641492742144;86\
    39752037073 -50 27025641492713472;-1129269912663 -48 27025641488547840;15031331280673 -50 \
    27025641488519168;202801850931 -51 27025641484353536;-3578382284859 -51 27025641482256384;\
    575328491619 -46 27025641482227712;2788161399925 -50 27025641478062080;-6828083668055 -50 \
    27025641478029824;-2982864467099 -51 27025641475964928;-214406120733 -50 27025641475936256\
    \x3b-42404172466357 -50 27025439899779136;-3663177247801 -50 27025439899779080;-4001140511\
    6801 -51 27025439893487680;-507695242723 -51 27025439893487624;12845134142315 -51 27025439\
    891390472;-41388764061001 -51 27025439755075648;-24814439361337 -50 27025439755075592;-225\
    72888902235 -50 27025439620857864;-54802100673125 -50 27025437746004032;-83143863582401 -5\
    1 27025437746003976;-1803348832697 -47 27025437743906824;-27498512312021 -49 2702543760759\
    2000;-150228926341091 -51 27025437607591944;-77839730647335 -50 27025358291210240;-1066028\
    994867 -44 27025358291206656;-2661533849173 -47 27025358289113088;-8461079021433 -49 27025\
    358289109504;8870118063201 -51 27025358150697472;-76197811029895 -51 27025358016483328;-12\
    805276329069 -49 27025358016479744;123983525266117 -51 27023655542194688;4125479195739 -5\
    1 27023655407976960;-20506896809789 -51 27023655403782656;20608478240139 -51 2702365539958\
    8352;1905445345097 -48 27023655273759232;15373673463227 -51 27023655265370624;-13111356987\
    2495 -51 27023655202455560;-4855468936015 -48 27023655202455553;-5532078832715 -51 2702365\
    5198261249;-26267763891749 -51 27023655194066952;-64543671279125 -51 27023655194066945;606\
    392856975 -49 27023655139541504;15970477822787 -50 27023655135347200;3504710147713 -49 270\
    23655131152896;27837905030083 -51 27023655126958592;-10578035423683 -49 27023655124860929;\
    9749497113483 -51 27023655122764288;-31531797701325 -51 27023653126307840;-756485219021 -4\
    8 27023653124182016;43297101380701 -51 27023653115822080;-3375116138491 -50 27023653059198\
    976;-3711581238453 -51 27023653055004672;150300681559 -47 27023653054976000;4263439258155 \
    -51 27023653050781696;1460866307415 -48 27023653046616064;26329745080483 -51 2702365304451\
    8912;964170630085 -48 27023652924952576;-4544000267359 -50 27023652912398336;733265200875\
    3 -51 27023652912369664;440546813175 -50 27023652910301184;-11133827820233 -51 27023652910\
    272512;16750929647093 -51 27023652906078208;138200103689125 -50 27023650907488264;11408049\
    9337729 -51 27023650907488257;493900755980643 -51 27023650903293953;374929213220985 -51 27\
    023650899099656;94475476104077 -50 27023650899099649;259198952406147 -51 27023586405384193\
    \x3b-44250768096163 -51 27023243024007232;-86312417833957 -51 27023243024007176;-927874274\
    8171 -51 27023243019812928;-76669662458563 -51 27023243019812872;-24306634613653 -50 27023\
    243015619072;-29397566372361 -50 27023243015618624;294410947445 -46 27023243015618568;2395\
    0960538943 -51 27023242946412608;-106664299648579 -51 27023242946412552;-46166731914717 -5\
    1 27023242812195328;-9055470032007 -50 27023242812194880;-106513933616471 -51 270232428121\
    94824;-106248699066831 -51 27023234635399680;-98516816482643 -51 27023234501181952;-145094\
    94411889 -51 27023234496987648;-2507953797293 -51 27023234492793344;-11160798419361 -50 27\
    023234434073088;1295675493513 -47 27023234434072584;-12983500503671 -49 27023234429878784;\
    -61830413163363 -51 27023234429878280;44158294814153 -51 27023234427781632;31853883700703 \
    -51 27023234427781128;20310776962139 -50 27023234425684480;9861444583561 -50 2702323442568\
    3976;-5670122958623 -48 27023234366964224;-3679741504767 -51 27023234358575616;74868416249\
    1 -48 27023234356478464;15863683695621 -51 27023234356477960;-33631422277405 -51 270232342\
    32746496;-60829278442965 -51 27023234228552192;-82967956446597 -51 27023234224357888;-3287\
    1447068753 -49 27023234222260736;43603951147685 -51 27023234222260232"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-34451630178169 -51 \
    27023234220163584;-57867276229451 -51 27023234215969280;17164035967861 -51 270231034375741\
    44;28618323477359 -51 27023103437570112;-21977758033869 -50 27023103433379840;596291634426\
    15 -51 27023103433375808;-90552445172173 -51 27023103429185536;4016579715239 -47 270231034\
    29181504;8939885016169 -51 27023103359979520;5844765467487 -49 27023103359975488;-10351465\
    810543 -50 27023103292870656;-884794398037 -46 27023103292866624;1133419786727 -47 2702310\
    3158652928;-48555530053245 -51 27023103158648896;-131113569872495 -51 27022143503991296;-4\
    4375830320835 -51 27022143503990792;-26267763891749 -51 27022143300567552;-10685581297385\
    7 -51 27022143300567048;493900755980643 -51 27022126328315968;138200103689125 -50 27022126\
    126989824;114080499337729 -51 27022126126989376;374929213220985 -51 27022126120698368;9447\
    5476104077 -50 27022126120697920;259198952406147 -51 27021868556877888;20244322585831 -51 \
    22518472946749448;56555458386543 -50 22518472946749440;9336369636265 -50 22518472879640584\
    \x3b21239831937225 -51 22518472879640576;18919215139953 -50 22518472877539904;248536826852\
    59 -51 22518472877539840;8174095690755 -51 22518472873345600;21965546626833 -50 2251847287\
    3345536;414388102845 -46 22518472871251976;-9300533911771 -49 22518472871251968;9247903878\
    97 -50 22518472869154824;5402631395951 -49 22518472869154816;2932586493021 -51 22518472745\
    419328;-6190276168225 -50 22518472745419264;39129541559439 -51 22518472737034248;239645972\
    82311 -51 22518472737034240;4293642262667 -49 22518472734937096;5754681562121 -48 22518472\
    734937088;-10773969071037 -50 22518472734933568;-1774213468643 -51 22518472734933504;30982\
    40894227 -50 22518472730739264;-24844254711549 -51 22518472730739200"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1

theorem checked : ReplayPlan326337.merge 552
    (certificateNumeral% "452662382797789683164126255617543856874837086581504073619516440882681\
    8441082712595937923862959285178862645144828368749419442922486417251533794375856493762728\
    7440893668857642707470926998307709574571457122295617906111347355283082018814279971819237\
    0889402483928361800356238612633890715779424635702691871475029")
    (EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0018.rows.take 278)
      (EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0019.rows.take 274) = rows
      := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0009Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0009Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-21766359293643 -50 22518131490554432;-19\
    151990039901 -49 22518131490554376;-39029339373165 -49 22518131490553920;-71650377826729 -50 2\
    2518131490553864;-57746750039187 -50 22518131354239552;-892164289997 -49 22518131354239496;-59\
    386945767129 -50 22518131354239040;-185074121430783 -51 22518131354238984"

theorem checked : ReplayPlan326337.merge 8 0
    ((EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0018.rows.drop 278).take 8) [] =
      rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0009Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0009



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0018.source ++
    EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0019.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(278, 274,
    (certificateNumeral% "452662382797789683164126255617543856874837086581504073619516440882681\
    8441082712595937923862959285178862645144828368749419442922486417251533794375856493762728\
    7440893668857642707470926998307709574571457122295617906111347355283082018814279971819237\
    0889402483928361800356238612633890715779424635702691871475029")), (8, 0, 0)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0009Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0009Slice001.rows

theorem rowsMatch : ReplayPlan326337.slices schedule
    EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0018.rows
    EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0019.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0018.rows.drop 286 =
    [] := List.drop_eq_nil_of_le (by decide +kernel)
  have rightEnd : EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0019.rows.drop 274 =
    [] := List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan326337.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd,
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0009Slice000.checked,
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0009Slice001.checked, leftEnd,
    rightEnd, List.append_nil, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0018.checked.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0019.checked).trans
    (ReplayPlan326337.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0018.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0019.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0018.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0019.keysMatch).trans
    (ReplayPlan326337.sliceKeys _
      EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0018.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0019.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0009
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0001Slice000



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-45120091837767 -51 27025925568729088\
    \x3b-9581236419163 -48 27025925568725504;-14603921056779 -50 27025925566631936;-4539062346\
    813 -51 27025925566628352;-27734662806805 -51 27025925499523072;-26664386855229 -51 270259\
    25367402496;-7961985719573 -49 27025925367398912;-9006229678057 -49 27025925365305344;-404\
    18578155129 -51 27025925365301760;15853191400357 -51 27025925363208192;1426248991705 -48 2\
    7025925098967040;27544068009 -46 27025925098963456;-2462905895047 -50 27025925096869888;-1\
    0364734507735 -50 27025925096866304;-2433202881459 -49 27025925094772736;-9636830945883 -4\
    9 27025925029761024;-21136533756511 -51 27025925029757440;-36376773613413 -51 270259250276\
    63872;-141715981517 -51 27025924962652160;-7757939914205 -49 27025924962648576;66262476279\
    1 -50 27025924960555008;-15777811896703 -51 27025923421245440;-30306455622537 -51 27025923\
    421241856;-13409583181669 -51 27025923419148288;-22439204290397 -51 27025923419144704;4422\
    525285521 -50 27025923352039424;-25342230767181 -49 27025923219918848;-15625661454861 -50 \
    27025923219915264;-97265081675581 -51 27025923217821696;12233539010561 -51 270259232178181\
    12;-81165874379969 -51 27025923215724544;-4778505063545 -50 27025922951483392;-22138427148\
    767 -51 27025922951479808;234387207009 -48 27025922949386240;-48439637951429 -51 270259229\
    49382656;9299500519081 -51 27025922947289088;-27860314931073 -51 27025922882277376;-316246\
    02360209 -51 27025922882273792;2370906650693 -50 27025922880180224;3737882332453 -51 27025\
    921273761792;-38603226735323 -50 27025921273758208;-5649927618955 -49 27025921271664640;-8\
    2431934428439 -51 27025921271661056;-8668252845301 -49 27025920936148992;-5919095569451 -4\
    8 27025920804028416;-8262184424687 -51 27025920803999744;23426411478395 -51 27025920803996\
    160;-8570918372893 -50 27025920801931264;-44066861669321 -51 27025920801902592;-2417714815\
    2445 -50 27025920801899008;-10832116880381 -50 27025920799805440;185389205975 -50 27025920\
    791445504;-13478657979315 -50 27025920667684864;-45761850482949 -51 27025920667681280;-992\
    4822691503 -50 27025920657227776;-262233655791297 -51 27025918788632640;-87353957585723 -5\
    0 27025918786535432;-44527990404441 -50 27025918786535425;-1567888967941 -44 2702591877814\
    6824;-16595298338029 -51 27025918778146817;-195343184334237 -51 27025918652321792;-5725511\
    3451657 -51 27025918652317760;-7331575805981 -47 27025918652317704;-249692905159605 -51 27\
    025918652317697;-4515077725109 -50 27025918643961856;-788617434213 -45 27025918643929152;-\
    142293856914777 -51 27025918643929096;-34544380024927 -48 27025918643929089;-9919094650188\
    7 -51 27025715182469120;-18667719985155 -49 27025715182436864;-178465028159807 -51 2702571\
    5115360256;-5924168593973 -46 27025715115328000;-63622397578825 -51 27025715113263104;-282\
    5723177947 -47 27025715113230848;11936811637975 -50 27025714914033664;4851841430777 -50 27\
    025714914001408;1811997860799 -51 27025714911936512;567217195345 -48 27025714911904256;-44\
    37446289709 -48 27025714846924800;-26791129389613 -51 27025714846892544;-2338102212691 -4\
    8 27025714844827648;-3474943791973 -47 27025714844795392;-68568475594011 -51 2702571477981\
    5936;-18849948666835 -49 27025714777718784;4856194862321 -50 27025714771427328;-3024658113\
    9721 -51 27025714769330176;-82766984576709 -51 27025714712707072;-120127643525275 -51 2702\
    5714712674816;-77667746123449 -51 27025714710609920;-117301484239025 -51 27025714710577664\
    \x3b-48630354000369 -51 27025714700124160;-54320948665405 -51 27025714645598208;-292040188\
    4771 -47 27025714645565952;-10580819946239 -49 27025714643501056;-11268904841259 -48 27025\
    714643468800;-17698605825127 -51 27025714633015296;-21746296164407 -50 27025714511380480;-\
    10909831243823 -49 27025714511348224;-11296745040643 -50 27025714509283328;2202628204069 -\
    50 27025714509251072;-26382264372777 -51 27025714498797568;-3754935083069 -51 270257128965\
    73440;9291499659807 -51 27025712896544768;-3558470633397 -50 27025712766550016;65086901987\
    5 -51 27025712766517760;-19034566111145 -51 27025712764452864;14588610365399 -51 270257127\
    64420608;-11805562654149 -50 27025712762355712;-60473387803251 -51 27025712762327040;-2418\
    0150399555 -51 27025712758161408;-5303997626567 -50 27025712758132736;10569336158853 -49 2\
    7025712695246848;-19775889447071 -51 27025712695218176;9084109497995 -50 27025712691052544\
    \x3b-73037851602737 -51 27025712691023872;5219535653781 -49 27025712565223424;491771746197\
    9 -51 27025712565191168;1475875484391 -48 27025712563126272;-1019118242235 -50 27025712563\
    094016;-7460117023765 -50 27025712561029120;-10119718888851 -49 27025712556834816;41313344\
    94135 -50 27025712554737664;24059140874379 -51 27025712552640512;-13903569204639 -50 27025\
    712493920256;-2712023075207 -47 27025712493891584;-69715234618365 -51 27025712489725952;-6\
    847818169981 -49 27025712489697280;869301293369 -51 27025712483434496;19145991125935 -51 2\
    7025646462992384;4430210164721 -48 27025646462960128;-16241755401177 -50 27025646395883520\
    \x3b1696444993849 -50 27025646395851264;-29540078386497 -51 27025646393786368;-29724195127\
    837 -51 27025646393754112;4942011815531 -50 27025646194556928;839569780617 -47 27025646194\
    524672;-12424450748965 -51 27025646192459776;4214948070647 -50 27025646192427520;142125836\
    16381 -51 27025646060339200;-10964956365227 -51 27025646058242048;-7368780735099 -49 27025\
    646051950592;-5492075653339 -49 27025645993230336;7067794076001 -50 27025645993198080;-751\
    705951953 -50 27025645991133184;1708219467599 -47 27025645991100928;29829153601427 -51 270\
    25645980647424;1278189917293 -51 27025645926121472;-19453469174831 -51 27025645926089216;-\
    224495427435 -47 27025645924024320;-35627022235151 -51 27025645923992064;-23249767115175 -\
    51 27025645913538560;-15131456799381 -49 27025645791903744;7940882762527 -50 2702564579187\
    1488;-34926355174735 -50 27025645789806592;15303759744847 -49 27025645789774336;-935083586\
    9447 -48 27025645779320832;247752145351867 -51 27025644177064000;392337794852701 -51 27025\
    644177063937;402384683170107 -51 27025643845746688;68297956670095 -49 27025643845714432;10\
    0093682469565 -49 27025643845713984;641415260679233 -51 27025643845713928;280419732620759 \
    -50 27025643843616832;112218904014535 -50 27025643843616776;64196903796067 -49 27025643841\
    552384;175401099298705 -50 27025643841519680;94899511637647 -49 27025643841519617;74717042\
    327809 -51 27025643837325376;357294857846061 -51 27025643833163776;343051134650345 -51 270\
    25643833131072;6114986172971 -45 27025643833131009;90950566128459 -51 27025643831033920;31\
    397439591157 -48 27025643831033864;227320672429443 -51 27025643774410816;106429146868831 -\
    51 27025643774410753;86820342888965 -50 27025643763957760;246867185431963 -51 270256437639\
    25056;125450660267727 -51 27025643763925000;-45120091837767 -51 27025440237453312;-9581236\
    419163 -48 27025440237421056;-14603921056779 -50 27025440235356160;-4539062346813 -51 2702\
    5440235323904;1426248991705 -48 27025440036126720;27544068009 -46 27025440036094464;-24629\
    05895047 -50 27025440034029568;-10364734507735 -50 27025440033997312;-9636830945883 -49 27\
    025439966920704;-21136533756511 -51 27025439966888448;-27734662806805 -51 2702543989981184\
    0;-2433202881459 -49 27025439893520384;-36376773613413 -51 27025439891423232;-266643868552\
    29 -51 27025439767691264;-7961985719573 -49 27025439767659008;-9006229678057 -49 270254397\
    65594112;-40418578155129 -51 27025439765561856;15853191400357 -51 27025439755108352;-14171\
    5981517 -51 27025439631376384;-7757939914205 -49 27025439631344128;662624762791 -50 270254\
    39620890624;-4778505063545 -50 27025437888643072;-22138427148767 -51 27025437888610816;234\
    387207009 -48 27025437886545920;-48439637951429 -51 27025437886513664;-15777811896703 -51 \
    27025437882351616;-30306455622537 -51 27025437882322944;-13409583181669 -51 27025437880254\
    464;-22439204290397 -51 27025437880225792;-27860314931073 -51 27025437813145600;-316246023\
    60209 -51 27025437813116928;18144551090123 -51 27025437746036736;2370906650693 -50 2702543\
    7743939584;-25342230767181 -49 27025437613916160;-15625661454861 -50 27025437613887488;-97\
    265081675581 -51 27025437611819008;12233539010561 -51 27025437611790336;-81165874379969 -5\
    1 27025437607624704;3737882332453 -51 27025358498856960;-38603226735323 -50 27025358498824\
    200;-5649927618955 -49 27025358492565504;-82431934428439 -51 27025358492532744;-8262184424\
    687 -51 27025358431748096;21270035278417 -51 27025358431715336;-44066861669321 -51 2702535\
    8425456640;15645361479025 -51 27025358425423880;-8668252845301 -49 27025358291238912;-1083\
    2116880381 -50 27025358289141760;-13478657979315 -50 27025358157021184;-45761850482949 -5\
    1 27025358156988424;-9924822691503 -50 27025358150729728;-5919095569451 -48 27025358029094\
    912;1078188099989 -50 27025358029062152;-8570918372893 -50 27025358022803456;-639996577839\
    15 -51 27025358022770696;185389205975 -50 27025358016512000;-28582390091667 -49 2702365554\
    0129792;-4533050509755 -51 27023655540101120;-45162923906585 -49 27023655538032640;4581881\
    6401 -48 27023655538003968;9965439215199 -50 27023655403814912;137742519583361 -51 2702365\
    5403786240;-24930265072217 -51 27023655271694336;-40396598564353 -49 27023655271665664;-12\
    725836965747 -50 27023655269597184;-92411587735681 -51 27023655269568512;-33014832901713 -\
    48 27023655202488320;-28137077784463 -51 27023655198294016;-25819356061699 -50 27023655194\
    099712;100180509194155 -51 27023655135379456;28150881728947 -50 27023655135350784;62490504\
    7251 -45 27023655124893696;479056524681141 -51 27023650976698368;58563594424939 -48 270236\
    50974601216;179575192505939 -50 27023650968309760;187020390125487 -50 27023650966212608;33\
    7982871999783 -51 27023650907521024;41053846461543 -51 27023650903298048;430023226679789 -\
    51 27023650899132416;105584183087217 -51 27023650899103744;-228788420062767 -50 2702364668\
    3824640;-7331575805981 -47 27023646681727488;-36992966611409 -50 27023646681726977;-873539\
    57585723 -50 27023646679630336;-44527990404441 -50 27023646679629832;-142293856914777 -51 \
    27023646673338880;-145504421178995 -51 27023646673338369;-1567888967941 -44 27023646671241\
    728;-16595298338029 -51 27023646671241224;-4515077725109 -50 27023646549606912;-5725511345\
    1657 -51 27023646545412608;-175706971936787 -51 27023646545412104;-788617434213 -45 270236\
    46537024000;-130850619020421 -51 27023646537023496;31504598433929 -49 27023586820653056;26\
    7674862382077 -50 27023586820624384;168038150777175 -51 27023586818555904;121790830237017 \
    -50 27023586818527232;341354551528913 -51 27023586552188928;192448709636187 -50 2702358655\
    0091776;67344364751523 -49 27023586415902720;33404283874589 -49 27023586415874048;25696740\
    396489 -49 27023586405416960;11936811637975 -50 27023243225366528;4851841430777 -50 270232\
    43225337856;-99190946501887 -51 27023243221172224;-18667719985155 -49 27023243221143552;18\
    11997860799 -51 27023243091148800;567217195345 -48 27023243091120128;-213964598477479 -51 \
    27023243086954496;-216364524396749 -51 27023243086925824;-2338102212691 -48 27023243084857\
    344;-3474943791973 -47 27023243084828672;-63622397578825 -51 27023243082760192;-2825723177\
    947 -47 27023243082731520;4856194862321 -50 27023243024039936;-68568475594011 -51 27023243\
    019845632;-105646375807061 -51 27023243015651328;-82766984576709 -51 27023242952736768;-12\
    0127643525275 -51 27023242952708096;-77667746123449 -51 27023242948542464;-11730148423902\
    5 -51 27023242948513792;-48630354000369 -51 27023242946445312;-97813540994219 -51 27023242\
    818519040;-22591438782907 -49 27023242818490368;-11296745040643 -50 27023242816421888;2202\
    628204069 -50 27023242816393216;-10580819946239 -49 27023242814324736;-11268904841259 -48 \
    27023242814296064;-2755054387369 -47 27023242812227584;-3558470633397 -50 2702323463543193\
    6;650869019875 -51 27023234635403264;-3754935083069 -51 27023234631237632;9291499659807 -5\
    1 27023234631208960;10569336158853 -49 27023234564128768;-19775889447071 -51 2702323456410\
    0096;-19034566111145 -51 27023234501214208;14588610365399 -51 27023234501185536;-118055626\
    54149 -50 27023234497019904;-60473387803251 -51 27023234496991232;9084109497995 -50 270232\
    34494922752;-73037851602737 -51 27023234494894080;-24180150399555 -51 27023234492825600;-5\
    303997626567 -50 27023234492796928;-9811179623317 -50 27023234434105344;-7460117023765 -5\
    0 27023234429911040;4131334494135 -50 27023234427813888;-10119718888851 -49 27023234425716\
    736;5219535653781 -49 27023234362802176;4917717461979 -51 27023234362773504;1571468156088\
    1 -50 27023234358607872;-1019118242235 -50 27023234358579200;24059140874379 -51 2702323435\
    6510720;-13903569204639 -50 27023234228584448;-2712023075207 -47 27023234228555776;-697152\
    34618365 -51 27023234224390144;-6847818169981 -49 27023234224361472;869301293369 -51 27023\
    234222292992;19145991125935 -51 27023103773147136;4430210164721 -48 27023103773114880;4942\
    011815531 -50 27023103638929408;839569780617 -47 27023103638897152;-16241755401177 -50 270\
    23103504711680;1696444993849 -50 27023103504679424;-12424450748965 -51 27023103500517376;4\
    214948070647 -50 27023103500485120;-29540078386497 -51 27023103496323072;-29724195127837 -\
    51 27023103496290816;14212583616381 -51 27023103437602816;-7368780735099 -49 2702310343340\
    8512;-10964956365227 -51 27023103429214208;-15131456799381 -49 27023103370493952;794088276\
    2527 -50 27023103370461696;-34926355174735 -50 27023103362105344;15303759744847 -49 270231\
    03362073088;-9350835869447 -48 27023103360008192;-5492075653339 -49 27023103303385088;7067\
    794076001 -50 27023103303352832;-751705951953 -50 27023103294996480;1708219467599 -47 2702\
    3103294964224;29829153601427 -51 27023103292899328;1278189917293 -51 27023103169167360;-19\
    453469174831 -51 27023103169135104;-224495427435 -47 27023103160778752;-35627022235151 -5\
    1 27023103160746496;-23249767115175 -51 27023103158681600;247752145351867 -51 270230865932\
    49280;392337794852701 -51 27023086593245248;64196903796067 -49 27023086257733632;175401099\
    298705 -50 27023086257704960;94899511637647 -49 27023086257700928;145409324150849 -51 2702\
    3086253510656;402384683170107 -51 27023086123515904;100093682469565 -49 27023086123487232;\
    68297956670095 -49 27023086123483648;641415260679233 -51 27023086123483200;74717042327809 \
    -51 27023086119292928;415430141090669 -51 27023086115098624;112218904014535 -50 2702308611\
    5094592;357294857846061 -51 27023086113030144;343051134650345 -51 27023086113001472;611498\
    6172971 -45 27023086112997440;90950566128459 -51 27023086108807168;31397439591157 -48 2702\
    3086108803136;227320672429443 -51 27023085989269504;106429146868831 -51 27023085989265472;\
    86820342888965 -50 27023085978812416;246867185431963 -51 27023085974589440;12545066026772\
    7 -51 27023085974585408;-47199340968135 -50 27022143573229568;66604734536803 -50 270221435\
    73200896;-45162923906585 -49 27022143571132416;45818816401 -48 27022143571103744;-29225574\
    0998167 -51 27022143504023552;37625122060969 -50 27022143304794112;-52642315399759 -50 270\
    22143304765440;-12725836965747 -50 27022143302696960;-92411587735681 -51 27022143302668288\
    \x3b-5822394549667 -50 27022143300599808;41053846461543 -51 27022126328320000;337982871999\
    783 -51 27022126126993408;479056524681141 -51 27022126124896256;58563594424939 -48 2702212\
    6122799104;430023226679789 -51 27022126120730624;105584183087217 -51 27022126120701952;179\
    575192505939 -50 27022126116507648;187020390125487 -50 27022126114410496;31504598433929 -4\
    9 27021868695322624;267674862382077 -50 27021868695293952;168038150777175 -51 270218686932\
    25472;121790830237017 -50 27021868693196800;67344364751523 -49 27021868559007744;334042838\
    74589 -49 27021868558979072;25696740396489 -49 27021868556910592;341354551528913 -51 27021\
    868426858496;192448709636187 -50 27021868424761344;3542700612615 -48 22519061493579785;714\
    5554664745 -51 22519061493579778;36178125926465 -51 22519061489386048;21439577165875 -51 2\
    2519061489385600;-4006814520921 -50 22519061489385481;-28725839220021 -51 2251906148938547\
    4;387683630503 -45 22519061487288329;14621107082911 -51 22519061487288322;-5089962465679 -\
    49 22519061155939328;-46799954700421 -51 22519061155938880;38735085233641 -51 225190611559\
    38313;-10872945410239 -50 22519061155938306;4197966005855 -50 22519061151744576;4520677768\
    5091 -51 22519061151744128;-900725739137 -51 22519061151744009;4959866746291 -50 225190611\
    51744002;11343361372353 -50 22518543813710336;-28483601263783 -51 22518543813706752;-18491\
    416543483 -51 22518543813705744;7626186007093 -49 22518543813705737;22381453258211 -50 225\
    18543811613184;-31601914056523 -51 22518543811609600;-11103527090887 -51 22518543811608592\
    \x3b59813267489609 -51 22518543811608585;61565137138745 -51 22518543805321728;-17804798337\
    679 -51 22518543805318144;-41951475521 -43 22518543805317136;67279935718151 -51 2251854380\
    5317129;4651209887207 -48 22518543679492608;-3522700824497 -50 22518543679489024;282481760\
    75103 -50 22518543679488065;-17807725763279 -50 22518543679488002;-55446065675981 -51 2251\
    8543677399040;28513174981059 -50 22518543677395456;-30713070060935 -51 22518543677391872;-\
    24585521780139 -51 22518543677390976;18384645745881 -50 22518543677390913;-39562796140433 \
    -51 22518543677390864;35737011104401 -50 22518543677390857;-23233749446359 -51 22518543677\
    390850;-24679767836741 -51 22518543675298304;-13757384091567 -51 22518543675294720;-521782\
    928541 -50 22518543675293705;-38384971894483 -51 22518543675293698"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-5491443906935 -51 2251\
    8543673201152;-19840191360025 -50 22518543673197568;29361552627543 -51 22518543673196609;-\
    67449338450579 -51 22518543673196546;146273446392089 -51 22518543671104000;-2750315908080\
    3 -51 22518543671100416;-23116414068001 -51 22518543671099520;-21619625858047 -50 22518543\
    671099457;-159221088271 -48 22518543671099408;2967112293601 -48 22518543671099401;27835844\
    8043 -46 22518543671099394;1170035122917 -47 22518543669006848;-11274692215217 -51 2251854\
    3669003264;11880588725423 -50 22518543669002249;6068992853121 -51 22518543669002242;208149\
    78085209 -50 22518543666909696;7591453613473 -50 22518543666906112;82988607949 -43 2251854\
    3666905153;2947506612221 -49 22518543666905090;22163069614751 -51 22518473215181824;-31161\
    2057973 -49 22518473215181320;18962995835269 -50 22518472946753536;20228469614067 -51 2251\
    8472946749504;-4095242977803 -51 22518472946746368;20241977299885 -50 22518472946745864;12\
    735101611445 -50 22518472879644672;-143488216212037 -51 22518472879640640;1425190520235 -4\
    6 22518472879637504;16707861729931 -50 22518472879637000;36472362920179 -51 22518472879636\
    608;17489771755679 -50 22518472877543488;37113408634191 -51 22518472877540352;-41579218568\
    357 -51 22518472877539848;-721577875299 -45 22518472877539456;27645655059053 -51 225184728\
    73346048;-140906496183 -43 22518472873345544;4505657102721 -50 22518472873345040;-27362594\
    322181 -51 22518472871252032;53323585365431 -51 22518472871248896;2993248343239 -51 225184\
    72871248392;-66624062337875 -51 22518472871248000;7331781657629 -48 22518472869154880;-162\
    1165659131 -50 22518472869151744;6035694644635 -49 22518472869151240;34017516504099 -51 22\
    518472869150848;6019143510579 -50 22518472745419776;38891386600251 -51 22518472745419272;-\
    247313601993 -45 22518472745418768;-26670625825219 -51 22518472737034304;-72475979285837 -\
    51 22518472737030664;830277249175 -51 22518472737030272;36806941763425 -51 225184727370301\
    60;-5012475373465 -51 22518472734937152;-2032203164831 -47 22518472734934016"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1

theorem checked : ReplayPlan326337.merge 676
    (certificateNumeral% "114578158353434922480571790372729752324319042009561451619035489834211\
    9986038693937270599533559399274259407362619556848790136442279605691130870559112997403166\
    2770090628986748924295144761191833150326819665913022738318066974438353649789341056419979\
    988595224429531070125177019141551077064765141591934215011801190")
    (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0002.rows.take 308)
      (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0003.rows.take 368) = rows
      := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0001Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0001Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-9608994503485 -51 22518472734933512;\
    57121368142239 -51 22518472734933120;4028777353535 -47 22518472734933008;3729055534597 -5\
    1 22518472730739208;3655500308677 -49 22518472730738704;-9295082245325 -48 225182687973913\
    60;100679983393105 -51 22518268797387776;2352992590257 -47 22518268797386824;5135061027528\
    7 -51 22518268797386768;27946126155545 -50 22518268797386761;38632966835151 -51 2251826879\
    7386754;-183740554152697 -51 22518268795294208;13562766462625 -50 22518268795290624;376301\
    16613509 -50 22518268795289665;27734964378873 -51 22518268795289602;-924813632937 -51 2251\
    8268791099904;25047542664225 -51 22518268791096320;-26347317121405 -50 22518268791095368;1\
    7168501722661 -50 22518268791095312;-23572176020583 -50 22518268791095305;47234679703065 -\
    51 22518268791095298;-27761959509177 -51 22518268789002752;-595427147243 -51 2251826878899\
    9168;54441635650359 -50 22518268788998209;36718750585671 -51 22518268788998146;-2657866142\
    4069 -50 22518131559768064;-56411261313607 -49 22518131559764480;-92076776562673 -51 22518\
    131559763976;-188554193517 -41 22518131559763968;-57182772483165 -50 22518131559760392;-83\
    942058500461 -51 22518131559760384;-66774778056385 -50 22518131559759944;-38583875796787 -\
    51 22518131559759888;-42320600439897 -51 22518131557670912;-304384832171681 -51 2251813155\
    7667328;-84890833789453 -51 22518131557666880;310330600579 -50 22518131557666824;-64760528\
    312861 -49 22518131557666816;-3497578337883 -48 22518131557663296;-14602981590477 -48 2251\
    8131557663240;-13001380332599 -50 22518131557663232;-13742816465723 -48 22518131557662792;\
    -66201334216207 -50 22518131557662736;-31486022588947 -51 22518131490562048;11178628809321\
    3 -51 22518131490558464;-74956009483623 -51 22518131490558016;4878274458153 -51 2251813149\
    0557960;-260451129679955 -51 22518131490557952;-210380912367433 -51 22518131490553928;-472\
    33427483161 -51 22518131490553872;-132370999464599 -51 22518131358437888;-17467332788839 -\
    51 22518131358437440;-51375006401451 -50 22518131358437384;-30720344624385 -51 22518131358\
    437376;-47145284286403 -50 22518131358434304;-101245885958659 -51 22518131358433856;-10874\
    958324471 -49 22518131358433800;-220738052363727 -51 22518131358433792;32451144811501 -51 \
    22518131358433408;-55777425228645 -50 22518131358433352;-18815740993439 -49 22518131358433\
    296;-249109218336771 -51 22518131356340736;-3277542899739 -48 22518131356340288;-118954176\
    556289 -51 22518131356340232;-729526883207 -46 22518131356340224;-28525112718495 -49 22518\
    131356337152;-90870639500307 -51 22518131356336704;-1311265167433 -48 22518131356336648;-2\
    16162534331037 -51 22518131356336640;-38515369252655 -48 22518131356336200;-1568838259010\
    1 -49 22518131356336144;-25602179520267 -51 22518131354243584;63223326588549 -51 225181313\
    54243136;-24256228091781 -49 22518131354243080;82227141642253 -51 22518131354243072;-13952\
    4249625609 -51 22518131354240000;-289749005314967 -51 22518131354239048;35275142339621 -5\
    1 22518131354238992;-77375683437731 -51 22518131352142848;-56426372924417 -50 225181313521\
    41896;-95253663869667 -51 22518131352141840;733978651787 -50 22518131350045696;-6492984071\
    2027 -50 22518131350044744;-17732410267417 -51 22518131350044688;13099694568203 -50 180144\
    63009488976;-1989519605825 -50 18014463009488969;5372378070745 -50 18014463009488962;60548\
    028818461 -51 18014463009488906;2470526996953 -47 18014463009488905;-50282589401327 -51 18\
    014463009488898;42510415977987 -51 18014463005295232;69320722403167 -50 18014463005295169;\
    119678896423503 -51 18014463005295168;-17284540509857 -51 18014463005295113;3558431098174\
    7 -50 18014463005295106;27272453918393 -51 18014463005294784;64572737706109 -51 1801446300\
    5294721;2468807554641 -51 18014463005294720;-20216995463905 -51 18014463005294665;-1183090\
    214399 -49 18014463005294658;216345567012307 -51 18014463005294602;-72840061531825 -50 180\
    14463005294601;-6855315226729 -51 18014463005294594;-10531091119787 -51 18014463003197961;\
    9385449727907 -50 18014463003197576;3984389215069 -47 18014463003197513;56497197904007 -5\
    1 18014463003197506;17572014974703 -48 18014463003197450;4077847039049 -47 180144630031974\
    49;244942871233745 -52 18014463003197443;8253129815313 -50 18014463003197442"

theorem checked : ReplayPlan326337.merge 131
    (certificateNumeral% "159726528288822689899422476257284923712229183592132727185430824001")
    ((EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0002.rows.drop 308).take 70)
      ((EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0003.rows.drop 368).take 61) =
      rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0001Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0001



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0002.source ++
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0003.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(308, 368,
    (certificateNumeral% "114578158353434922480571790372729752324319042009561451619035489834211\
    9986038693937270599533559399274259407362619556848790136442279605691130870559112997403166\
    2770090628986748924295144761191833150326819665913022738318066974438353649789341056419979\
    988595224429531070125177019141551077064765141591934215011801190")
    ), (70, 61,
    (certificateNumeral% "159726528288822689899422476257284923712229183592132727185430824001"))]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0001Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0001Slice001.rows

theorem rowsMatch : ReplayPlan326337.slices schedule
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0002.rows
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0003.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0002.rows.drop 378 =
    [] := List.drop_eq_nil_of_le (by decide +kernel)
  have rightEnd : EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0003.rows.drop 429 =
    [] := List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan326337.slices, List.drop_drop, Nat.reduceAdd,
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0001Slice000.checked,
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0001Slice001.checked, leftEnd,
    rightEnd, List.append_nil, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0002.checked.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0003.checked).trans
    (ReplayPlan326337.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0002.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0003.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0002.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0003.keysMatch).trans
    (ReplayPlan326337.sliceKeys _
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0002.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0003.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0001
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0002Slice000



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-15450987089227 -51 27030323413910016\
    \x3b17211178873281 -51 27030323411812864;-4122936069465 -51 27030323407622144;-18647346268\
    101 -51 27030323405524992;-9890683270143 -51 27030323139186688;4693948060913 -49 270303231\
    37089536;22819667539829 -51 27030323009159680;-9431698570791 -51 27030323002871808;2200055\
    7726793 -51 27030319320269312;-5129060967335 -50 27030319318172160;-4260855965371 -51 2703\
    0318850539520;-24856829676059 -51 27030318850507264;3548064494423 -50 27030318848442368;-1\
    9121072436135 -51 27030318848410112;-1191463353687 -50 27030318844219392;-2787878342415 -5\
    0 27030318842122240;-537927134375 -47 27030318835859456;-2344482271777 -50 270303188337623\
    04;-13332436871991 -51 27030318714192384;1438072695455 -50 27030318699544576;-265772770460\
    61 -51 27030316696731656;13398942627657 -50 27030316688375808;66147096800213 -50 270303166\
    88343048;-4684975131591 -51 27030316686245952;-7833354841391 -49 27025991803109376;5663996\
    752701 -50 27025991800983552;-23176987880669 -51 27025991792623616;-9890683270143 -51 2702\
    5991670988800;22655577916445 -51 27025991668891648;-1560349673825 -47 27025991666794496;49\
    73046767179 -51 27025991666765824;-15450987089227 -51 27025991664668672;9263282796349 -51 \
    27025991662571520;-16036899808349 -50 27025991658405888;-4122936069465 -51 270259916563087\
    36;-49062967019833 -51 27025991654211584;-5881629260601 -51 27025991599656960;412369072518\
    1 -48 27025991595462656;-16460510677803 -51 27025991591297024;-20332748307277 -51 27025991\
    587102720;-19941135886821 -51 27025925568725504;-47494948145709 -50 27025925566628352;-139\
    84590570271 -51 27025925499519488;-124552944809543 -51 27025925367398912;-97054425031855 -\
    51 27025925365301760;-38162882614511 -51 27025925363204608;-20764591049145 -49 27025925361\
    107456;-726063439359 -46 27025925359010304;-42656994360183 -51 27025925098963456;-35419570\
    0007 -50 27025925096866304;31584442589181 -51 27025925094769152;-30958598786401 -51 270259\
    25092672000;1375097027425 -49 27025925090574848;-12442825439151 -50 27025925029757440;-189\
    3993098073 -50 27025925027660288;-26776673370347 -51 27025925023465984;-3448178268709 -48 \
    27025924962648576;-37278086557919 -51 27025924960551424;-63459333605307 -51 27025924956357\
    120;-29295792165267 -51 27025923421241856;-45247893515961 -51 27025923419144704;-842128876\
    7995 -51 27025923352039424;22178866605733 -51 27025923352035840;-4742609045385 -51 2702592\
    3349942272;-5657091063143 -50 27025923219918848;-21823510413013 -51 27025923219915264;2966\
    8261313785 -51 27025923217821696;-34640500719325 -50 27025923217818112;13038018660713 -50 \
    27025923215724544;300790548131 -47 27025923215720960;22000557726793 -51 27025923213627392;\
    -6528538855657 -50 27025923213623808;-15925718232171 -51 27025923211530240;-8675718257813 \
    -50 27025923211526656;2209106331381 -51 27025923083632640;81062283035 -46 2702592308153548\
    8;9962201461201 -49 27025923081506816;-10817711443065 -50 27025923077341184;-1351614688975\
    5 -51 27025923077312512;1346537538957 -49 27025923073146880;-1191463353687 -50 27025922951\
    512064;-3103470859689 -47 27025922951479808;24123179923959 -51 27025922949414912;-23675945\
    484141 -51 27025922949382656;19091431338537 -51 27025922947317760;-5089048819715 -50 27025\
    922947289088;-2939113086119 -49 27025922947285504;-4260855965371 -51 27025922945220608;-13\
    542647549773 -51 27025922945191936;-2520897586429 -46 27025922945188352;11991011588163 -5\
    1 27025922943123456;-5758315693745 -49 27025922943094784;-59251829613633 -51 2702592294309\
    1200;-6113569084897 -50 27025922938929152;-537927134375 -47 27025922936832000;-27068495099\
    17 -51 27025922934734848;-38653846607563 -51 27025922882273792;578282625045 -48 2702592288\
    0180224;45549469087153 -51 27025922880176640;-4041601198465 -49 27025922875985920;-1985777\
    730451 -47 27025922875982336;18816854475689 -51 27025922871820288;-3287152045911 -49 27025\
    922867625984;-46225410851513 -50 27025921273758208;-79971926661325 -51 27025921271661056;2\
    851921393901 -49 27025920936116736;-221812287392937 -51 27025920803996160;-11077574072490\
    5 -51 27025920801899008;48550897141155 -51 27025920799801856;21009641757433 -51 2702592079\
    7704704;41660262371281 -50 27025920795607552;-4093902001923 -51 27025920791413248;-8284722\
    1906353 -51 27025920789316096;-63692353389447 -51 27025920787218944;-57277086563515 -51 27\
    025920667681280;1036544772385 -48 27025920657195520;-97507403704555 -51 27025920653001216;\
    43665700442809 -51 27025918788632640;-32929923360661 -51 27025918788632577;25977756525407 \
    -50 27025918786539520;-13851868844711 -51 27025918786535425;3237958102725 -51 270259187781\
    79584;-39286691092583 -49 27025918778146817;-57601275526085 -50 27025918652350464;30245452\
    35843 -48 27025918652321792;-18311686693349 -49 27025918652318208;-4131514192485 -51 27025\
    918652317760;-163747784990417 -50 27025918652317697;-2805720356697 -48 27025918650220552;-\
    195807733812719 -51 27025918650220545;-3868841051703 -51 27025918643961856;-10415669710794\
    9 -51 27025918643929600;39797765665749 -50 27025918643929152;-172208329767279 -50 27025918\
    643929089;13398942627657 -50 27025918641864704;-70285566838295 -49 27025918641832448;23109\
    411823841 -49 27025918641831944;-108413523230859 -51 27025918641831937;-3706167807181 -49 \
    27025918639734848;-213405305780627 -51 27025918639734785;-22095274352461 -48 2702571518243\
    6864;-83998519376919 -50 27025715115328000;-11834195378333 -49 27025715113230848;635279235\
    3521 -51 27025714914001408;-291532798971 -48 27025714911904256;-7530696293325 -48 27025714\
    846892544;-30289103585215 -51 27025714844795392;-21812815497917 -51 27025714779783680;-560\
    307278489 -48 27025714777686528;543264682339 -46 27025714771395072;-6760986767451 -51 2702\
    5714769297920;-77776289504943 -49 27025714712674816;-237205862221863 -51 27025714710577664\
    \x3b12177655329937 -51 27025714704286208;-72591228238295 -51 27025714702189056;-4257911480\
    5389 -51 27025714700091904;-52278715980731 -49 27025714697994752;-264471736286645 -51 2702\
    5714645565952;-84514042452999 -50 27025714643468800;33020958067493 -51 27025714637177344;-\
    18104564567243 -50 27025714635080192;-61756622025675 -51 27025714632983040;-8945770748002\
    5 -49 27025714630885888;-109634926750671 -51 27025714628788736;-25553538915057 -51 2702571\
    4511348224;-58479318522499 -51 27025714509251072;-4454711364833 -50 27025714498765312;-121\
    383958963369 -51 27025714496668160;-65046505507001 -51 27025714494571008;-54463528139181 -\
    50 27025712896544768;-23407543004119 -51 27025712766517760;18452219113489 -50 270257127644\
    20608;-20510394909489 -51 27025712762327040;25754659587065 -51 27025712758132736;-10203343\
    3017255 -51 27025712695218176;600958345009 -48 27025712691023872;-42335517872345 -51 27025\
    712565191168;-36010920112065 -51 27025712563097600;-2236108449465 -51 27025712563094016;-4\
    8120407279993 -51 27025712561000448;-1809188385837 -48 27025712556806144;-1157805172433 -4\
    6 27025712556802560;-91161679088833 -51 27025712554708992;-21347334042613 -49 270257125547\
    05408;11837323856179 -50 27025712552608256;13268658590167 -50 27025712550511104;-627013961\
    64901 -51 27025712493891584;-62729332719073 -51 27025712489697280;35520056104939 -50 27025\
    712489693696;-5980667951533 -47 27025712487596544;-14802337452151 -51 27025712483405824;77\
    5917239067 -48 27025712483402240;-26070263112161 -50 27025712481305088;23357951820283 -51 \
    27025646462960128;-30142886401829 -51 27025646395851264;-30802489792963 -51 27025646393754\
    112;-11404230119779 -51 27025646194524672;32344065934415 -51 27025646192427520;36214790301\
    01 -51 27025646060306944;-18192531531073 -50 27025646058209792;4738591356419 -51 270256460\
    51918336;49740606680511 -50 27025645993198080;-95907761215423 -51 27025645991100928;-49867\
    06141825 -49 27025645984809472;-47120301027873 -50 27025645980615168;17379568658073 -50 27\
    025645978518016;7139976391523 -51 27025645926089216;-9145414679929 -49 27025645923992064;5\
    5778394625101 -50 27025645917700608;-21327379712429 -50 27025645913506304;-23153000006149 \
    -49 27025645911409152;-31898048465 -40 27025645909312000;72495879553629 -51 27025645791871\
    488;50314262670113 -51 27025645789774336;24064857397759 -50 27025645779288576;69946275607\
    7 -46 27025645777191424;5531619607697 -47 27025645775094272;445522616690283 -51 2702564417\
    7063937;973623014379225 -51 27025643845714432;198472632017525 -49 27025643845713928;202376\
    657267065 -49 27025643843616776;4019168296839 -46 27025643843616769;233940839108373 -51 27\
    025643841523712;501518104828613 -51 27025643841519617;36543527364685 -50 27025643837325320\
    \x3b638316368249991 -51 27025643837325313;197270611285749 -51 27025643833131520;5239531908\
    65603 -51 27025643833131009;399977212900429 -51 27025643831034368;319608651227033 -51 2702\
    5643831033864;396182771797839 -50 27025643774410753;11771436670027 -50 27025643763929088;4\
    91839132159833 -51 27025643763925504;265574606199505 -50 27025643763925000;71632735599739\
    5 -51 27025643763924993;42286552653137 -49 27025643761827841;-19941135886821 -51 270254402\
    37421056;-47494948145709 -50 27025440235323904;-42656994360183 -51 27025440036094464;-3541\
    95700007 -50 27025440033997312;-12442825439151 -50 27025439966888448;-13984590570271 -51 2\
    7025439899779584;31584442589181 -51 27025439893488128;-1893993098073 -50 27025439891390976\
    \x3b-124552944809543 -51 27025439767659008;-97054425031855 -51 27025439765561856;-30958598\
    786401 -51 27025439761367552;1375097027425 -49 27025439759270400;-26776673370347 -51 27025\
    439757173248;-38162882614511 -51 27025439755076096;-20764591049145 -49 27025439752978944;-\
    726063439359 -46 27025439750881792;-3448178268709 -48 27025439631344128;-37278086557919 -5\
    1 27025439620858368;-63459333605307 -51 27025439616664064;-3103470859689 -47 2702543788861\
    0816;-23675945484141 -51 27025437886513664;-29295792165267 -51 27025437882322944;-45247893\
    515961 -51 27025437880225792;-38653846607563 -51 27025437813116928;22178866605733 -51 2702\
    5437746008064;-2939113086119 -49 27025437746004480;45549469087153 -51 27025437743907328;-2\
    1823510413013 -51 27025437613887488;-2520897586429 -46 27025437613883904;-34640500719325 -\
    50 27025437611790336;-59251829613633 -51 27025437611786752;-1985777730451 -47 270254376096\
    89600;300790548131 -47 27025437607592448;-6528538855657 -50 27025437605495296;-86757182578\
    13 -50 27025437603398144;-46225410851513 -50 27025358498824200;-79971926661325 -51 2702535\
    8492532744;-2345638377059 -49 27025358431715336;29161850747897 -51 27025358425423880;28519\
    21393901 -49 27025358291206152;48550897141155 -51 27025358289109000;-57277086563515 -51 27\
    025358156988424;1036544772385 -48 27025358150696968;-212429733884701 -51 27025358029062152\
    \x3b21009641757433 -51 27025358026965000;-69968795736401 -50 27025358022770696;41660262371\
    281 -50 27025358020673544;-4093902001923 -51 27025358016479240;-97507403704555 -51 2702535\
    8012284936;-82847221906353 -51 27025358010187784;-63692353389447 -51 27025358008090632;-78\
    33354841391 -49 27023792712744960;-51616366349717 -51 27023792710619136;52941664928591 -5\
    0 27023792708521984;-11986337575039 -51 27023792702259200;3202076022851 -48 27023792700162\
    048;3879785672793 -51 27023792578527232;-1560349673825 -47 27023792574332928;222785508241\
    7 -48 27023792574304256;10169858261619 -51 27023792572207104;-1986974019233 -49 2702379257\
    0109952;-13874277239363 -50 27023792565944320;-5450524868243 -50 27023792563847168;-760390\
    5187933 -49 27023792561750016;-8421288767995 -51 27023655542198272;-5508379383905 -51 2702\
    3655540101120;-18236231812885 -51 27023655538003968;9445392393647 -50 27023655407980544;96\
    485096268089 -50 27023655403786240;-5667596297501 -51 27023655399591936;2209106331381 -51 \
    27023655273791488;-2385257274011 -45 27023655271665664;81062283035 -46 27023655269597184;-\
    6009079242305 -48 27023655269568512;-10817711443065 -50 27023655265402880;123503418307871 \
    -50 27023655265374208;-352995812287667 -51 27023655263277056;1346537538957 -49 27023655261\
    208576;-21891759635645 -48 27023655261179904;18263073048531 -51 27023655202459648;73597110\
    58613 -49 27023655198265344;18816854475689 -51 27023655194099712;-55674212228677 -50 27023\
    655194071040;29698936608789 -51 27023655139573760;19091431338537 -51 27023655135379456;961\
    99073065165 -51 27023655135350784;4894882599317 -51 27023655131185152;3432643093823 -50 27\
    023655131156480;-6113569084897 -50 27023655126990848;27200065720807 -49 27023655126962176;\
    -8012376787277 -50 27023655124893696;-10028975178765 -51 27023655124865024;1982115033637 -\
    51 27023655122796544;43665700442809 -51 27023646683856896;-32929923360661 -51 270236466838\
    24136;-18311686693349 -49 27023646683824129;-175389122981193 -51 27023646681726977;2597775\
    6525407 -50 27023646679633920;-13851868844711 -51 27023646679629832;-23428684607023 -50 27\
    023646673338369;3237958102725 -51 27023646671273984;-39286691092583 -49 27023646671241224;\
    28155059424783 -51 27023646549639168;-104156697107949 -51 27023646549606401;-5760127552608\
    5 -50 27023646545444864;3024545235843 -48 27023646545416192;-152106446999641 -51 270236465\
    45412104;-195807733812719 -51 27023646545412097;11583925601653 -51 27023646541221888;-7028\
    5566838295 -49 27023646541217793;-3868841051703 -51 27023646537056256;-2324681955629 -44 2\
    7023646537023496;-108413523230859 -51 27023646537023489;-10139696097133 -51 27023646532861\
    952;-213405305780627 -51 27023646532829185;176896267788107 -50 27023586818527232;204050697\
    692455 -50 27023586552188928;431338482648751 -51 27023586550091776;293136640896857 -51 270\
    23586543800320;197473828688999 -50 27023586541703168;152212329776841 -51 27023586415874048\
    \x3b120231637006359 -50 27023586407485440;63675140082433 -50 27023586405388288;63527923535\
    21 -51 27023243225337856;-22095274352461 -48 27023243221143552;-291532798971 -48 270232430\
    91120128;-114121304550219 -50 27023243086925824;-30289103585215 -51 27023243084828672;-118\
    34195378333 -49 27023243082731520;543264682339 -46 27023243024011264;-21812815497917 -51 2\
    7023243019816960;-11243444995363 -51 27023243015622656;12177655329937 -51 2702324295690240\
    0;-77776289504943 -49 27023242952708096;-154898545230079 -50 27023242948513792;-4257911480\
    5389 -51 27023242946416640;-52278715980731 -49 27023242944319488;33020958067493 -51 270232\
    42822684672;-145012637600851 -50 27023242818490368;-94688447656985 -51 27023242816393216;-\
    84514042452999 -50 27023242814296064;-70666044755341 -51 27023242812198912;-47921478888346\
    9 -51 27023242810101760;-65046505507001 -51 27023242808004608;-109634926750671 -51 2702324\
    2805907456;-23407543004119 -51 27023234635403264;-54463528139181 -50 27023234631208960;-10\
    2033433017255 -51 27023234564100096;18452219113489 -50 27023234501185536;-20510394909489 -\
    51 27023234496991232;600958345009 -48 27023234494894080;25754659587065 -51 270232344927969\
    28;-36010920112065 -51 27023234434076672;-48120407279993 -51 27023234429882368;-9116167908\
    8833 -51 27023234427785216;-1809188385837 -48 27023234425688064;-1157805172433 -46 2702323\
    4366967808;-42335517872345 -51 27023234362773504;-21347334042613 -49 27023234360676352;-22\
    36108449465 -51 27023234358579200;11837323856179 -50 27023234356482048;13268658590167 -50 \
    27023234354384896;35520056104939 -50 27023234232750080;-62701396164901 -51 270232342285557\
    76;-5980667951533 -47 27023234226458624;-62729332719073 -51 27023234224361472;-14802337452\
    151 -51 27023234222264320;775917239067 -48 27023234220167168;-26070263112161 -50 270232342\
    15972864;23357951820283 -51 27023103773114880;-11404230119779 -51 27023103638897152;-30142\
    886401829 -51 27023103504679424;32344065934415 -51 27023103500485120;-30802489792963 -51 2\
    7023103496290816;3621479030101 -51 27023103437570560;4738591356419 -51 27023103433376256;-\
    18192531531073 -50 27023103429181952;72495879553629 -51 27023103370461696;50314262670113 -\
    51 27023103362073088;24064857397759 -50 27023103359975936;49740606680511 -50 2702310330335\
    2832;-4986706141825 -49 27023103299158528;-95907761215423 -51 27023103294964224;-471203010\
    27873 -50 27023103292867072;699462756077 -46 27023103290769920;17379568658073 -50 27023103\
    288672768;7139976391523 -51 27023103169135104;55778394625101 -50 27023103164940800;-914541\
    4679929 -49 27023103160746496;-21327379712429 -50 27023103158649344;5531619607697 -47 2702\
    3103156552192;-23153000006149 -49 27023103154455040;-31898048465 -40 27023103150260736;445\
    522616690283 -51 27023086593245248;233940839108373 -51 27023086257701376;501518104828613 -\
    51 27023086257700928;4019168296839 -46 27023086253506624;973623014379225 -51 2702308612348\
    3648;198472632017525 -49 27023086123483200;638316368249991 -51 27023086119289344;365435273\
    64685 -50 27023086119288896;202376657267065 -49 27023086115094592;197270611285749 -51 2702\
    3086112997888;523953190865603 -51 27023086112997440;399977212900429 -51 27023086108803584;\
    319608651227033 -51 27023086108803136;396182771797839 -50 27023085989265472;1177143667002\
    7 -50 27023085978780160;716327355997395 -51 27023085978779712;491839132159833 -51 27023085\
    974585856;265574606199505 -50 27023085974585408;42286552653137 -49 27023085970391104;-3288\
    4943196959 -51 27022693060579328;23638834087945 -49 27022693058482176;274981820023 -46 270\
    22693052219392;48793596063477 -51 27022693050122240;161385775830847 -51 27022143573200896;\
    -3373405691875 -49 27022143571103744;11477406051123 -49 27022143503994880;53560922168347 -\
    49 27022143304765440;-21980359945811 -49 27022143302668288"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-121377399636119 -51 2702214330\
    0571136;-244195549404439 -51 27022143296376832;-21891759635645 -48 27022143294279680;17689\
    6267788107 -50 27021868693196800;152212329776841 -51 27021868558979072;63675140082433 -50 \
    27021868556881920;204050697692455 -50 27021868426858496;431338482648751 -51 27021868424761\
    344;120231637006359 -50 27021868420567040;293136640896857 -51 27021868418469888;1974738286\
    88999 -50 27021868416372736;5163161039961 -49 22519061493579785;27071825866257 -51 2251906\
    1489386048;2269986638395 -51 22519061489385481;-26975103031587 -51 22519061487288329;-4581\
    113337319 -49 22519061155938880;11673301707961 -49 22519061155938313;-38070526408699 -51 2\
    2519061151744576;9181882802009 -51 22519061151744009;1491597652505 -47 22518543813710336;2\
    09758180015 -43 22518543813705737;32886234238095 -51 22518543811613184;6612443280703 -51 2\
    2518543811608585;30897269152567 -51 22518543805321728;-5559458504939 -50 22518543805317129\
    \x3b3877150655099 -49 22518543679492608;30365182986289 -51 22518543679488065;7990972797075\
    1 -51 22518543677395456;51949473003659 -51 22518543677390913;13747986145121 -50 2251854367\
    7390857;-10073842919619 -51 22518543675298304;71878675312161 -51 22518543675293705;5226431\
    7619155 -51 22518543673201152;21638034241247 -51 22518543673196609;21261928886263 -51 2251\
    8543671104000;74680825137203 -51 22518543671099457;10294328499915 -51 22518543671099401;-1\
    6042800366109 -51 22518543669006848;7879335221063 -51 22518543669002249;-14635153200403 -5\
    1 22518543666909696;-13658239899753 -51 22518543666905153;-4736598468997 -51 2251847321518\
    1320;-3741396840809 -48 22518472946749504;53173328654893 -51 22518472946745864;25244030324\
    579 -50 22518472879640640;21136226443633 -51 22518472879637000;8667837706925 -49 225184728\
    77543488;-6814699976199 -48 22518472877539848;7465926970681 -48 22518472873345544;73300098\
    18087 -48 22518472871252032;-34906481253317 -50 22518472871248392;-139572788434289 -51 225\
    18472869154880;-1018885416307 -51 22518472869151240;-4150303139409 -50 22518472745419272;-\
    23392937718213 -50 22518472737034304"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1

theorem checked : ReplayPlan326337.merge 671
    (certificateNumeral% "308732631615332799198340062693856922560720398071765108264895836483140\
    4785284549270954260931749562321322904452897835779447155389995509208197575262592467525517\
    1288315322605755766476446061136504275690779785130492613026933582653688444287452055168871\
    2641422440767964440097902850456507733")
    (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0004.rows.take 305)
      (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0005.rows.take 366) = rows
      := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0002Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0002Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-32490142735467 -51 22518472737030664;-36\
    402141738457 -50 22518472734937152;-1597691924667 -51 22518472734933512;-9627608133375 -51 225\
    18472730739208;494101483681 -45 22518268797391360;-6267942306067 -50 22518268797387328;1147484\
    1206673 -50 22518268797387272;-96780359621629 -51 22518268797387264;24422189898687 -51 2251826\
    8797386824;25402225519241 -50 22518268797386761;-8650713691649 -51 22518268795294208;138092497\
    79709 -51 22518268795290176;-13767801896817 -50 22518268795290113;106334631500821 -51 22518268\
    795290112;34487784618461 -51 22518268795289665;-30412715612735 -51 22518268791099904;-43406111\
    780239 -51 22518268791099400;-1840819270519 -50 22518268791099392;118394981334549 -51 22518268\
    791095368;-66610917661325 -51 22518268791095305;-140208562664365 -51 22518268789002752;4884803\
    59339 -48 22518268789002304;-227717049951 -50 22518268789002241;-35023328662465 -50 2251826878\
    9002240;-36615739694193 -51 22518268788998209;-114816602224921 -50 22518131559760392;-43502059\
    177981 -50 22518131559760384;-85897700466749 -51 22518131559759944;-25101172303419 -51 2251813\
    1557663296;-6593084513889 -47 22518131557663240;-25751608681731 -49 22518131557663232;-3333047\
    3983903 -51 22518131557662792;-34445071775379 -50 22518131490554432;-14431337266467 -49 225181\
    31490554376;251566322935 -50 22518131490554368;-62930113794317 -50 22518131490553928;-20562997\
    896513 -51 22518131358437888;-30600164228191 -48 22518131358433856;-27430915874795 -49 2251813\
    1358433800;-95243481980539 -49 22518131358433792;-226344125779103 -51 22518131358433352;-25605\
    588319019 -49 22518131356340736;-53535867112745 -51 22518131356336704;-31397170049151 -48 2251\
    8131356336648;-2352595791813 -44 22518131356336640;-42073418376991 -51 22518131356336200;78479\
    736524529 -50 22518131354243584;-68793020103981 -51 22518131354239552;-55587997725879 -50 2251\
    8131354239496;-196214778141133 -51 22518131354239488;-102735861254497 -50 22518131354239048;11\
    202256763819 -50 22518131352146432;-211913902780267 -51 22518131352142344;-279956023447363 -5\
    0 22518131352142336;-42019906217543 -50 22518131352141896;-100827353751865 -51 225181313500492\
    80;-69339991147269 -50 22518131350045248;-74823635343597 -51 22518131350045192;-33741766647490\
    5 -51 22518131350045184;-46303633179347 -51 22518131350044744;60898609605171 -50 1801446300948\
    8969;2868701478085 -46 18014463009488905;28132396710447 -51 18014463005295680;-10509901256441 \
    -50 18014463005295169;30419201892677 -51 18014463005295168;-27680974409083 -50 180144630052951\
    13;41235295977301 -51 18014463005294665;34968745150499 -51 18014463005294601;-13561645968035 -\
    51 18014463003197961;-14291907946221 -50 18014463003197513;237231262575493 -52 180144630031974\
    57;-19122991925499 -48 18014463003197449"

theorem checked : ReplayPlan326337.merge 83 218279708915544372722163518684550144
    ((EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0004.rows.drop 305).take 55)
      ((EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0005.rows.drop 366).take 28) =
      rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0002Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0002



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0004.source ++
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0005.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(305, 366,
    (certificateNumeral% "308732631615332799198340062693856922560720398071765108264895836483140\
    4785284549270954260931749562321322904452897835779447155389995509208197575262592467525517\
    1288315322605755766476446061136504275690779785130492613026933582653688444287452055168871\
    2641422440767964440097902850456507733")), (55, 28, 218279708915544372722163518684550144)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0002Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0002Slice001.rows

theorem rowsMatch : ReplayPlan326337.slices schedule
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0004.rows
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0005.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0004.rows.drop 360 =
    [] := List.drop_eq_nil_of_le (by decide +kernel)
  have rightEnd : EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0005.rows.drop 394 =
    [] := List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan326337.slices, List.drop_drop, Nat.reduceAdd,
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0002Slice000.checked,
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0002Slice001.checked, leftEnd,
    rightEnd, List.append_nil, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0004.checked.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0005.checked).trans
    (ReplayPlan326337.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0004.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0005.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0004.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0005.keysMatch).trans
    (ReplayPlan326337.sliceKeys _
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0004.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0005.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0002
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0003Slice000



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-42286572994001 -50 27030323413910016\
    \x3b-21597101915339 -51 27030323411812864;-25872433293603 -50 27030323407622144;2768931191\
    21 -46 27030323407618560;62117691069607 -51 27030323405521408;-11262560271689 -51 27030323\
    139186688;-47190922323233 -50 27030323139183104;31652027579619 -51 27030323137085952;-2029\
    8204113889 -51 27030323009163264;-4823959359765 -50 27030323009159680;-3774107286803 -48 2\
    7030323002871808;52731341804655 -51 27030323002868224;14347513906217 -51 27030319320272896\
    \x3b-49197966258639 -51 27030319320269312;34257030158043 -51 27030319318175744;-1964161954\
    285 -47 27030318850539520;-8271614073267 -49 27030318850510848;-8972300165353 -49 27030318\
    850507264;-18629482394917 -51 27030318848442368;23876607283123 -51 27030318848413696;-3669\
    317157745 -51 27030318848410112;-36095009030339 -51 27030318844219392;-39655060609171 -50 \
    27030318844215808;-4071038016381 -51 27030318842118656;-9716886871165 -49 2703031883585945\
    6;-32118915324381 -51 27030318835827200;-3496087122113 -50 27030318833730048;-24712970923\
    1 -45 27030318714195968;-11600990996585 -50 27030318714192384;-203876070063 -47 2703031869\
    9544576;-18881770706865 -50 27030318699512320;-48819226277031 -50 27030316696731656;243998\
    27008297 -49 27030316696731649;-3815455445789 -50 27030316688375808;32825267270997 -49 270\
    30316688343552;-87495826050749 -51 27030316688343048;111555862126799 -50 27030316688343041\
    \x3b293187121284389 -51 27030316686245889;-11262560271689 -51 27025991803109376;-104640501\
    133775 -51 27025991803080704;35155041138865 -51 27025991800983552;40404751360421 -50 27025\
    991792594944;8109575257831 -51 27025991670988800;-10562355694523 -48 27025991670960128;442\
    7396263377 -49 27025991668862976;-61107488941123 -50 27025991666794496;-79990733723793 -5\
    1 27025991666765824;-12127902545323 -48 27025991664668672;-18427884999735 -50 270259916625\
    71520;-150815019539407 -51 27025991658405888;29114723682147 -51 27025991658377216;-6065573\
    424433 -48 27025991656308736;873042137309 -47 27025991656280064;8260799214003 -47 27025991\
    654182912;-30707445324369 -51 27025991599685632;-4823959359765 -50 27025991599656960;-1134\
    252615149 -47 27025991595491328;-55353248337823 -51 27025991595462656;-3774107286803 -48 2\
    7025991591297024;61264251337005 -51 27025991591268352;-61720244837173 -51 2702599158710272\
    0;39968050123313 -50 27025991587074048;-10205500787447 -50 27025925568725000;-406806572571\
    41 -50 27025925566627904;1298019230023 -49 27025925367398464;-31870098950261 -51 270259253\
    67398408;-14478674954795 -49 27025925365301312;-25402140502125 -51 27025925361106952;-2894\
    691036251 -50 27025925359009856;-17894222158347 -51 27025925098962952;-1608520457119 -49 2\
    7025925096865856;-11632894964527 -51 27025925092671496;-8382570311411 -51 2702592509057440\
    0;10018315763843 -50 27025925029756992;27053421694699 -51 27025925023465536;-4137654154128\
    3 -51 27025924962648128;-17669287001531 -50 27025924956356672;-31990473457061 -51 27025923\
    421241352;-13169893922153 -49 27025923419144256;-32609769979509 -50 27025923352068096;1413\
    3643382011 -51 27025923352039424;-47886611681611 -51 27025923349970944;15132979034383 -51 \
    27025923219947520;-751046116561 -51 27025923219918848;-1130923793119 -50 27025923219914816\
    \x3b-31959517975667 -49 27025923219914760;27384770908627 -49 27025923217850368;-1327937175\
    71205 -51 27025923217817664;8751274388203 -51 27025923215753216;-4317123506889 -51 2702592\
    3215724544;-17592923548677 -51 27025923213656064;-14775804949 -44 27025923213627392;-24390\
    276592581 -49 27025923213623304;19891181274971 -50 27025923211558912;-23980470726181 -50 2\
    7025923211526208;-36095009030339 -51 27025923083632640;-4195941074209 -47 2702592308360396\
    8;-12297124919337 -49 27025923081535488;-14615280050061 -51 27025923081506816;-13028558105\
    7481 -51 27025923077341184;-38904649923999 -50 27025923077312512;65697254564433 -50 270259\
    23073118208;25625471898323 -51 27025922951512064;-4039614127345 -47 27025922951483392;-484\
    53699521197 -51 27025922951479304;53842079602967 -51 27025922949386240;-8326274503367 -51 \
    27025922949382208;17433417123169 -51 27025922947317760;-29739701035129 -51 270259229472890\
    88;-26122107927673 -51 27025922945220608;4831528655875 -51 27025922945191936;-334407947229\
    49 -51 27025922945187848;-9195070379859 -51 27025922943123456;-3925605643749 -50 270259229\
    43094784;-3552814984249 -50 27025922943090752;-67348496553029 -51 27025922938929152;537370\
    22216281 -51 27025922938900480;-7771444249091 -51 27025922936832000;17095497991301 -50 270\
    25922936803328;38157869819487 -51 27025922934706176;954778552455 -50 27025922882273344;501\
    7937147697 -47 27025922880208896;-11600990996585 -50 27025922880180224;9988982268249 -48 2\
    7025922876014592;4729032731667 -49 27025922875985920;-1800919733741 -49 27025922875981888;\
    -203876070063 -47 27025922871820288;-37103975220931 -50 27025922871791616;-18691566887375 \
    -51 27025922867625984;30293273778049 -51 27025922867597312;-114284625373135 -51 2702592127\
    3757704;-31635087211945 -49 27025921271660608;-43283335103663 -50 27025920803995712;-97127\
    136857357 -51 27025920803995656;-92610618374041 -50 27025920801898560;-18801740308317 -51 \
    27025920797704200;-41134847720121 -51 27025920795607104;-29403015354131 -51 27025920789315\
    592;-37058417984779 -51 27025920787218496;4897188097481 -50 27025920667680832;-62881562808\
    37 -51 27025920653000768;-6288026628393 -49 27025918788632640;-2384824855989 -47 270259187\
    88632584;-88890411457431 -50 27025918786539520;4956632842785 -49 27025918778150912;6576008\
    613921 -49 27025918652350464;-47077064117887 -49 27025918652321792;325691157327313 -51 270\
    25918652317760;343143915332635 -51 27025918652317704;255116831956499 -51 27025918650220552\
    \x3b116096591263391 -50 27025918643961856;-128205326359489 -50 27025918643933184;197623394\
    630469 -51 27025918643929096;43380668329989 -49 27025918641864704;123485280305777 -51 2702\
    5918641836032;-52387648547233 -49 27025918641831944;265198868701681 -51 27025918639734792;\
    -40387550575261 -50 27025715182436360;-18432623265303 -51 27025715115327552;-650977274789\
    9 -51 27025715115327496;-34161163860843 -51 27025715113230400;-12903635836327 -49 27025714\
    914000904;-35416081226191 -51 27025714911903808;11082018148639 -50 27025714846892040;-4284\
    156457413 -49 27025714844794944;-74405986677465 -50 27025714712674312;-17793544379 -45 270\
    25714710577216;16980004674629 -51 27025714710577160;-14182359924715 -50 27025714704285704;\
    22957757463087 -51 27025714702188552;-150381513593 -42 27025714697994248;-931464619577 -4\
    9 27025714645565504;-63136529069417 -51 27025714645565448;-7017569712333 -48 2702571464346\
    8352;-2439953181221 -48 27025714637176896;-13588246727633 -51 27025714635079744;-526659588\
    3313 -51 27025714630885440;-30142770211525 -50 27025714630885384;-5071567157547 -50 270257\
    14628788288;-6170520181675 -51 27025714511347720;-38056768191777 -50 27025714509250624;-15\
    298020245803 -50 27025714496667656;-53240196787215 -51 27025714494570560;-45202115831137 -\
    51 27025712896540673;1195939719263 -47 27025712766517256;-677331979833 -49 270257127644201\
    60;-8374162001187 -49 27025712762323008;-4797781262011 -50 27025712762322945;15258594983 -\
    51 27025712758128704;36850190978981 -51 27025712695214081;8203485883339 -50 27025712691019\
    840;-12418838818435 -50 27025712565190664;6765711520279 -49 27025712563093568;-34068850666\
    29 -51 27025712563093512;4716066596777 -49 27025712556802056;20487044442191 -50 2702571255\
    4704904;175819170425 -46 27025712550510600;-3115258984247 -48 27025712493887552;2408401904\
    6781 -51 27025712493887489;8133516830339 -49 27025712489693248;9881469579943 -49 270257124\
    87596096;16401777537727 -51 27025712483401792;19072412589289 -51 27025712483401736;-467067\
    7335233 -51 27025712481304640;18853820964347 -51 27025646462959624;-3080827452619 -51 2702\
    5646395850816;49736255145625 -51 27025646395850760;-41404359335617 -51 27025646393753664;1\
    606951391641 -47 27025646194524168;-37773092541137 -51 27025646192427072;2953927667349 -5\
    1 27025645993197576;-8264561776011 -51 27025645991100480;26609599171043 -50 27025645991100\
    424;2191401710285 -49 27025645984808968;-46589798183829 -51 27025645978517512;-93324441811\
    23 -51 27025645926088768;-8413082592593 -49 27025645926088712;-65346936642793 -51 27025645\
    923991616;-6760258638917 -49 27025645917700160;-11291494529901 -51 27025645911408704;-1180\
    6385346499 -51 27025645911408648;343686497923 -48 27025645909311552;-14116922218417 -51 27\
    025645791870984;-27889462031 -46 27025645789773888;-21147569444709 -50 27025645777190920;-\
    1813839304195 -51 27025645775093824;-10205500787447 -50 27025440237420552;-40680657257141 \
    -50 27025440235323456;-17894222158347 -51 27025440036093960;-1608520457119 -49 27025440033\
    996864;10018315763843 -50 27025439966888000;1298019230023 -49 27025439767658560;-318700989\
    50261 -51 27025439767658504;-14478674954795 -49 27025439765561408;-11632894964527 -51 2702\
    5439761367104;-8382570311411 -51 27025439759269952;27053421694699 -51 27025439757172800;-2\
    5402140502125 -51 27025439752978440;-2894691036251 -50 27025439750881344;-41376541541283 -\
    51 27025439631343680;-17669287001531 -50 27025439616663616;-48453699521197 -51 27025437888\
    610312;-8326274503367 -51 27025437886513216;-31990473457061 -51 27025437882318856;-1316989\
    3922153 -49 27025437880221760;954778552455 -50 27025437813112896;-35702642309187 -51 27025\
    437613883456;-31959517975667 -49 27025437613883400;-139899347539703 -51 27025437611786304;\
    -1800919733741 -49 27025437609689152;-24390276592581 -49 27025437605494792;-2398047072618\
    1 -50 27025437603397696;-114284625373135 -51 27025358498824704;-31635087211945 -49 2702535\
    8492536832;-2715241654495 -48 27025358431715840;-48012190452053 -51 27025358425427968;4897\
    188097481 -50 27025358156992512;-43283335103663 -50 27025358029066240;-75405203621397 -51 \
    27025358029062656;-18801740308317 -51 27025358026969088;-137209046296029 -51 2702535802277\
    4784;-41134847720121 -51 27025358020677632;-6288156280837 -51 27025358012289024;-294030153\
    54131 -51 27025358010188288;-37058417984779 -51 27025358008094720;8109575257831 -51 270237\
    92712744960;-94757502043493 -51 27023792712716288;-104748910768701 -50 27023792710619136;3\
    5155041138865 -51 27023792708521984;-99070152952201 -51 27023792702259200;-15777641390165 \
    -50 27023792702230528;661914132080721 -52 27023792700133376;-13942442526111 -51 2702379257\
    8498560;-133673036050189 -51 27023792574332928;-36530929935575 -50 27023792574304256;76803\
    707203797 -51 27023792572207104;-15258668084131 -51 27023792570109952;-110244832232637 -5\
    1 27023792565944320;104643244998687 -50 27023792565915648;100685593896789 -52 270237925638\
    47168;233583445147149 -52 27023792563818496;70055096354441 -51 27023792561721344;-17000104\
    631567 -51 27023655542226944;-751046116561 -51 27023655542198272;1027311345233 -50 2702365\
    5540129792;22440421375875 -50 27023655540101120;-135494164427267 -51 27023655540097025;-47\
    886611681611 -51 27023655538032640;-11626194433165 -48 27023655537999880;85662476351385 -5\
    1 27023655408009216;-25243785757157 -51 27023655403814912;-14775804949 -44 270236554037862\
    40;-1122117364967 -46 27023655403782152;5525332391899 -51 27023655399620608;2562547189832\
    3 -51 27023655273791488;-26229381003261 -50 27023655273762816;-5830575318449 -49 270236552\
    71694336;13518342672269 -50 27023655271665664;-107427748943 -42 27023655271661576;-3498793\
    3043297 -49 27023655271661569;-12297124919337 -49 27023655269597184;-14615280050061 -51 27\
    023655269568512;-45580576796357 -50 27023655269564424;-92313956435303 -51 2702365526540288\
    0;-72327825766057 -51 27023655265374208;877467427875 -50 27023655265370120;-2848094906836\
    9 -51 27023655263305728;47520376917073 -51 27023655263277056;-36483133159497 -50 270236552\
    63272961;65697254564433 -50 27023655261179904;-3562828973803 -51 27023655261175816;3157324\
    4874595 -49 27023655202488320;4729032731667 -49 27023655202459648;12430543600387 -49 27023\
    655198294016;-18691566887375 -51 27023655194099712;-1168314459131 -46 27023655194071040;14\
    478279404837 -49 27023655139545088;4044288557837 -50 27023655135379456;-3701743881155 -50 \
    27023655135350784;-129894938044409 -51 27023655135346696;4717206007529 -50 270236551311851\
    52;-4181894129753 -51 27023655131156480;-7771444249091 -51 27023655126990848;7252655660619\
    1 -51 27023655126962176;-39524293496445 -50 27023655126958088;31234927442109 -51 270236551\
    24865024;45150044063713 -51 27023655122767872;12567031258655 -47 27023650976694273;4371911\
    25441853 -51 27023650974597128;183662669012129 -51 27023650968305665;102892043710043 -49 2\
    7023650966208520;78970680426191 -49 27023650907488264;376591163935457 -51 2702365089909965\
    6;325691157327313 -51 27023646683856896;207387409603623 -51 27023646683828224;230607843255\
    215 -51 27023646681731072;-88890411457431 -50 27023646679633920;29978011677295 -48 2702364\
    6673371136;31723039578215 -51 27023646673342464;4956632842785 -49 27023646671245312;-25488\
    329623129 -51 27023646549610496;54089050529021 -50 27023646545444864;-43296747083033 -49 2\
    7023646545416192;-122054768138183 -51 27023646541221888;43380668329989 -49 270236465370562\
    56;-73987370268851 -49 27023646537027584;-6997063145677 -49 27023646532833280;231576539785\
    301 -51 27023586820620289;205910358558401 -51 27023586818523144;159121865317015 -51 270235\
    86552184840;91115584368563 -51 27023586552184833;33206991359701 -48 27023586550087688;5705\
    4723680511 -51 27023586543796225;112074107947199 -51 27023586541699080;177676555280885 -5\
    0 27023586415869960;130654875183517 -50 27023586407481352;-12903635836327 -49 270232432253\
    33768;-40387550575261 -50 27023243221139464;-35416081226191 -51 27023243091116544;-1843262\
    3265303 -51 27023243086922240;15654263549379 -51 27023243086921736;-4284156457413 -49 2702\
    3243084824640;-34161163860843 -51 27023243082727936;-14182359924715 -50 27023242956898312;\
    -74405986677465 -50 27023242952704008;-17793544379 -45 27023242948510208;9984440534429 -4\
    9 27023242948509704;-150381513593 -42 27023242944315400;-2439953181221 -48 270232428226810\
    88;-931464619577 -49 27023242818486784;-17326762312773 -49 27023242818486280;-135882467276\
    33 -51 27023242816389632;-38056768191777 -50 27023242816389184;-7017569712333 -48 27023242\
    814292480;-5266595883313 -51 27023242810098176;-2840049403583 -46 27023242810097672;-53240\
    196787215 -51 27023242808000576;-5071567157547 -50 27023242805903872;1195939719263 -47 270\
    23234635399176;-45202115831137 -51 27023234631204872;36850190978981 -51 27023234564096008;\
    -677331979833 -49 27023234501181952;-8374162001187 -49 27023234496987648;-4797781262011 -5\
    0 27023234496987144;8203485883339 -50 27023234494890496;15258594983 -51 27023234492793344;\
    4716066596777 -49 27023234366963720;-12418838818435 -50 27023234362769416;20487044442191 -\
    50 27023234360672264;6765711520279 -49 27023234358575616;-3406885066629 -51 27023234358575\
    112;175819170425 -46 27023234354380808;22674546016891 -51 27023234232746496;-311525898424\
    7 -48 27023234228552192;24084019046781 -51 27023234228551688;9881469579943 -49 27023234226\
    455040;9859521304465 -51 27023234224357888;16401777537727 -51 27023234220163584;1907241258\
    9289 -51 27023234220163080;-4670677335233 -51 27023234215969280;18853820964347 -51 2702310\
    3773114432;1606951391641 -47 27023103638896704;-3080827452619 -51 27023103504683008;497362\
    55145625 -51 27023103504678976;-37773092541137 -51 27023103500488704;-41404359335617 -51 2\
    7023103496294400;-14116922218417 -51 27023103370461248;-27889462031 -46 27023103362076672;\
    2953927667349 -51 27023103303352384;2191401710285 -49 27023103299158080;-8264561776011 -5\
    1 27023103294967808;26609599171043 -50 27023103294963776;-21147569444709 -50 2702310329076\
    9472;-46589798183829 -51 27023103288672320;-9332444181123 -51 27023103169138688;-841308259\
    2593 -49 27023103169134656;-6760258638917 -49 27023103164944384;-65346936642793 -51 270231\
    03160750080;-1813839304195 -51 27023103156555776;-11291494529901 -51 27023103154458624;-11\
    806385346499 -51 27023103154454592;343686497923 -48 27023103150264320;-10215673220909 -49 \
    27022693060579328;100685593896789 -52 27022693052219392;343662203888847 -52 27022693052190\
    720;500295126639037 -52 27022693050093568;-171401920106211 -51 27022143573196864;-11626194\
    433165 -48 27022143571100160;-26624036301533 -50 27022143304761856;-269846670217597 -51 27\
    022143304761408;-45580576796357 -50 27022143302664704;-38003713327971 -49 2702214329637280\
    0;-3562828973803 -51 27022143294276096;78970680426191 -49 27022126126989824;1256703125865\
    5 -47 27022126124892224;437191125441853 -51 27022126122795520;376591163935457 -51 27022126\
    120698368;183662669012129 -51 27022126116503616;102892043710043 -49 27022126114406912;2315\
    76539785301 -51 27021868695289920;205910358558401 -51 27021868693193216;177676555280885 -5\
    0 27021868558975488;159121865317015 -51 27021868426854912;91115584368563 -51 2702186842685\
    4464;33206991359701 -48 27021868424757760;130654875183517 -50 27021868420563456;5705472368\
    0511 -51 27021868418465856;112074107947199 -51 27021868416369152;10596881915139 -51 225190\
    61493579848;-2412603786327 -48 22519061493579841;18429555309005 -50 22519061489385985;5186\
    761746681 -50 22519061489385537;17958760364641 -51 22519061487288840;7273779685809 -50 225\
    19061487288392;2654598699109 -51 22519061155938824;-55065319328937 -51 22519061155938376;-\
    4596442936011 -51 22519061155938369;3560786270917 -50 22519061151744520"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-13771167492053 -5\
    1 22519061151744513;6336758011677 -51 22519061151744072;-2483575486915 -49 225185438137098\
    32;-16196196179923 -51 22518543813709825;4225097859911 -51 22518543813706241;2284799225785\
    1 -51 22518543811609096;36182725119101 -51 22518543811609089;18342851652245 -50 2251854380\
    5321224;3399362333589 -49 22518543805321217;8339915427737 -51 22518543805317633;2937821795\
    9431 -51 22518543679492160;1444579050745 -50 22518543679492097;52731019625 -51 22518543679\
    488576;-12989469177301 -51 22518543677395008;41174260814419 -51 22518543677394945;-2886312\
    151321 -51 22518543677391424;21899340750077 -51 22518543677391368;-43554374556843 -50 2251\
    8543677391361;10649581192357 -51 22518543675294272;-17488152502521 -51 22518543675294216;1\
    4222827026685 -51 22518543675294209;-2993763391667 -51 22518543673197120;15910069597679 -5\
    1 22518543673197057;11208012245681 -51 22518543671103552;9404383551505 -51 225185436711034\
    96;59001250085233 -50 22518543671103489;-389800463515 -50 22518543671099968;-865869093824\
    9 -51 22518543671099905;1985526358357 -51 22518543669006344;-7004481755523 -51 22518543669\
    006337;-403839776323 -51 22518543669002760;-1282241418783 -50 22518543666909248;8723961884\
    843 -51 22518543666909185;-5311095876859 -51 22518543666905664;1214147635349 -49 225184732\
    15181376;5161290885335 -51 22518473215180872;2840333403103 -51 22518472946749448;144174684\
    7347 -50 22518472946745920;-50897054670497 -50 22518472946745416;-3545527086275 -51 225184\
    72879641088;7768975139419 -51 22518472879640584;-18658585785955 -51 22518472879637056;2747\
    0535550541 -51 22518472879636552;5178993095741 -50 22518472877543936;-52597436064671 -51 2\
    2518472877543432;-15614526731315 -51 22518472877539400;-5942018728845 -51 2251847287334963\
    2;-17679912251029 -50 22518472873345600;548226474271 -47 22518472873345096;2211561426589 -\
    51 22518472871252480;1263958638927 -47 22518472871251976;-296265220409 -46 225184728712479\
    44;5739794610851 -50 22518472869155328;91343956002593 -51 22518472869154824"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1

theorem checked : ReplayPlan326337.merge 512
    (certificateNumeral% "391016501500244803644331129974440461526654145223404565350026017317563\
    7019897453882841990625553594146937894257522750508928771635467702998984079802601889137522\
    0743422348792924461294734367958236926249855114912545376819484933751805456867392693481322\
    382884864")
    (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0006.rows.take 187)
      (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0007.rows.take 325) = rows
      := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0003Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0003Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2190308245677 -49 22518472869150792;33693\
    292816989 -51 22518472745423360;9085711231627 -51 22518472745419328;-4690614638435 -51 2251847\
    2745418824;5908734403595 -50 22518472737034752;-1728262842161 -50 22518472737034248;-569411163\
    2311 -50 22518472737030720;6584625250163 -49 22518472734937600;-16219758198147 -50 22518472734\
    937096;12805981771861 -51 22518472734933568;-3549562714569 -51 22518472734933064;-123315854164\
    13 -51 22518472730743296;3249457724889 -51 22518472730739264;109054894677327 -51 2251826879738\
    7328;-166093193673477 -50 22518268797387272;-19117419610353 -50 22518268797387265;-36777319265\
    7925 -51 22518268797387264;89668241184741 -51 22518268795290176;44312806333649 -51 22518268795\
    290113;-143499896398655 -51 22518268795290112;18597608302383 -50 22518268791099400;-6052889602\
    2793 -51 22518268791099393;-42712948545185 -50 22518268791099392;43953661030177 -50 2251826879\
    1095816;19213682626975 -51 22518268791095809;-3719913908645 -49 22518268791095808;-13363492670\
    511 -51 22518268789002304;6354832591485 -47 22518268788998720;-1629168798605 -48 2251826878899\
    8657;242631359839227 -50 22518268788998656;-70252704265663 -51 22518131559763976;-452706938215\
    39 -50 22518131559760392;-139425006188797 -51 22518131559759880;-19691836767981 -49 2251813155\
    7666880;-7994977960155 -49 22518131557663296;-64179333327839 -50 22518131557662784;-7317002342\
    365 -48 22518131490558016;-16087194085159 -48 22518131490554432;-17956456930147 -49 2251813135\
    8437440;-43839483215277 -50 22518131358437384;-72202071030693 -51 22518131358433856;1910704233\
    6041 -50 22518131358433800;-23034786493677 -50 22518131358433344;-127980983566101 -50 22518131\
    358433288;-23856498655399 -49 22518131356340288;-88489868073367 -50 22518131356336704;-9384978\
    2195717 -51 22518131356336192;-81048578089307 -51 22518131354243136;-5191226864451 -47 2251813\
    1354239552;-81808956028765 -51 22518131352145928;-5136499264657 -51 22518131352142344;-9385670\
    8171851 -50 22518131352141832;-75688124237055 -51 22518131350048832;-103224550717261 -51 22518\
    131350045248;-325992389739 -44 22518131350044736;546435316627 -47 18014463009488976;3848750222\
    5 -50 18014463009488969;53848055420621 -51 18014463009488968;4118677975583 -49 180144630094889\
    62;-122695139379335 -51 18014463009488961;-178221606267 -51 18014463005295617;2327086427945 -4\
    9 18014463005295169;-400988202727 -47 18014463005295113;7900959806179 -50 18014463005295106;28\
    812405409767 -49 18014463005295105;644791488805 -47 18014463005294721;34912333168233 -51 18014\
    463005294657;18734457302407 -49 18014463003197968;3130258106193 -50 18014463003197961;94914981\
    431 -42 18014463003197960;42091010126617 -52 18014463003197576;10512115949881 -51 180144630031\
    97512"

theorem checked : ReplayPlan326337.merge 78 40675368211141973
    ((EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0006.rows.drop 187).take 16)
      ((EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0007.rows.drop 325).take 62) =
      rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0003Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0003



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0006.source ++
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0007.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(187, 325,
    (certificateNumeral% "391016501500244803644331129974440461526654145223404565350026017317563\
    7019897453882841990625553594146937894257522750508928771635467702998984079802601889137522\
    0743422348792924461294734367958236926249855114912545376819484933751805456867392693481322\
    382884864")), (16, 62, 40675368211141973)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0003Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0003Slice001.rows

theorem rowsMatch : ReplayPlan326337.slices schedule
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0006.rows
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0007.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0006.rows.drop 203 =
    [] := List.drop_eq_nil_of_le (by decide +kernel)
  have rightEnd : EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0007.rows.drop 387 =
    [] := List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan326337.slices, List.drop_drop, Nat.reduceAdd,
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0003Slice000.checked,
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0003Slice001.checked, leftEnd,
    rightEnd, List.append_nil, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0006.checked.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0007.checked).trans
    (ReplayPlan326337.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0006.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0007.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0006.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0007.keysMatch).trans
    (ReplayPlan326337.sliceKeys _
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0006.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0007.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0003
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0005Slice000



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-14422726682715 -51 27036852171047424\
    \x3b-10336627677303 -51 27036852171046920;-5407776084591 -51 27036851902611968;-1402671566\
    049 -48 27036851902611520;-1049130048585 -51 27036851835506688;-3031572685453 -50 27036851\
    835503104;-5114345515877 -50 27036851835502656;-557253103971 -50 27036851835502600;3913958\
    340997 -50 27036851833409536;3557571935577 -51 27036851833405448;5730218882935 -51 2703685\
    1829211648;-12409465305669 -50 27036851829211144;12718940163787 -51 27036851827114496;1513\
    278832269 -51 27036851827114048;268472750237 -47 27036851825017344;13126603463873 -51 2703\
    6851825016896;2600364315223 -50 27036851825016840;239124981 -50 27036851701285376;17962613\
    278483 -51 27036851701284872;-2789447881269 -50 27036851692896768;-9166143355907 -51 27036\
    851692896320;-1204191169053 -50 27036851690799616;-2442278535287 -50 27036851690799168;487\
    4820436757 -50 27036851690799112;-275711842547 -50 27036851686604808;-5427692841765 -50 27\
    036851499962368;-6314682226043 -50 27036851499958784;-13035537431043 -51 27036851499958336\
    \x3b3774377226189 -51 27036851499958280;-126429046647 -48 27036851497865216;-348261223462\
    5 -51 27036851497861128;-4322530989363 -50 27036851493670912;-5794728260285 -51 2703685149\
    3666880;2608403905725 -49 27036851493666824;1730070567067 -50 27036851491570176;-226711531\
    55549 -51 27036851491569728;-3415254890299 -50 27036851489473024;58512094947 -48 270368514\
    89472576;-1935672130807 -49 27036851489472520;1184252279219 -51 27036851485278272;34017637\
    13837 -50 27036851485278216;-998025189931 -50 27036851365744640;18913389692373 -51 2703685\
    1365741056;-5914019946033 -51 27036851365740608;1477910180799 -50 27036851365740552;-12941\
    387151795 -51 27036851363647488;1617848588825 -49 27036851363643400;3741632147001 -51 2703\
    6851359453184;1533905577379 -51 27036851359449152;-27909932634415 -51 27036851359449096;54\
    66210954985 -50 27036851357352448;-793039182641 -50 27036851357352000;1406021858341 -51 27\
    036851355255296;115661250339 -43 27036851355254848;3459649971575 -50 27036851355254792;415\
    195207943 -48 27036851351060544;-575966804177 -50 27036851351060488;-6623795475239 -51 270\
    36847808974848;-3350460868311 -50 27036847808970753;-3576926458753 -50 27036847806906368;-\
    2458360399991 -51 27036847806874112;-3041241306197 -50 27036847806873664;-8770604404619 -5\
    0 27036847806873601;-5066332560799 -50 27036847672688640;-737112684999 -49 270368476726599\
    68;1231472180969 -49 27036847672656384;3196956480339 -49 27036847672655936;-4336397054289 \
    -50 27036847672655880;-1545018021263 -48 27036847672655873;4372629012935 -50 2703684766846\
    5664;-2610966815645 -50 27036847668461632;7578445892719 -51 27036847668461569;-63654171771\
    7 -49 27036847339241472;-1191282344977 -50 27036847339208705;3985891145241 -50 27036847337\
    144320;-33762942896347 -51 27036847337112064;-15954788432477 -51 27036847337111616;7426089\
    36981 -49 27036847337111553;6144538284051 -51 27036847332950016;-18805481534957 -50 270368\
    47332917760;3121556333181 -51 27036847332917312;13710566629349 -51 27036847332917249;20005\
    52489133 -50 27036847322432000;7604514520497 -50 27036847322431552;-8051508285213 -51 2703\
    6847322431489;-4630438345491 -51 27036847272103936;866262425281 -50 27036847272100352;3144\
    97275955 -47 27036847272099904;4660862897079 -51 27036847272099848;-10612501586467 -51 270\
    36847270006784;5093172569541 -50 27036847270003200;-2267773640607 -49 27036847270002752;17\
    73415561587 -51 27036847270002696;-1333403066025 -50 27036847265812480;-3903040986867 -50 \
    27036847265808896;-17817079992645 -51 27036847265808448;-12174946221607 -50 27036847265808\
    392;9965316403649 -51 27036847263711296;7229121352253 -51 27036847261614592;-2313338497991\
    1 -51 27036847261614144;-751041465953 -48 27036847261614088;-3841447981631 -50 27036847255\
    323136;-8588719598397 -51 27036847255322688;394052206433 -49 27036847205023744;-1022714125\
    1075 -50 27036847204995072;-2448609879607 -51 27036847204991488;-19098738329181 -51 270368\
    47204991040;-4952008519095 -50 27036847204990984;-1183673135603 -51 27036847204990977;1534\
    424574515 -51 27036847202926592;-1417226929961 -48 27036847202897920;1347399216601 -50 270\
    36847202894336;-871431783641 -49 27036847202893888;-9485693766119 -51 27036847202893832;-1\
    111728352245 -49 27036847202893825;2770131936541 -49 27036847198732288;-2598668862389 -51 \
    27036847198703616;30699397607401 -51 27036847198700032;-1534866588529 -51 2703684719869958\
    4;3965612742559 -51 27036847198699528;3755659402099 -51 27036847198699521;416123245597 -4\
    8 27036847196602880;-14632465033027 -50 27036847196602432;-1986061048517 -51 2703684719660\
    2369;-54853086167 -44 27036847194505728;-7584636128159 -51 27036847194505280;-865392487051\
    1 -51 27036847194505224;2990030116879 -51 27036847190310976;11308072886539 -51 27036847190\
    310913;-60939201871 -50 27036847188214272;5818208714193 -51 27036847188213824;501697600061\
    7 -50 27036847188213761;-23254507112697 -51 27036847186117120;-4730240738201 -51 270368471\
    86116672;14648426086411 -51 27036847184019968;-304610803489 -47 27036847184019457;-1079455\
    725 -48 27036847068708864;-7596961256133 -50 27036847068680192;-4676598569203 -51 27036847\
    068676608;7418274731853 -49 27036847068676160;7248537011467 -51 27036847068676104;-2122419\
    212083 -49 27036847068676097;2558701070351 -50 27036847064485888;-7438043716279 -51 270368\
    47064481856;-26658134347617 -51 27036847064481793;3974075369095 -51 27036847053996544;-103\
    2680005385 -48 27036847053996096;19226285645539 -51 27036847053996033;-1408200602933 -51 2\
    7036847051899392;474236359397 -47 27036847051898944;7109321833227 -51 27036847049802240;-3\
    223922892853 -51 27036847049801729;-20573044459499 -51 27036845181239297;6426727483679 -5\
    1 27036845174947848;976425928499 -47 27036845174947841;-20283099456799 -50 270368450554101\
    84;4070511689855 -51 27036845055410177;-18434711968585 -51 27036845047025664;2080873005446\
    7 -51 27036845047021632;-19910861415829 -50 27036845047021576;-1455816803471 -49 270368450\
    47021569;3690184029533 -51 27036845042831360;5768564996131 -50 27036845042827328;-27059790\
    287647 -51 27036845042827265;-9924298901397 -50 27036845040762880;-14195124988833 -51 2703\
    6845040734208;7503421784719 -51 27036845040730624;-13736695369077 -51 27036845040730176;53\
    348829613039 -51 27036845040730120;-1957878737103 -51 27036845040730113;2167615465731 -50 \
    27036845038665728;1780315737381 -50 27036845038633472;11947072272235 -51 27036845038632968\
    \x3b-5065730960987 -49 27036845038632961;-3100693619981 -51 27036845036535872;-26901754569\
    65 -49 27036845036535809;-4068114912815 -51 27034513355866112;-6272994469615 -51 270345133\
    55833345;-2371160117605 -49 27034513288757248;-6094193187145 -51 27034513288724481;1227093\
    320171 -47 27034513286660096;172152568517 -51 27034513286631424;7842622254165 -51 27034513\
    286627392;-334143760311 -47 27034513286627329;-18910463936245 -51 27034513284562944;-23377\
    93698661 -48 27034513284534272;1580670223149 -51 27034513284530240;2884652624543 -50 27034\
    513284530177;13054228648629 -51 27034513091624960;635306346031 -51 27034513091592193;14154\
    16106397 -49 27034513087430656;-10403618887947 -51 27034513087397889;-1295043409775 -51 27\
    034513085333504;13367677020079 -51 27034513085304832;-4398133919367 -49 27034513085300737;\
    -5465349026805 -50 27034513083236352;-6763031509121 -49 27034513083207680;-115265478219 -5\
    1 27034513083204096;-5151653516627 -50 27034513083203648;-10650604286689 -50 2703451308320\
    3585;6753550985829 -51 27034513079042048;-1856936686317 -50 27034513079013376;-84375056939\
    3 -51 27034513079009281;5070259377351 -50 27034513076944896;-4232663213029 -51 27034513076\
    916224;-1486404780583 -50 27034513076912129;-19927379293101 -51 27034513020321792;-3105074\
    480735 -49 27034513020289025;-3450799825923 -48 27034513018195968;-3082414511929 -51 27034\
    513018191936;-1765992872615 -51 27034513018191873;-1533923572429 -51 27034513016127488;-54\
    248546669905 -51 27034513016098816;-1322975552425 -50 27034513016094784;-3647923067673 -4\
    9 27034513016094721;-246991022747 -48 27034513009836032;12540463191477 -51 270345130098073\
    60;17257352239573 -51 27034513009803776;191719007075 -46 27034513009803328;-1010832989117\
    9 -49 27034513009803265;132666375139 -51 27034513007710208;4466950582943 -51 2703451300770\
    6176;2114310519221 -51 27034513007706113;-874008146303 -49 27034512951087104;-111965483320\
    21 -51 27034512951083072;-2805809253035 -48 27034512948989952;-8241693984009 -51 270345129\
    48985920;-26597998087663 -51 27034512942698496;-9914501433451 -51 27034512942694912;-35636\
    73258391 -50 27034512942694464;-4156538486557 -50 27034512940601344;-2861843960789 -49 270\
    34512940597312;-2675450172235 -48 27034512823189504;11491906587 -49 27034512823156737;-164\
    5477943399 -49 27034512818995200;246073172151 -51 27034512818962433;-976917690947 -48 2703\
    4512816869376;10088544802231 -51 27034512816865281;-13269423749561 -50 27034512814800896;8\
    50603988355 -46 27034512814772224;-6301471674381 -51 27034512814768640;8319825076773 -50 2\
    7034512814768192;-15054552105507 -50 27034512814768129;10998785751449 -51 2703451281060659\
    2;-5539197191997 -51 27034512810577920;-1203666975791 -46 27034512810573825;-419289198433\
    5 -50 27034512808509440;-451904412707 -51 27034512808480768;14543513577889 -51 27034512808\
    476673;2077793987789 -48 27034512806383616;17740627158833 -51 27034512806380032;-103948388\
    64139 -51 27034512806379584;17271986045797 -50 27034512806379521;-17183880132655 -51 27034\
    512804286464;-89555717693 -51 27034512804282880;2162454103621 -49 27034512804282432;786422\
    0829577 -50 27034512802189312;-4627729785333 -49 27034512802185217;3853408514375 -51 27034\
    512800092160;19356684984091 -51 27034512800088065;-14422726682715 -51 27034507118907392;-1\
    0336627677303 -51 27034507118903304;-5427692841765 -50 27034506917609472;-6314682226043 -5\
    0 27034506917580800;-13035537431043 -51 27034506917576768;3774377226189 -51 27034506917576\
    712;-5407776084591 -51 27034506582036480;-1402671566049 -48 27034506582032448;-12642904664\
    7 -48 27034506577842176;-3482612234625 -51 27034506577838144;1730070567067 -50 27034506575\
    745024;-22671153155549 -51 27034506575740992;-1049130048585 -51 27034506514956288;-3031572\
    685453 -50 27034506514927616;-5114345515877 -50 27034506514923584;-557253103971 -50 270345\
    06514923528;-4322530989363 -50 27034506510733312;2608403905725 -49 27034506510729280;-5794\
    728260285 -51 27034506510729224;-3415254890299 -50 27034506508636160;58512094947 -48 27034\
    506508632128;-1935672130807 -49 27034506508632072;3913958340997 -50 27034506506567680;3557\
    571935577 -51 27034506506534920;5730218882935 -51 27034506502344704;-12409465305669 -50 27\
    034506502340616;12718940163787 -51 27034506498150400;1513278832269 -51 27034506498146368;2\
    68472750237 -47 27034506496053248;13126603463873 -51 27034506496049216;2600364315223 -50 2\
    7034506496049160;-998025189931 -50 27034506380738560;18913389692373 -51 27034506380709888;\
    -5914019946033 -51 27034506380705856;1477910180799 -50 27034506380705800;-12941387151795 -\
    51 27034506372349952;1617848588825 -49 27034506372317192;3741632147001 -51 270345063681556\
    48;1533905577379 -51 27034506368122944;-27909932634415 -51 27034506368122888;546621095498\
    5 -50 27034506363932672;-793039182641 -50 27034506363928640;1406021858341 -51 270345063618\
    35520;115661250339 -43 27034506361831488;3459649971575 -50 27034506361831432;239124981 -5\
    0 27034506313601024;17962613278483 -51 27034506313596936;1184252279219 -51 270345063073055\
    36;3401763713837 -50 27034506307305480;-2789447881269 -50 27034506296823808;-916614335590\
    7 -51 27034506296819776;-1204191169053 -50 27034506294726656;-2442278535287 -50 2703450629\
    4722624;4874820436757 -50 27034506294722568;415195207943 -48 27034506290528320;-5759668041\
    77 -50 27034506290528264;-275711842547 -50 27034506288431112;1798725680363 -48 27034504765\
    902848;-1582980337733 -47 27034504765898753;10089806666831 -50 27034504430387200;714229646\
    2337 -49 27034504430358528;-1048153832757 -50 27034504430354944;9790702583609 -51 27034504\
    430354433;-12596732735955 -51 27034504428261376;7492065893373 -51 27034504428257792;-94705\
    32769545 -49 27034504428257281;4039723041635 -50 27034504426164224;-4591242459649 -49 2703\
    4504426160640;-4673680140741 -51 27034504426160129;-34334287503981 -51 27034504417775616;3\
    886206801629 -50 27034504417772032;2738649144113 -49 27034504417771521;665853845073 -48 27\
    034504361152512;-5488745290647 -51 27034504361148928;-5164276579875 -50 27034504361148417;\
    -9551327562359 -51 27034504359051776;-99060134435 -43 27034504359051265;-12033337132105 -5\
    1 27034504354857472;494672465527 -47 27034504350666752;14198629599 -46 27034504350663168;-\
    1882206231287 -50 27034504350662657;13352064164217 -50 27034504229060608;-1524878053253 -5\
    1 27034504229031936;9933241135167 -51 27034504229027841;-4205158626141 -51 270345042269347\
    84;-11934336502319 -51 27034504226930689;8509757244537 -51 27034504224866304;-411304378016\
    9 -51 27034504224837632;680211339363 -50 27034504224834048;4923183565441 -49 2703450422483\
    3537;-696434403805 -51 27034504220639744;-3192715799245 -51 27034504220639233;-82819654897\
    1 -48 27034504218546176;6769100497429 -50 27034504218542081;1455002141937 -50 270345042164\
    49024;-10747655445235 -51 27034504216445440;-885943453849 -51 27034504216444929;-546866161\
    1787 -51 27034504214351872;355052110053 -48 27034504214348288;854552033775 -46 27034504214\
    347777;4595848435763 -50 27034504210157568;13606688183185 -50 27034504210153473;5124654733\
    7039 -52 27034375845577216;16420504321549 -51 27034375845576705;-15360745758319 -51 270343\
    75577145344;4424042064781 -50 27034375577141760;-6659680766119 -51 27034375577141249;-1358\
    596100521 -47 27034375570849793;23646424933773 -50 27034375568756736;12039326425919 -50 27\
    034375568753152;7572307446553 -49 27034375568752641;906479230207 -50 27034375447117825;438\
    9232344227 -51 27034375442927616;1369513438467 -48 27034375442924032;-3975860407983 -51 27\
    034375442923521;1692047717101 -51 27034375436636160;-29294587980113 -51 27034375436632065;\
    -505544415795 -51 27034375434539008;-4864739796573 -50 27034375434535424;3717003676067 -4\
    8 27034375434534913;26311350734611 -51 27034375432441856;50975236866071 -52 27034375432438\
    272;-1957707420477 -50 27034375375814657;960747992603 -47 27034375367430144;-1403048325305\
    7 -51 27034375367426049;-29650209701 -45 27034375363235840;-12539139410317 -50 27034375363\
    231745;28338941369053 -52 27034375361134593;-4630438345491 -51 27034373773623296;866262425\
    281 -50 27034373773594624;314497275955 -47 27034373773591040;4660862897079 -51 27034373773\
    590592;-10227141251075 -50 27034373769428992;-2448609879607 -51 27034373769400320;-1909873\
    8329181 -51 27034373769396736;-4952008519095 -50 27034373769396232;-3576926458753 -50 2703\
    4373767331840;-3041241306197 -50 27034373767303168;-2458360399991 -51 27034373767299584;-8\
    770604404619 -50 27034373767299136;-10612501586467 -51 27034373706514432;1773415561587 -5\
    1 27034373706481672;-17961610914927 -51 27034373700222976;-3350460868311 -50 2703437370019\
    0272;-9485693766119 -51 27034373700190216;-1333403066025 -50 27034373505187840;-7214775384\
    503 -50 27034373505155584;-12174946221607 -50 27034373505155080;-12731333983987 -51 270343\
    73498896384;3196956480339 -49 27034373498867712;3391022135347 -51 27034373498864128;-15450\
    18021263 -48 27034373498863680;3965612742559 -51 27034373498863624;-737112684999 -49 27034\
    373496799232;-4336397054289 -50 27034373496766472;4372629012935 -50 27034373490507776;-261\
    0966815645 -50 27034373490475520;7578445892719 -51 27034373490475016;2389815623473 -50 270\
    34373438050304;5185685156703 -51 27034373438046720;-14920420092011 -51 27034373431758848;-\
    4769646231743 -49 27034373431755264;-3387529223639 -51 27034373423370240;-3903040986867 -5\
    0 27034373423366656;7229121352253 -51 27034373303832576;-23133384979911 -51 27034373303828\
    992;-751041465953 -48 27034373303828544;-1079455725 -48 27034373299666944;5662975974509 -4\
    9 27034373299638272;-6130617348681 -50 27034373299634688;-8653924870511 -51 27034373299634\
    240;-2122419212083 -49 27034373299634184;3985891145241 -50 27034373297569792;-159547884324\
    77 -51 27034373297541120;-33762942896347 -51 27034373297537536;742608936981 -49 2703437329\
    7537088;-8870044691567 -50 27034373295472640;-1191282344977 -50 27034373295439936;72485370\
    11467 -51 27034373295439880;11261940424753 -51 27034373289181184;3121556333181 -51 2703437\
    3289152512;-45049006786193 -51 27034373289148928;13710566629349 -51 27034373289148480;-266\
    58134347617 -51 27034373289148424;-1000937848045 -51 27034373287055360;-9091096566195 -51 \
    27034373287051776;-1032680005385 -48 27034373284958208;3974075369095 -51 27034373284954624\
    \x3b19226285645539 -51 27034373284954120;7604514520497 -50 27034373282861056;200055248913\
    3 -50 27034373282857472;-8051508285213 -51 27034373282857024;9178311494359 -51 27034373169\
    611264;-1986061048517 -51 27034373169610760;1534424574515 -51 27034373163352064;-871431783\
    641 -49 27034373163323392;5684828550081 -51 27034373163319808;-1111728352245 -49 270343731\
    63319360;11308072886539 -51 27034373163319304;394052206433 -49 27034373161254912;-11836731\
    35603 -51 27034373161222152;2770131936541 -49 27034373154963456;30699397607401 -51 2703437\
    3154931200;3755659402099 -51 27034373154930696;-4730240738201 -51 27034373152837632;-23254\
    507112697 -51 27034373152834048;5818208714193 -51 27034373148643328"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "6987443429485 -51 2703\
    4373148639744;5016976000617 -50 27034373148639296;-3223922892853 -51 27034373148639240;146\
    48426086411 -51 27034373144445440;-304610803489 -47 27034373144444936;-20283099456799 -50 \
    27034356258177536;-10244696576521 -51 27034356253983232;-24330191381225 -51 27034356253982\
    784;-19910861415829 -50 27034356115603456;20808730054467 -51 27034356115574784;-1455816803\
    471 -49 27034356115571200;-18434711968585 -51 27034356115570752;-20573044459499 -51 270343\
    56109279296;-16087416753571 -51 27034356107214848;53348829613039 -51 27034356107186176;-14\
    195124988833 -51 27034356107182592;6426727483679 -51 27034356102988288;976425928499 -47 27\
    034356102987840;6967440303027 -50 27034355985580032;5768564996131 -50 27034355985547776;-1\
    364799453211 -50 27034355985547328;4070511689855 -51 27034355983450176;2167615465731 -50 2\
    7034355972997120;11947072272235 -51 27034355972968448;1780315737381 -50 27034355972964864;\
    -5065730960987 -49 27034355972964416;-3761181049223 -51 27034355968802816;-13736695369077 \
    -51 27034355968774144;7503421784719 -51 27034355968770560;-1957878737103 -51 2703435596877\
    0112;-3100693619981 -51 27034355964579840;-2690175456965 -49 27034355964575808;-3418364068\
    745 -51 27025923352035329;-22172741427387 -51 27025923349938184;11076297914909 -50 2702592\
    3349938177;-25964544686443 -51 27025923219914753;-28514348441797 -51 27025923217817601;257\
    51769146141 -51 27025923215720512;-3106455201333 -50 27025923215720456;-100335671647873 -5\
    1 27025923215720449;17063059543909 -50 27025923213623297;23436491522565 -50 27025923211526\
    145;-10926995969747 -50 27025923083599873;5371653296615 -49 27025923081502728;484816549068\
    05 -51 27025923081502721"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1

theorem checked : ReplayPlan326337.merge 573
    (certificateNumeral% "936161254739919088342361545010924029704155181214222071584357517105465\
    7762268444896261097765919010115619218470199057427467966366184344580529146889346343972728\
    4208884898564446521822415346979420766343980887034760626930696360139746145525214207401260\
    627987985903531784018564748305522637438638062489648801692028996")
    (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0010.rows.take 300)
      (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0011.rows.take 273) = rows
      := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0005Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0005Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1772213300813 -48 27025923077308480;\
    1227818038617 -49 27025923077308424;-13462947651021 -50 27025923077308417;-4040857792839 -\
    50 27025923073114120;233824594089 -47 27025923073114113;-117321001275 -50 2702592295147929\
    7;15057359251929 -51 27025922949382145;-3208945525833 -50 27025922947285056;6506268403347 \
    -50 27025922947285000;6611972961701 -51 27025922947284993;-2869918675137 -51 2702592294518\
    7841;-28068293947649 -51 27025922943090689;-616127706983 -46 27025922938896448;21440308519\
    131 -51 27025922938896392;13265503911009 -51 27025922938896385;-38337837833 -47 2702592293\
    6799233;12588881084177 -51 27025922934702081;-6958592025 -48 27025922880176136;97174425219\
    1 -46 27025922875981888;-4334377092331 -50 27025922875981832;7651012508627 -51 27025922871\
    787528;7102824849363 -51 27025922867593280;2351883038421 -49 27025922867593224;-1891046393\
    6245 -51 27025715182469120;1580670223149 -51 27025715182440448;-2337793698661 -48 27025715\
    182436864;2884652624543 -50 27025715182436360;-12701243830133 -51 27025715115360256;-51516\
    53516627 -50 27025715115331584;-10358582193741 -50 27025715115328000;-552196697643 -50 270\
    25715115327496;-2371160117605 -49 27025715048251392;-6094193187145 -51 27025715048218632;1\
    3054228648629 -51 27025715046154240;635306346031 -51 27025715046121480;1227093320171 -47 2\
    7025714914033664;7842622254165 -51 27025714914004992;172152568517 -51 27025714914001408;-3\
    34143760311 -47 27025714914000904;-4068114912815 -51 27025714909839360;-6272994469615 -51 \
    27025714909806600;1770545776523 -51 27025714846924800;-115265478219 -51 27025714846896128;\
    -3167480824501 -50 27025714846892544;-5049203794523 -49 27025714846892040;6753550985829 -5\
    1 27025714844827648;-1856936686317 -50 27025714844795392;-843750569393 -51 270257148447948\
    88;1415416106397 -49 27025714842730496;-10403618887947 -51 27025714842697736;-129504340977\
    5 -51 27025714838536192;13367677020079 -51 27025714838503936;-4398133919367 -49 2702571483\
    8503432;5070259377351 -50 27025714836439040;-4232663213029 -51 27025714836406784;-14864047\
    80583 -50 27025714836406280;-8241693984009 -51 27025714779787264;-2805809253035 -48 270257\
    14779783680;-3563673258391 -50 27025714777690112;-7028670803139 -50 27025714777686528;-111\
    96548332021 -51 27025714771398656;-874008146303 -49 27025714771395072;-9914501433451 -51 2\
    7025714769301504;-12540656481385 -51 27025714769297920;-1533923572429 -51 2702571471270707\
    2;-1322975552425 -50 27025714712678400;-54248546669905 -51 27025714712674816;-364792306767\
    3 -49 27025714712674312;191719007075 -46 27025714710581248;10988545345257 -51 270257147105\
    77664;-8287899720079 -51 27025714710577160;-19927379293101 -51 27025714708512768;-31050744\
    80735 -49 27025714708480008;-3082414511929 -51 27025714704289792;-3450799825923 -48 270257\
    14704286208;-1765992872615 -51 27025714704285704;-246991022747 -48 27025714702221312;17257\
    352239573 -51 27025714702192640;387979461555 -49 27025714702189056;-32145419844637 -51 270\
    25714702188552;-2861843960789 -49 27025714700095488;-4156538486557 -50 27025714700091904;4\
    466950582943 -51 27025714697998336;132666375139 -51 27025714697994752;2114310519221 -51 27\
    025714697994248;-4137203825587 -51 27025714645598208;8319825076773 -50 27025714645569536;3\
    831156355387 -49 27025714645565952;-9326574431417 -51 27025714645565448;-2675450172235 -4\
    8 27025714641403904;11491906587 -49 27025714641371144;10998785751449 -51 27025714635112448\
    \x3b-9984679156793 -51 27025714635080192;-17829532445505 -50 27025714635079688;21624541036\
    21 -49 27025714632986624;645289769381 -48 27025714632983040;-10394838864139 -51 2702571463\
    0889472;-13728587957357 -51 27025714630885888;22931066234009 -51 27025714630885384;-224016\
    43673535 -51 27025714511380480;-6301471674381 -51 27025714511351808;2973675551453 -49 2702\
    5714511348224;-20782529779597 -51 27025714511347720;1111370491199 -49 27025714509251072;-1\
    429139167151 -50 27025714509250568;-1645477943399 -49 27025714507186176;246073172151 -51 2\
    7025714507153416;-976917690947 -48 27025714502959616;10088544802231 -51 27025714502959112;\
    -4192891984335 -50 27025714500894720;-451904412707 -51 27025714500862464;14543513577889 -5\
    1 27025714500861960;-89555717693 -51 27025714498768896;-22346198287703 -51 270257144987653\
    12;17740627158833 -51 27025714496671744;30350939859669 -51 27025714496668160;1161290585758\
    5 -51 27025714496667656;7864220829577 -50 27025714494571008;-4627729785333 -49 27025714494\
    570504;3853408514375 -51 27025714490376704;19356684984091 -51 27025714490376200;-138019360\
    1409 -49 27025712896540736;-38047170448527 -51 27025712896540673;25552304035017 -50 270257\
    12766517256;6516500439609 -48 27025712764420097;-88320554749 -46 27025712762323008;-283327\
    83866015 -49 27025712762322945;-3642215256241 -51 27025712758128641;-24094168200981 -51 27\
    025712695214144;-782274780407 -47 27025712691019840;1605645895783 -48 27025712565190720;95\
    49010401063 -51 27025712565190664;19667959095101 -50 27025712563093568;2730134385585 -51 2\
    7025712563093512;19942000644855 -51 27025712563093505;-21580254389027 -51 2702571256099641\
    6;-66547821668155 -51 27025712560996353;50638402361179 -51 27025712556802056;-339143152298\
    17 -51 27025712556802049;376961104439 -46 27025712554704960;10115650690975 -50 27025712552\
    607808;4674144374279 -48 27025712552607745;12708219730557 -50 27025712550510656;1021986946\
    3841 -51 27025712550510600;-8796093282425 -51 27025712493887552;-37012313521 -44 270257124\
    93887489;33332837241801 -51 27025712489693192;-7261407641715 -49 27025712489693185;3682882\
    647079 -51 27025712487596096;2388702586067 -49 27025712483401792;39839681256255 -51 270257\
    12483401736;69187803854439 -51 27025712483401729;9363056780371 -50 27025712481304577;-1203\
    3337132105 -51 27025642033807360;-9551327562359 -51 27025641899589632;-99060134435 -43 270\
    25641899556928;-4591242459649 -49 27025641897492480;4039723041635 -50 27025641897460224;-4\
    673680140741 -51 27025641897459776;14198629599 -46 27025641895395328;494672465527 -47 2702\
    5641895363072;-1882206231287 -50 27025641895362624;3886206801629 -50 27025641891201024;-34\
    334287503981 -51 27025641891168768;2738649144113 -49 27025641891168320;-1048153832757 -50 \
    27025641696165888;7142296462337 -49 27025641696137216;10089806666831 -50 27025641696133632\
    \x3b9790702583609 -51 27025641696133184;-5488745290647 -51 27025641694068736;665853845073 \
    -48 27025641694036480;-5164276579875 -50 27025641694036032;7492065893373 -51 2702564168987\
    4432;-12596732735955 -51 27025641689842176;-9470532769545 -49 27025641689841728;1798725680\
    363 -48 27025641685647872;-1582980337733 -47 27025641685647424;-696434403805 -51 270256414\
    96936448;-3192715799245 -51 27025641496903744;680211339363 -50 27025641494839296;850975724\
    4537 -51 27025641494810624;-4113043780169 -51 27025641494807040;4923183565441 -49 27025641\
    494806592;355052110053 -48 27025641492742144;-5468661611787 -51 27025641492709888;85455203\
    3775 -46 27025641492709440;-10747655445235 -51 27025641488547840;1455002141937 -50 2702564\
    1488515584;-885943453849 -51 27025641488515136;13352064164217 -50 27025641484324864;-15248\
    78053253 -51 27025641484321280;9933241135167 -51 27025641484320832;-4205158626141 -51 2702\
    5641482224128;-11934336502319 -51 27025641482223680;-828196548971 -48 27025641478029824;67\
    69100497429 -50 27025641478029376;4595848435763 -50 27025641475932672;13606688183185 -50 2\
    7025641475932224;-3418364068745 -51 27023655542194184;-25964544686443 -51 2702365554219417\
    7;-3106455201333 -50 27023655540097536;-3307465854105 -50 27023655540097025;-2217274142738\
    7 -51 27023655538000384;11076297914909 -50 27023655537999880;-28514348441797 -51 270236554\
    07976449;25751769146141 -51 27023655403782656;-93720739939663 -51 27023655403782152;170630\
    59543909 -50 27023655403782145;23436491522565 -50 27023655399587841;-10926995969747 -50 27\
    023655273758728;-117321001275 -50 27023655273758721;8961904480581 -50 27023655271662080;-1\
    7413821166519 -51 27023655271661576;2650374509877 -49 27023655271661569;5371653296615 -49 \
    27023655269564928;48481654906805 -51 27023655269564424;-1772213300813 -48 2702365526537062\
    4;-9512074135523 -51 27023655265370120;-3278167222525 -49 27023655265370113;2144030851913\
    1 -51 27023655263273472;10130152291951 -50 27023655263272961;-4040857792839 -50 2702365526\
    1176320;233824594089 -47 27023655261175816;-4362211460431 -50 27023655202456064;9717442521\
    91 -46 27023655198261760;17058544662311 -51 27023655194067456;15057359251929 -51 270236551\
    39540993;-3208945525833 -50 27023655135347200;-3989525077807 -51 27023655135346696;1024275\
    0214963 -51 27023655135346689;-28068293947649 -51 27023655131152385;-616127706983 -46 2702\
    3655126958592;-6994800672893 -51 27023655126958088;-38337837833 -47 27023655126958081;7102\
    824849363 -51 27023655124861440;12588881084177 -51 27023655122763777;51246547337039 -52 27\
    023653528932352;16420504321549 -51 27023653528928320;1369513438467 -48 27023653126279168;4\
    389232344227 -51 27023653126275584;-3975860407983 -51 27023653126275136;906479230207 -50 2\
    7023653124177984;50975236866071 -52 27023653115793408;26311350734611 -51 27023653115789824\
    \x3b4424042064781 -50 27023653059170304;-15360745758319 -51 27023653059166720;-66596807661\
    19 -51 27023653059166272;-29294587980113 -51 27023653054972416;1692047717101 -51 270236530\
    54971968;-1358596100521 -47 27023653050777664;-4864739796573 -50 27023653046587392;-505544\
    415795 -51 27023653046583808;3717003676067 -48 27023653046583360;12039326425919 -50 270236\
    53044490240;23646424933773 -50 27023653044486656;7572307446553 -49 27023653044486208;-1957\
    707420477 -50 27023652924948544;-29650209701 -45 27023652912366080;-12539139410317 -50 270\
    23652912365632;960747992603 -47 27023652910268928;-14030483253057 -51 27023652910268480;28\
    338941369053 -52 27023652906074176;25552304035017 -50 27023234635399176;-1380193601409 -4\
    9 27023234631205376;-38047170448527 -51 27023234631204872;-24094168200981 -51 270232345640\
    96512;6516500439609 -48 27023234501181448;-88320554749 -46 27023234496987648;-283327838660\
    15 -49 27023234496987144;-782274780407 -47 27023234494890496;-3642215256241 -51 2702323449\
    2792840;19942000644855 -51 27023234434072584;-21580254389027 -51 27023234429878784;-665478\
    21668155 -51 27023234429878280;-4536129726941 -51 27023234427781632;-33914315229817 -51 27\
    023234425683976;50638402361179 -51 27023234366963720;1605645895783 -48 27023234362769920;9\
    549010401063 -51 27023234362769416;16598885068989 -51 27023234360672768;19667959095101 -5\
    0 27023234358575616;2730134385585 -51 27023234358575112;10115650690975 -50 270232343564784\
    64;4674144374279 -48 27023234356477960;12708219730557 -50 27023234354381312;1021986946384\
    1 -51 27023234354380808;33332837241801 -51 27023234232745992;-8796093282425 -51 2702323422\
    8552192;-37012313521 -44 27023234228551688;3682882647079 -51 27023234226455040;-7261407641\
    715 -49 27023234224357384;69187803854439 -51 27023234222260232;2388702586067 -49 270232342\
    20163584;39839681256255 -51 27023234220163080;9363056780371 -50 27023234215968776;84245953\
    4465 -51 22518473215181376;-5939925529595 -47 22518473215181312;-278733134615 -46 22518473\
    215180872;-14706196737011 -51 22518473215180808;-6164842917 -51 22518472946745920;-1185418\
    516443 -46 22518472946745856;-19459903382271 -51 22518472946745416;-9780001472749 -50 2251\
    8472946745408;-315432284419 -49 22518472879640584;1396722081871 -47 22518472879640576;-780\
    8169054283 -50 22518472879637056;9692426415301 -50 22518472879636992;-5128096799413 -48 22\
    518472879636552;-115568674956657 -51 22518472879636544;-13827481089181 -50 225184728796364\
    88;-3130737305325 -50 22518472877543432;-19228722598031 -51 22518472877543424;-15445619359\
    571 -50 22518472877539400;-4452648318915 -51 22518472877539336;-13696437442989 -51 2251847\
    2873345600;11216985666837 -51 22518472873345536;1235123443129 -50 22518472873345096;-35445\
    238990875 -51 22518472873345032;7168572574985 -51 22518472871248448;4514444374511 -50 2251\
    8472871248384;-5016924106065 -49 22518472871247944;-4504558340963 -48 22518472871247936;-4\
    271078148153 -50 22518472869151296;120954714257 -43 22518472869151232;17672316973205 -51 2\
    2518472869150792;3768363638625 -46 22518472869150784;46724487275357 -51 22518472869150728;\
    -1067203600137 -48 22518472745419328;-23618488259155 -51 22518472745419264;2852258659707 -\
    51 22518472745418824;15369028644873 -51 22518472745418760;-3199551258253 -50 2251847273703\
    0720;11626860343637 -51 22518472737030656;-444991451649 -50 22518472737030216;161018765457\
    3 -50 22518472737030208;2488211761363 -51 22518472734933568;-6294887501337 -51 22518472734\
    933504;74889728153105 -51 22518472734933064;23731296860347 -51 22518472734933056;307353176\
    21793 -51 22518472734933000;5335563602083 -51 22518472730738760;27779337795705 -51 2251847\
    2730738696"

theorem checked : ReplayPlan326337.merge 371
    (certificateNumeral% "298005794102731051370211840882201026275354237346502468533982554618265\
    8242398400355195233130328729554507452714197689174255605690733851372546147326829840031495\
    155742901594652272354318106651852213688919659552")
    ((EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0010.rows.drop 300).take 204)
      ((EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0011.rows.drop 273).take 167)
      = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0005Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0005



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0010.source ++
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0011.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(300, 273,
    (certificateNumeral% "936161254739919088342361545010924029704155181214222071584357517105465\
    7762268444896261097765919010115619218470199057427467966366184344580529146889346343972728\
    4208884898564446521822415346979420766343980887034760626930696360139746145525214207401260\
    627987985903531784018564748305522637438638062489648801692028996")
    ), (204, 167,
    (certificateNumeral% "298005794102731051370211840882201026275354237346502468533982554618265\
    8242398400355195233130328729554507452714197689174255605690733851372546147326829840031495\
    155742901594652272354318106651852213688919659552"))]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0005Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0005Slice001.rows

theorem rowsMatch : ReplayPlan326337.slices schedule
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0010.rows
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0011.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0010.rows.drop 504 =
    [] := List.drop_eq_nil_of_le (by decide +kernel)
  have rightEnd : EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0011.rows.drop 440 =
    [] := List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan326337.slices, List.drop_drop, Nat.reduceAdd,
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0005Slice000.checked,
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0005Slice001.checked, leftEnd,
    rightEnd, List.append_nil, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0010.checked.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0011.checked).trans
    (ReplayPlan326337.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0010.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0011.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0010.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0011.keysMatch).trans
    (ReplayPlan326337.sliceKeys _
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0010.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0011.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0005
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0006Slice000



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-35725464489 -44 27039119645347840;-7\
    731305393011 -51 27039119645344256;42640998412677 -51 27039119643247104;24555956257995 -5\
    1 27039119636959232;3618121449215 -49 27039119636955648;-2186952151033 -51 270391195111301\
    12;-8695874000795 -51 27039119511126528;1675502809517 -48 27039119509032960;3377407914080\
    5 -51 27039119509029376;369244105155 -50 27039119506932224;-859854186095 -48 2703911950483\
    5072;9241952497697 -49 27039119502741504;4903024303009 -50 27039119502737920;209398820768\
    1 -51 27039119500644352;6102286664277 -50 27039119500640768;2345872678903 -50 270391194985\
    47200;12514800637391 -51 27039119498543616;-1115426713499 -47 27039119376908800;5909180592\
    195 -51 27039119368523776;-1594010064621 -50 27039119368520192;-34960263493 -47 2703911936\
    4329472;877986341491 -50 27039119364325888;5559744928731 -51 27039119242691072;94902934928\
    37 -50 27039119234306048;2676827049579 -51 27039119234302464;688650988893 -50 270391192322\
    08896;4145733952137 -51 27039119232205312;-9859012458137 -51 27039119230111744;12523698890\
    67 -51 27039119230108160;992721113753 -48 27039119108476928;260188128757 -48 2703911910847\
    3344;179352829003 -45 27039119106379776;-3271731354497 -51 27039119106376192;1103423963988\
    9 -51 27039119102185472;3176402149021 -51 27039119102181888;678298630529 -47 2703911910008\
    8320;7002229518621 -51 27039119100084736;7706900172985 -50 27039119095894016;441077741113\
    5 -51 27039119095890432;1951968259817 -49 27039115549605896;25156299726525 -51 27039115549\
    605889;5583394073011 -49 27039115079876608;23623354889309 -51 27039115079847936;1192670769\
    2187 -51 27039115079844352;-302080663389 -49 27039115079843848;19347324846945 -51 27039115\
    079843841;-2689960542619 -51 27039115075649600;4239843961453 -50 27039115075649544;3846044\
    3566593 -51 27039115075649537;6181446265521 -50 27039115073556480;-1824226721859 -49 27039\
    115073552896;-6602452619763 -51 27039115073552392;3904903351727 -49 27039115073552385;6962\
    346943015 -50 27039115065196544;-1687382351639 -51 27039115065164288;-3539428330193 -51 27\
    039115065163784;13047556536003 -50 27039115065163777;3008675845389 -48 27039114945626176;1\
    069311352941 -48 27039114945626120;4055297049709 -47 27039114945626113;15183133982175 -50 \
    27039114939367424;10120066991493 -51 27039114939338752;-5211493099621 -50 2703911493933516\
    8;-667152137467 -50 27039114939334720;-4988362745537 -51 27039114939334664;12347533617097 \
    -50 27039114939334657;1090289057473 -51 27039114937237512;-4541584814003 -50 2703911493723\
    7505;5619730667581 -49 27039114930978816;6377845886287 -48 27039114930946560;281746468401\
    5 -49 27039114930946112;7887817559267 -51 27039114930946056;42465719463767 -51 27039114930\
    946049;8906546538787 -51 27039114928881664;7375537850337 -51 27039114928849408;83750317581\
    7 -49 27039114928848904;-6587948343779 -50 27039114928848897;556975343495 -47 270391149267\
    51808;-90752648377 -49 27039114926751745;2879957674131 -49 27039114813505544;-423019269744\
    1 -50 27039114813505537;730365460927 -48 27039114811412480;14461494524777 -51 270391148114\
    08896;-1081646054367 -51 27039114811408392;7720173000003 -51 27039114811408385;-8106476600\
    819 -51 27039114807218176;9582806509375 -51 27039114807214592;585018281949 -48 27039114807\
    214144;-1836749469683 -49 27039114807214088;-16885282794891 -51 27039114807214081;25357009\
    6997 -45 27039114796761088;16692576800483 -51 27039114796728832;10078257274137 -51 2703911\
    4796728328;-7565502357723 -51 27039114796728321;151762721217 -51 27039114792566784;2379236\
    7303091 -51 27039114792534528;-1404134048405 -48 27039114792534080;2089239333807 -49 27039\
    114792534024;8661499224531 -50 27039114792534017;-8396290734615 -50 27036987395411968;5559\
    744928731 -51 27036987259097088;236980858899 -45 27036986858569728;-4376508105787 -51 2703\
    6986858541056;3367120597059 -50 27036986856472576;-993685954871 -46 27036986856443904;5089\
    472240865 -49 27036986852278272;1705640250429 -49 27036986852249600;19286540882395 -49 270\
    36986850152448;53644477121681 -50 27036986848055296;64098815877087 -51 27036986841792512;4\
    8039884796591 -51 27036986841763840;32026317188229 -50 27036986839695360;44406310788843 -5\
    1 27036986839666688;45823555073 -43 27036986724352000;16039598725355 -51 27036986724323328\
    \x3b-2186952151033 -51 27036986722254848;-8695874000795 -51 27036986722226176;-98590124581\
    37 -51 27036986718060544;1252369889067 -51 27036986718031872;47165566649659 -51 2703698671\
    5963392;5080564659421 -48 27036986715934720;13956262711025 -50 27036986713866240;786716522\
    90091 -51 27036986713837568;5812172213277 -51 27036986711740416;-859854186095 -48 27036986\
    709643264;42413006707455 -51 27036986707574784;31219082147183 -50 27036986707546112;896595\
    76681 -42 27036986705477632;29082459291849 -51 27036986705448960;13985704316727 -51 270369\
    86703380480;26635772014065 -51 27036986703351808;2345872678903 -50 27036986701283328;12514\
    800637391 -51 27036986701254656;531899850999 -48 27036851902611464;-14726258750983 -51 270\
    36851833405504;-4219436399851 -51 27036851827113992;606101486303 -50 27036851692896264;981\
    343043905 -48 27036851497861184;-24901552531497 -51 27036851491569672;1112427349511 -51 27\
    036851363643456;14168014808547 -51 27036851357351944;23011473868461 -51 27036847808974848;\
    2030996421799 -48 27036847808970816;1959725505001 -51 27036847806906368;4745478220419 -51 \
    27036847806874112;-5946093653501 -51 27036847672688640;20217644306709 -51 2703684767265996\
    8;413693518485 -47 27036847672656384;-15315128146645 -51 27036847672655936;5555781710743 -\
    49 27036847668465664;10240759951041 -49 27036847668461632;15393329757883 -51 2703684733924\
    1472;-4988362745537 -51 27036847339212800;-23363706865 -41 27036847339209216;111666918554\
    9 -49 27036847339208768;-11279014241909 -51 27036847337144320;-28462173105251 -51 27036847\
    337112064;1640899706649 -47 27036847332950016;1069311352941 -48 27036847332921344;-3032682\
    9553903 -51 27036847332917760;18996986927039 -51 27036847332917312;1090289057473 -51 27036\
    847328727040;-4541584814003 -50 27036847328723008;2035838065905 -50 27036847322464256;7241\
    255572779 -51 27036847322432000;-3354099958025 -49 27036847272103936;122278128507 -49 2703\
    6847272099904;8128369124507 -51 27036847270035456;-15157904297059 -51 27036847270006784;87\
    24566582993 -51 27036847270003200;-3952285625555 -48 27036847270002752;12931820644479 -51 \
    27036847270002689;-5250906340519 -51 27036847265841152;-1881280313387 -49 2703684726581248\
    0;538382585655 -46 27036847265808896;3326467522183 -50 27036847265808448;-2994293457001 -5\
    0 27036847265808385;12300137053737 -51 27036847263715328;-6814308967317 -51 27036847263711\
    296;-6827267774695 -51 27036847263711233;22631680881059 -51 27036847261618176;-23881807002\
    99 -51 27036847261614144;-10672354470513 -50 27036847255355392;2089239333807 -49 270368472\
    55326720;9620830030537 -50 27036847255323136;12904934036553 -51 27036847255322688;-1343514\
    5364171 -51 27036847255322625;843415600807 -51 27036847205023744;-7384743539411 -51 270368\
    47204995072;-2438149218235 -51 27036847204991488;-114851282437 -48 27036847204991040;-3018\
    6810026163 -51 27036847202926592;-12573475122299 -51 27036847202897920;-10455381924807 -5\
    1 27036847202894336;11411992058267 -51 27036847202893888;25068186460405 -50 27036847198732\
    288;1467238666725 -48 27036847198703616;21801052357155 -51 27036847198700032;254339147718\
    3 -48 27036847198699584;263811054039 -48 27036847196635136;-3280725462907 -51 270368471966\
    06464;-787358637861 -49 27036847196602880;18398228534657 -51 27036847196602432;-3884125504\
    041 -49 27036847196602376;10120066991493 -51 27036847194537984;-12160676204193 -51 2703684\
    7194509312;-102283279497 -47 27036847194505728;-3691037116657 -51 27036847194505280;243050\
    2738539 -50 27036847190315008;44423228389723 -51 27036847190310976;6499940860643 -51 27036\
    847188246528;7887817559267 -51 27036847188217856;3577002088737 -50 27036847188214272;30451\
    6360659 -48 27036847188213824;15692564802623 -51 27036847186149376;10078257274137 -51 2703\
    6847186120704;8531649615193 -51 27036847186117120;-7565502357723 -51 27036847186116672;612\
    4011436435 -51 27036847186116609;6407611215681 -50 27036847184052224;-3539428330193 -51 27\
    036847184023552;1456888134033 -49 27036847184019968;13047556536003 -50 27036847184019520;2\
    868257954515 -51 27036847068708864;32799896411507 -51 27036847068680192;10406509994889 -5\
    0 27036847068676608;-28559878551805 -51 27036847068676160;6724642378411 -50 27036847064485\
    888;63495610657419 -51 27036847064481856;8945160633951 -51 27036847054028800;837503175817 \
    -49 27036847054000128;31491253268151 -51 27036847053996544;-6587948343779 -50 270368470539\
    96096;2746237226981 -51 27036847051931648;-1404134048405 -48 27036847051902976;11711539419\
    05 -50 27036847051899392;4418064412509 -51 27036847051898944;22953846132989 -51 2703684705\
    1898881;14436185190573 -51 27036847049834496;2817464684015 -49 27036847049805824;165764147\
    93803 -51 27036847049802240;40029588578495 -51 27036847049801792;556975343495 -47 27036847\
    045611520;-90752648377 -49 27036847045607488;-148389005831 -44 27036845055410177;456028863\
    7517 -51 27036845047021569;-1552996851155 -50 27036845042827328;-13245677971777 -51 270368\
    45042827265;3616350400105 -51 27036845040730113;-24680855403349 -51 27036845038632961;5271\
    22973377 -50 27035887883784192;7827763026631 -50 27035887212724224;-741532759409 -47 27035\
    887212695552;9257594377341 -51 27035887210627072;-1188487976545 -51 27035887210598400;3943\
    2373006511 -50 27035887204306944;128153770049147 -51 27035887200112640;64647955830685 -51 \
    27035887198015488;14733120205655 -50 27035887195947008;43231361447191 -51 2703588719591833\
    6;2237769159929 -46 27035887191752704;11192661260669 -48 27035887191724032;39496678118463 \
    -51 27035887189655552;29933824991983 -51 27035887189626880;10214619986513 -50 270347882337\
    44384;2500781633151 -50 27034787896131584;-10139042950871 -51 27034787896102912;4662620689\
    6061 -51 27034787894005760;47672250693243 -51 27034787885645824;59281436245117 -52 2703478\
    7885617152;670823137129 -51 27034787701096448;-43570614703 -42 27034787701067776;-59685819\
    22843 -50 27034787694804992;-11250371748013 -51 27034787694776320;58663426064299 -51 27034\
    787692707840;3500076469227 -49 27034787692679168;14905013949975 -51 27034787688484864;2201\
    239719139 -50 27034787686387712;49960686343719 -51 27034787684319232;23814612650529 -51 27\
    034787684290560;15086782085079 -50 27034787680124928;13935460687277 -50 27034787680096256;\
    20812392712125 -51 27034787678027776;42480679926229 -52 27034787677999104;8073494350637 -5\
    0 27034513355837440;1472370858463 -50 27034513288728576;12402302791113 -51 270345130915962\
    88;-7610639509923 -51 27034513087401984;-552572531819 -51 27034513020293120;-1393781425629\
    7 -51 27034512951083009;58718458991 -48 27034512948985857;-17555818348267 -50 270345129426\
    94401;4018492853135 -50 27034512940597249;-887893650933 -50 27034512823160832;-22464208376\
    09 -51 27034512818966528;55152916711223 -51 27034512804282369;531899850999 -48 27034506582\
    032392;981343043905 -48 27034506577838088;-24901552531497 -51 27034506575740936;-147262587\
    50983 -51 27034506506534976;-4219436399851 -51 27034506498146312;1112427349511 -51 2703450\
    6372317248;14168014808547 -51 27034506363928584;606101486303 -50 27034506296819720;1162117\
    950753 -51 27034504361148417;-492518710615 -48 27034504359051265;-9402243171641 -50 270345\
    04354856961;-10090411094381 -51 27034504350662657;3694150895051 -51 27034504220639233;2070\
    19828335 -50 27034504214347777;8470327284055 -49 27034375432437761;-3354099958025 -49 2703\
    4373773623296;122278128507 -49 27034373773591040;-24446591239 -46 27034373769428992;-41346\
    05916601 -49 27034373769396736;1959725505001 -51 27034373767331840;4745478220419 -51 27034\
    373767299584;-7810906418327 -51 27034373706514432;-19179696445775 -51 27034373706482176;24\
    4788852907 -48 27034373700222976;20559756039217 -51 27034373700190720;-6443475199181 -51 2\
    7034373505187840;-1067237955637 -51 27034373505155584;7000138333855 -51 27034373498896384;\
    7618903266279 -51 27034373498864128;-425713822825 -48 27034373496799232;-6283954260971 -5\
    1 27034373496766976;1801906725463 -48 27034373490507776;15806740077639 -51 270343734904755\
    20;780306357213 -51 27034373438078976;1646076427565 -51 27034373438046720;-6827267774695 -\
    51 27034373438046216;12954120262419 -51 27034373431787520;17539988608275 -51 2703437343175\
    5264;12931820644479 -51 27034373431754816;-3884125504041 -49 27034373431754760;-1109383002\
    7935 -51 27034373423398912;2766748216183 -51 27034373423366656;-2994293457001 -50 27034373\
    423366152;22631680881059 -51 27034373303861248;-2388180700299 -51 27034373303828992;-99476\
    4246843 -48 27034373299666944;-3106407618877 -51 27034373299634688;-11279014241909 -51 270\
    34373297569792;-28462173105251 -51 27034373297537536;1114184887815 -47 27034373295472640;-\
    43697860654275 -51 27034373295440384;7817136650047 -50 27034373289181184;-12718984764789 -\
    51 27034373289148928;-9375117217631 -50 27034373287084032;-2208399358207 -51 2703437328705\
    1776;-13435145364171 -51 27034373287051328;22953846132989 -51 27034373287051272;965352379\
    1 -49 27034373284986880;12057857708907 -50 27034373284954624;2035838065905 -50 27034373282\
    889728;7241255572779 -51 27034373282857472;-160603613955 -47 27034373169643520;64862984239\
    1 -50 27034373169611264;-11317922003233 -50 27034373163352064;2607610291765 -51 2703437316\
    3319808;-11519476930235 -51 27034373161254912;4858757669201 -51 27034373161222656;13901398\
    314383 -50 27034373154963456;421585389647 -50 27034373154931200;-535921405185 -51 27034373\
    152866304;-4080463592645 -50 27034373152834048;6124011436435 -51 27034373152833544;-385699\
    154777 -49 27034373148672000;-27292348119019 -51 27034373148639744;-277367863667 -49 27034\
    373144477696;7514934887771 -51 27034373144445440;-148389005831 -44 27034356258177088;-1324\
    5677971777 -51 27034356253982784;4560288637517 -51 27034356115571200;3616350400105 -51 270\
    34356107182144;-1552996851155 -50 27034355985551360;-24680855403349 -51 27034355972964416;\
    26532305190553 -50 27030319320268808;4504926860507 -50 27030319320268801;9741676903565 -5\
    0 27030319318171712;37338909979331 -51 27030319318171649;2278410149147 -46 270303188505068\
    16;44119609515615 -50 27030318850506760;35344122307747 -51 27030318850506753;133879413212\
    9 -47 27030318848409664;65533782954855 -51 27030318848409601;2443831361099 -51 27030318844\
    215304;3004079206245 -51 27030318844215297;-4309262893695 -50 27030318842118208;1316121007\
    7665 -51 27030318842118145;-5336018555243 -50 27030318835826696;30029634728793 -51 2703031\
    8835826689;21247607579899 -51 27030318833729600;2399499762033 -48 27030318833729537;286439\
    6226239 -50 27030318714191936;-60938078258981 -51 27030318714191873;-1303252475985 -51 270\
    30318699511872;6801763571895 -50 27030318699511809;10214619986513 -50 27025992140722176;25\
    00781633151 -50 27025991803109376;-10139042950871 -51 27025991803080704;46626206896061 -5\
    1 27025991800983552;47672250693243 -51 27025991792623616;59281436245117 -52 27025991792594\
    944;670823137129 -51 27025991670988800;-43570614703 -42 27025991670960128;27967542673719 -\
    51 27025991666794496;4394552527539 -51 27025991666765824;-6292925201669 -51 27025991664668\
    672;25746976750609 -51 27025991658405888;1621665462569 -49 27025991658377216;1183318601934\
    3 -50 27025991656308736;32889607029149 -51 27025991656280064;-5968581922843 -50 2702599160\
    1782784;-11250371748013 -51 27025991601754112;7673970847645 -49 27025991599685632;96057533\
    49369 -51 27025991599656960;1900470678031 -49 27025991595491328;424876763735 -46 270259915\
    95462656;2201239719139 -50 27025991593365504;12106854796555 -50 27025991591297024;17327950\
    800253 -51 27025991591268352;406699508217 -47 27025991587102720;-5018685654595 -51 2702599\
    1587074048;20812392712125 -51 27025991585005568;42480679926229 -52 27025991584976896;-1060\
    09571130701 -51 27025923421241352;-18513040749749 -49 27025923419144256;-51435796689887 -5\
    1 27025923419144200;-70329176321795 -51 27025923352035392;-5834660889007 -48 2702592335203\
    5336;-22787812186903 -49 27025923219914816;-53256536516217 -50 27025923219914760;-73727632\
    616485 -50 27025923217817664;-19278979452781 -49 27025923217817608;-152797541403569 -51 27\
    025923215720512;-73940687859241 -50 27025923215720456;-62625438013705 -51 2702592321362330\
    4;-20628869422437 -49 27025923211526208;1618694686929 -50 27025923211526152;1674236188824\
    9 -51 27025923083599936;3004079206245 -51 27025923083599880;104583091099 -43 2702592307730\
    8480;16804805905909 -51 27025923077308424;-24983548615573 -51 27025922951479360;-327390101\
    99921 -51 27025922951479304;-33009247496915 -51 27025922949382208;35823309467821 -51 27025\
    922949382152;-47877213764599 -51 27025922947285056;-6631838061449 -51 27025922947285000;31\
    08855362387 -50 27025922945187904;34052831162467 -51 27025922945187848;2143879542917 -51 2\
    7025922943090752;65042173352585 -51 27025922943090696;-6108786757229 -50 27025922938896448\
    \x3b30029634728793 -51 27025922938896392;386384100993 -49 27025922936799240;2124760757989\
    9 -51 27025922934702144;2399499762033 -48 27025922934702088;14096554544235 -50 27025922882\
    273344;26722092789381 -51 27025922882273288;-3867649083817 -49 27025922880176136;526727319\
    5867 -49 27025922880176129;22650868617879 -51 27025922875981888;-41709860753733 -51 270259\
    22875981832;-2204787525947 -48 27025922875981825;9013323716395 -51 27025922871787528"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-3514\
    384682527 -50 27025922871787521;-1303252475985 -51 27025922867593280;4590203427395 -51 270\
    25922867593224;4533827006099 -49 27025922867593217;1472370858463 -50 27025715048219136;124\
    02302791113 -51 27025715046121984;8073494350637 -50 27025714909807104;-7610639509923 -51 2\
    7025714842698240;58718458991 -48 27025714779783176;-5740188597765 -50 27025714777686024;-1\
    3937814256297 -51 27025714771394568;-5907814875251 -49 27025714769297416;-552572531819 -5\
    1 27025714708480512;4018492853135 -50 27025714700091400;-887893650933 -50 2702571464137164\
    8;6319994913451 -48 27025714632982536;-2246420837609 -51 27025714507153920;4592957403615 -\
    51 27025714498764808;33404212562785 -51 27025712695214081;117021762475 -50 270257126910197\
    77;30298487189629 -51 27025712554704904;-1162426198141 -47 27025712554704897;381096641406\
    1 -50 27025712487596033;-9402243171641 -50 27025642033774656;-492518710615 -48 27025641899\
    556928;-10090411094381 -51 27025641895362624;1162117950753 -51 27025641694036032;369415089\
    5051 -51 27025641496903744;207019828335 -50 27025641492709440;-5428003536043 -48 270254378\
    88610312;-24390721709525 -51 27025437886513216;5665524847539 -49 27025437886513160;-106009\
    571130701 -51 27025437882318856;-18513040749749 -49 27025437880221760;-51435796689887 -51 \
    27025437880221704;14096554544235 -50 27025437813112896;26722092789381 -51 2702543781311284\
    0;-68782925074843 -50 27025437746004032;-71848441575343 -51 27025437746003976;574609245449\
    5 -51 27025437743906824;-118564365295031 -51 27025437613883456;-9615314188567 -47 27025437\
    613883400;-166732091804117 -51 27025437611786304;-38803763706697 -50 27025437611786248"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1

theorem checked : ReplayPlan326337.merge 596
    (certificateNumeral% "724530848351791635681949346974818012490077298204082577281210050622477\
    9079062399857359082035997598919216912665075496503472224668956071079904040322230547319267\
    6316444906049821192435459164791386027932793426055698449993307990970813199011753192745197\
    77995256394427640671029412203716008420610865484264106460091685")
    (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0012.rows.take 311)
      (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0013.rows.take 285) = rows
      := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0006Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0006Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "16922076165401 -51 27025437609689152;-198\
    8471284515 -51 27025437609689096;-158243010347081 -51 27025437607592000;-19611403679937 -48 27\
    025437607591944;-110244579451299 -51 27025437605494792;-50999415748439 -50 27025437603397696;-\
    34101520605473 -51 27025437603397640;5267273195867 -49 27023655202455560;-7417925160053 -50 27\
    023655202455553;-1401224943735 -50 27023655198261249;-3514384682527 -50 27023655194066952;9244\
    084835745 -50 27023655194066945;-176430823547 -50 27023655124860929;8470327284055 -49 27023653\
    115789376;33404212562785 -51 27023234564096008;117021762475 -50 27023234494889992;-11624261981\
    41 -47 27023234427781128;30298487189629 -51 27023234360672264;3810966414061 -50 27023234226454\
    536;955836383017 -48 22518543813709825;3723931107381 -48 22518543813709824;-4376177733381 -51 \
    22518543813706241;-73208888528163 -51 22518543813706240;16525710745563 -50 22518543811609089;2\
    4956846389775 -49 22518543811609088;30835703294113 -51 22518543805321217;32306229798233 -50 22\
    518543805321216;13000822643563 -51 22518543805317633;86316240528821 -51 22518543805317632;5855\
    48430909 -49 22518543679492097;-2086562602339 -49 22518543679492096;-2731904506149 -49 2251854\
    3679488513;23872024012709 -51 22518543679488512;10071379704659 -49 22518543677394945;351370306\
    82793 -49 22518543677394944;-7607953136773 -49 22518543677391361;59934477726339 -51 2251854367\
    7391360;-6796054579095 -51 22518543675294209;20300073017813 -50 22518543675294208;366873970520\
    25 -51 22518543673197057;-24836893709841 -51 22518543673197056;23444297870425 -50 225185436711\
    03489;41299406535465 -50 22518543671103488;11839101949099 -50 22518543671099905;1588532497152\
    7 -48 22518543671099904;3800768306867 -49 22518543669006337;2270544239965 -51 2251854366900633\
    6;-15428024068555 -51 22518543669002753;55017969837373 -51 22518543669002752;25713655916253 -5\
    1 22518543666909185;26615120259269 -51 22518543666909184;-1169640553231 -51 22518543666905601;\
    4591117854359 -48 22518543666905600;-19154936303789 -51 22518472946745416;6528348820175 -49 22\
    518472946745352;-16621269130103 -51 22518472877539400;-78561290904179 -51 22518472877539392;13\
    7300333957 -50 22518472871247944;-8714170642711 -51 22518472871247880;-23010365022893 -51 2251\
    8472737030216;33686620620409 -51 22518472737030152"

theorem checked : ReplayPlan326337.merge 72 25452437287747279835760647213637
    ((EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0012.rows.drop 311).take 41)
      ((EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0013.rows.drop 285).take 31) =
      rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0006Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0006



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0012.source ++
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0013.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(311, 285,
    (certificateNumeral% "724530848351791635681949346974818012490077298204082577281210050622477\
    9079062399857359082035997598919216912665075496503472224668956071079904040322230547319267\
    6316444906049821192435459164791386027932793426055698449993307990970813199011753192745197\
    77995256394427640671029412203716008420610865484264106460091685")
    ), (41, 31, 25452437287747279835760647213637)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0006Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0006Slice001.rows

theorem rowsMatch : ReplayPlan326337.slices schedule
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0012.rows
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0013.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0012.rows.drop 352 =
    [] := List.drop_eq_nil_of_le (by decide +kernel)
  have rightEnd : EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0013.rows.drop 316 =
    [] := List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan326337.slices, List.drop_drop, Nat.reduceAdd,
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0006Slice000.checked,
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0006Slice001.checked, leftEnd,
    rightEnd, List.append_nil, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0012.checked.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0013.checked).trans
    (ReplayPlan326337.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0012.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0013.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0012.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0013.keysMatch).trans
    (ReplayPlan326337.sliceKeys _
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0012.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0013.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0006
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0008Slice000



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "1934599241859 -48 27036852171047424;-\
    6370531071265 -51 27036852171046920;5068024896701 -51 27036851902615552;-726776145221 -48 \
    27036851902611968;2183155046203 -49 27036851835506688;3271886416431 -50 27036851835503104;\
    -372875288135 -47 27036851835502656;4806350516691 -51 27036851835502600;-1739296641927 -4\
    8 27036851833409536;2701122136185 -49 27036851833405952;-725333923101 -48 2703685182921164\
    8;-8079621814131 -51 27036851827118080;10936059052047 -51 27036851827114496;2765675918677 \
    -50 27036851825020928;634928830139 -49 27036851825017344;-5343829004833 -51 27036851701285\
    376;3837121216099 -51 27036851701284872;1625340127161 -49 27036851692900352;-947545343403 \
    -48 27036851692896768;2723389327145 -50 27036851690803200;6849692450777 -50 27036851690799\
    616;3282133972797 -51 27036851686605312;1721947139985 -50 27036851499962368;-754162949574\
    7 -51 27036851499958784;-9143589961083 -50 27036851499958336;-2383221939353 -49 2703685149\
    9958280;4062506521217 -49 27036851497865216;1088636834905 -50 27036851497861632;-906428270\
    4439 -51 27036851493670912;-8540288955187 -51 27036851493667328;17506288270837 -51 2703685\
    1491573760;-12114928532309 -51 27036851491570176;-23196918059 -42 27036851489476608;-70644\
    08031289 -51 27036851489473024;5351091503437 -51 27036851485282304;3619890412489 -51 27036\
    851485278720;-13880552066013 -51 27036851365744640;338435260909 -46 27036851365741056;-203\
    46753768997 -51 27036851365740608;1172372661965 -49 27036851365740552;1634912290625 -48 27\
    036851363647488;2477682415885 -50 27036851363643904;1067606361473 -50 27036851359453184;-2\
    040442512835 -48 27036851359449600;2213306206273 -50 27036851357356032;16566719520669 -51 \
    27036851357352448;5294867348067 -50 27036851355258880;-186072921483 -48 27036851355255296;\
    -6809221758169 -51 27036851351064576;6668172070119 -51 27036851351060992;-321667563379 -4\
    7 27036847808970816;-1242774653659 -48 27036847806873664;-5858312329237 -51 27036847806873\
    601;-2385980423993 -49 27036847672656384;-2610960284001 -49 27036847672655936;534955620547\
    9 -51 27036847672655873;2621107738015 -50 27036847668461632;12540340093573 -51 27036847339\
    208768;2046220727355 -51 27036847337111616;-575594168985 -47 27036847337111553;25517229028\
    07 -49 27036847332917312;-1690824605561 -51 27036847322431552;-4887394017865 -51 270368472\
    72100352;-6722248474339 -51 27036847272099848;-10653154945079 -51 27036847270003200;-22248\
    969981351 -51 27036847270002752;10174246670117 -51 27036847265808896;3939423257453 -50 270\
    36847265808448;-4962579616235 -50 27036847263711296;9688568133681 -51 27036847261614592;11\
    879219016385 -51 27036847255322688;-26615128404821 -51 27036847204991488;1224902402263 -5\
    1 27036847204991040;14577700796845 -51 27036847204990984;-22326406003555 -51 2703684720289\
    4336;-481212604467 -50 27036847202893888;1516300524505 -51 27036847202893825;444873902047\
    5 -50 27036847198700032;2013938976493 -50 27036847198699584;-18091170554419 -51 2703684719\
    6602880;-950871111321 -49 27036847196602432;7663240266009 -50 27036847194505728;-853286303\
    4317 -51 27036847190310976;-80931871497 -50 27036847188213824;-5986596329189 -51 270368471\
    86116672;-5300767178459 -51 27036847184019520;-3678805215529 -51 27036847068676608;1838974\
    21773 -47 27036847068676160;4600438475611 -50 27036847068676097;-9430319271037 -51 2703684\
    7064481856;-1694045949305 -51 27036847053996096;27500420267665 -51 27036847051898944;25208\
    91855249 -50 27036847049801792;1572993113679 -51 27034513355866112;-22181888439 -50 270345\
    13355833856;-15549082018385 -51 27034513288757248;2558571501001 -51 27034513288724992;-111\
    1915392443 -49 27034513286660096;2472466953 -44 27034513286631424;-1013670585743 -50 27034\
    513286627392;539855431645 -47 27034513286627329;-702605979701 -50 27034513284562944;124609\
    9859147 -51 27034513284534272;-4286958688741 -50 27034513284530240;-5948445151933 -51 2703\
    4513284530177;-732399507469 -49 27034513091624960;-4640015898597 -50 27034513091592256;458\
    0700587003 -50 27034513087430656;927599563681 -51 27034513087398400;-827018081577 -50 2703\
    4513085333504;759021556659 -50 27034513085301248;15149523363749 -51 27034513083236352;-452\
    557655069 -50 27034513083207680;4992664894981 -50 27034513083204096;-11098673784293 -50 27\
    034513083203648;-2185133940777 -48 27034513083203585;1738373918781 -51 27034513079042048;2\
    419788104255 -51 27034513079009344;11747108337811 -51 27034513076944896;-1156038417467 -5\
    1 27034513076912640;-16892112527113 -51 27034513020321792;6917327611053 -51 27034513020289\
    536;-1674406538023 -50 27034513018224640;-264157836811 -47 27034513018191936;312199496260\
    3 -51 27034513016127488;3724524083515 -51 27034513016098816;-8253864349493 -51 27034513016\
    094784;451332790799 -51 27034513016094721;55879906543 -43 27034513009836032;4904390773547 \
    -51 27034513009803776;2725697499151 -50 27034513009803328;1701243216755 -50 27034513007738\
    880;-1099476524293 -51 27034513007706176;-7768624759961 -51 27034512951115776;-11413726512\
    57 -50 27034512951083072;-562847627611 -47 27034512949018624;-3689539984299 -51 2703451294\
    8985920;5819385263657 -51 27034512942727168;-2734735301443 -50 27034512942694912;-46219078\
    40609 -51 27034512942694464;-1492231056433 -50 27034512940630016;19672541126251 -51 270345\
    12940597312;6637661501885 -50 27034512823189504;-9262024870729 -51 27034512823156800;-2730\
    7749067351 -51 27034512818995200;-10239043327033 -51 27034512818962944;6566690755149 -51 2\
    7034512816898048;-2589910822003 -50 27034512816865792;-6928964401333 -49 27034512814800896\
    \x3b-348502164427 -46 27034512814772224;-4162037919463 -51 27034512814768640;211358666498\
    7 -51 27034512814768192;3955098024659 -50 27034512814768129;15591295090731 -51 27034512810\
    606592;3393530653845 -51 27034512810574336;3998257661887 -50 27034512810573888;48371459248\
    65 -51 27034512808509440;1419390898327 -51 27034512808477184;21555888257 -42 2703451280641\
    2288;1437123699995 -49 27034512806380032;2295400609579 -51 27034512806379584;-378934639243\
    1 -49 27034512804315136;-14731403090903 -51 27034512804282880;4738928797339 -50 2703451280\
    4282432;-6255651354527 -51 27034512802217984;1342762023417 -49 27034512802185280;116600074\
    5871 -51 27034512800120832;-1619095705453 -49 27034512800088576;1934599241859 -48 27034507\
    118907392;-6370531071265 -51 27034507118903304;1721947139985 -50 27034506917609472;-754162\
    9495747 -51 27034506917580800;-9143589961083 -50 27034506917576768;-2383221939353 -49 2703\
    4506917576712;5068024896701 -51 27034506582065152;-726776145221 -48 27034506582036480;1088\
    636834905 -50 27034506577870848;4062506521217 -49 27034506577842176;17506288270837 -51 270\
    34506575773696;-12114928532309 -51 27034506575745024;2183155046203 -49 27034506514956288;3\
    271886416431 -50 27034506514927616;-372875288135 -47 27034506514923584;4806350516691 -51 2\
    7034506514923528;-8540288955187 -51 27034506510761984;-9064282704439 -51 27034506510733312\
    \x3b-23196918059 -42 27034506508664832;-7064408031289 -51 27034506508636160;-173929664192\
    7 -48 27034506506567680;2701122136185 -49 27034506506539008;-725333923101 -48 270345065023\
    44704;-8079621814131 -51 27034506498179072;10936059052047 -51 27034506498150400;2765675918\
    677 -50 27034506496081920;634928830139 -49 27034506496053248;-13880552066013 -51 270345063\
    80738560;338435260909 -46 27034506380709888;-20346753768997 -51 27034506380705856;11723726\
    61965 -49 27034506380705800;1634912290625 -48 27034506372349952;2477682415885 -50 27034506\
    372321280;1067606361473 -50 27034506368155648;-2040442512835 -48 27034506368126976;2213306\
    206273 -50 27034506363961344;16566719520669 -51 27034506363932672;5294867348067 -50 270345\
    06361864192;-186072921483 -48 27034506361835520;-5343829004833 -51 27034506313601024;38371\
    21216099 -51 27034506313596936;5351091503437 -51 27034506307338240;3619890412489 -51 27034\
    506307309568;1625340127161 -49 27034506296852480;-947545343403 -48 27034506296823808;27233\
    89327145 -50 27034506294755328;6849692450777 -50 27034506294726656;-6809221758169 -51 2703\
    4506290561024;6668172070119 -51 27034506290532352;3282133972797 -51 27034506288435200;1425\
    9460240731 -50 27034504765902848;-7515226171079 -51 27034504430387200;5419874741183 -51 27\
    034504430358528;-6356338122319 -50 27034504428290048;-14006530688821 -51 27034504428261376\
    \x3b-15004521355161 -51 27034504426164224;2563609714947 -49 27034504417804288;258642684081\
    5 -48 27034504417775616;6197499793343 -50 27034504361181184;27146588462387 -51 27034504361\
    152512;17121563389407 -51 27034504359084032;2265364263753 -50 27034504359055360;-118459125\
    4341 -51 27034504354861056;-1500707622961 -49 27034504350695424;-4512510463523 -49 2703450\
    4350666752;-1762897437099 -51 27034504229060608;-323667410665 -50 27034504229031936;-36187\
    4713539 -49 27034504226963456;7949529548489 -50 27034504226934784;-5137159736361 -50 27034\
    504224866304;-8528923255661 -51 27034504224837632;-313602286757 -49 27034504220672000;1066\
    8527528227 -51 27034504220643328;9662807754837 -51 27034504218546176;5983445634159 -49 270\
    34504216477696;2234810555737 -51 27034504216449024;-2240263620879 -51 27034504214380544;-9\
    3364395837 -48 27034504214351872;-79053055449 -45 27034504210186240;-2965489711029 -51 270\
    34504210157568;45282339378457 -52 27034375845577216;10798365490877 -50 27034375845576705;-\
    565967866575 -50 27034375577174016;-20234240246647 -51 27034375577145344;-3272919591811 -5\
    0 27034375577141760;2567057637401 -51 27034375577141249;1297744158077 -49 2703437557085030\
    4;42571949409265 -52 27034375568785408;19221534400963 -52 27034375568753152;2035211390215 \
    -48 27034375447118336;7407773764053 -51 27034375442956288;-437731676369 -49 27034375442927\
    616;-6764910096865 -51 27034375442924032;-15877300459211 -51 27034375442923521;-4705072871\
    781 -50 27034375436664832;-6123798661187 -51 27034375436632576;-199503267037 -46 270343754\
    34567680;-1388268251951 -49 27034375434535424;38964317931897 -52 27034375432470528;3403029\
    8611507 -51 27034375432438272;146467158155 -51 27034375375815168;-2897452408397 -50 270343\
    75375814657;-890362857473 -48 27034375367458816;-796986931263 -48 27034375367426560;370691\
    346993 -49 27034375363264512;1869439641451 -51 27034375363232256;14527911018011 -52 270343\
    75361135104;-4887394017865 -51 27034373773594624;-6722248474339 -51 27034373773590592;-266\
    15128404821 -51 27034373769400320;14577700796845 -51 27034373769396232;-1242774653659 -48 \
    27034373767303168;-5858312329237 -51 27034373767299136;-10653154945079 -51 270343737064857\
    60;-27473087017619 -51 27034373700194304;10174246670117 -51 27034373505159168;-77318154752\
    7 -50 27034373498867712;5349556205479 -51 27034373498863680;-2385980423993 -49 27034373496\
    770560;2621107738015 -50 27034373490479104;-4962579616235 -50 27034373438050304;-201700702\
    67885 -50 27034373431758848;3939423257453 -50 27034373423370240;9688568133681 -51 27034373\
    303832576;9134419640193 -50 27034373299638272;4600438475611 -50 27034373299634184;20462207\
    27355 -51 27034373297541120;-575594168985 -47 27034373297537088;2215383719511 -49 27034373\
    295443968;776572340191 -51 27034373289152512;19689819642025 -50 27034373287055360;-1694045\
    949305 -51 27034373284958208;-1690824605561 -51 27034373282861056;-950871111321 -49 270343\
    73169614848;-9495288243251 -51 27034373163323392;1516300524505 -51 27034373163319360;12249\
    02402263 -51 27034373161226240;2013938976493 -50 27034373154934784;-5986596329189 -51 2703\
    4373152837632;304994997969 -47 27034373148643328;-5300767178459 -51 27034373144449024;-521\
    4870895231 -48 27025925499519040;-45979253443683 -51 27025925499518984;-45294305975429 -5\
    0 27025925363204160;-7335426459061 -51 27025925363204104;-7710609511685 -50 27025925094768\
    704;-1847127564893 -50 27025925094768648;-54677598544829 -51 27025925027659784;22680948598\
    773 -51 27025924960550920;15260841245765 -51 27025923352035392;-545890533379 -46 270259233\
    49938184;7626772839933 -50 27025923349938177;15996913317443 -51 27025923219914760;-7900060\
    558599 -51 27025923217817664;-3630132441651 -48 27025923215720512;2052722454373 -49 270259\
    23215720456;-20415256143797 -51 27025923215720449;-12194661033869 -50 27025923213623304;17\
    090022883271 -51 27025923211526208;16383299133981 -51 27025923083599936;3034209507995 -50 \
    27025923081502728;8737942303859 -51 27025923081502721;-1911650756397 -47 27025923077308480\
    \x3b-2895028200779 -51 27025923077308424;19548443463693 -51 27025923073114120;167400278256\
    19 -51 27025922951479304;-13732298395035 -50 27025922949382208;141224980985 -44 2702592294\
    7285056;-6024607097343 -51 27025922947285000;-33626041260899 -51 27025922947284993;-174509\
    5238897 -49 27025922945187904;-9064295589129 -50 27025922945187848;4148816876785 -48 27025\
    922943090752;4882752117445 -50 27025922938896448;10825788543683 -51 27025922938896392;-107\
    9065395779 -49 27025922936799240;-5244949488401 -50 27025922934702144;-377251111047 -47 27\
    025922880176136;16014407661087 -51 27025922875981888;-6934235297393 -50 27025922875981832;\
    24033451292601 -50 27025922871787528;-20575188498609 -51 27025922867593280;48407788509547 \
    -51 27025922867593224;-25586049573939 -49 27025920936116288;-165945272164439 -51 270259209\
    36116232;-12716070671755 -51 27025920799801408;-30075700031669 -50 27025920799801352;-7304\
    4535092287 -51 27025920791412800;-3097141417499 -49 27025920791412744;-10616730433957 -50 \
    27025920657195016;-702605979701 -50 27025715182469120;-4286958688741 -50 27025715182440448\
    \x3b1246099859147 -51 27025715182436864;-5948445151933 -51 27025715182436360;509897834553 \
    -51 27025715115360256;-11098673784293 -50 27025715115331584;-7328366693181 -51 27025715115\
    328000;-3347476153451 -49 27025715115327496;-15549082018385 -51 27025715048251392;25585715\
    01001 -51 27025715048222720;-732399507469 -49 27025715046154240;-4640015898597 -50 2702571\
    5046125568;-1111915392443 -49 27025714914033664;-1013670585743 -50 27025714914004992;24724\
    66953 -44 27025714914001408;539855431645 -47 27025714914000904;1572993113679 -51 270257149\
    09839360;-22181888439 -50 27025714909810688;3659906382299 -49 27025714846924800;4992664894\
    981 -50 27025714846896128;6423251383043 -51 27025714846892544;-1022791728103 -49 270257148\
    46892040;1738373918781 -51 27025714844827648;2419788104255 -51 27025714844798976;458070058\
    7003 -50 27025714842730496;927599563681 -51 27025714842701824;-827018081577 -50 2702571483\
    8536192;759021556659 -50 27025714838507520;11747108337811 -51 27025714836439040;-115603841\
    7467 -51 27025714836410368;-562847627611 -47 27025714779815936;-3689539984299 -51 27025714\
    779787264;18120136812025 -51 27025714779783232;-51147403310623 -50 27025714779783176;-1386\
    791424657 -49 27025714777718784;-4621907840609 -51 27025714777690112;-47499053527499 -51 2\
    7025714777686080;-57783802758789 -50 27025714777686024;-7768624759961 -51 2702571477142732\
    8;-1141372651257 -50 27025714771398656;-34164683258487 -51 27025714771394624;-669074510783\
    35 -51 27025714771394568;11366550962285 -51 27025714769330176;-2734735301443 -50 270257147\
    69301504;-8073804408477 -49 27025714769297472;-8155164904903 -49 27025714769297416;3121994\
    962603 -51 27025714712707072;-8253864349493 -51 27025714712678400;3724524083515 -51 270257\
    14712674816;451332790799 -51 27025714712674312;-1143823001727 -49 27025714710609920;272569\
    7499151 -50 27025714710581248;-16892112527113 -51 27025714708512768;6917327611053 -51 2702\
    5714708484096;-1674406538023 -50 27025714704318464;-264157836811 -47 27025714704289792;472\
    0137020479 -49 27025714702221312;4904390773547 -51 27025714702192640;-1492231056433 -50 27\
    025714700124160;19672541126251 -51 27025714700095488;1453301003939 -50 27025714700091456;-\
    66338922074639 -51 27025714700091400;1701243216755 -50 27025714698027008;-1099476524293 -5\
    1 27025714697998336;-13347266196295 -51 27025714645598208;2113586664987 -51 27025714645569\
    536;-4511173068707 -50 27025714645565952;7722894567711 -51 27025714645565448;663766150188\
    5 -50 27025714641403904;-9262024870729 -51 27025714641375232;14033222708967 -51 2702571463\
    5112448;3998257661887 -50 27025714635083776;-2318551351091 -51 27025714633015296;473892879\
    7339 -50 27025714632986624;-29518731967679 -50 27025714632982592;10248020763547 -51 270257\
    14632982536;13857377277911 -51 27025714630918144;2295400609579 -51 27025714630889472;-1436\
    8591409037 -51 27025714511380480;-4162037919463 -51 27025714511351808;-1064861562125 -50 2\
    7025714511348224;187301481607 -51 27025714511347720;389518095441 -49 27025714509283328;339\
    3530653845 -51 27025714509254656;-27307749067351 -51 27025714507186176;-10239043327033 -5\
    1 27025714507157504;6566690755149 -51 27025714502991872;-2589910822003 -50 270257145029632\
    00;4837145924865 -51 27025714500894720;1419390898327 -51 27025714500866048;-1283883421863\
    3 -51 27025714498797568;-14731403090903 -51 27025714498768896;-52315774155525 -51 27025714\
    498764864;53776217667465 -51 27025714498764808;-2820762490327 -51 27025714496700416;143712\
    3699995 -49 27025714496671744;-6255651354527 -51 27025714494603264;1342762023417 -49 27025\
    714494574592;1166000745871 -51 27025714490408960;-1619095705453 -49 27025714490380288;-540\
    6003484421 -51 27025646060306496;10607493255857 -51 27025646060306440;-1780524877191 -48 2\
    7025646058209344;24789087088141 -51 27025646058209288;10738550978357 -49 27025646051917888\
    \x3b48960511229969 -51 27025646051917832;-47994073629667 -51 27025645980614720;-4151068076\
    4349 -51 27025645980614664;-1340581975651 -51 27025645913505856"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "11570091292395 -51 2702564\
    5913505800;86260894780181 -51 27025645779288128;1548884502651 -46 27025645779288072;-11845\
    91254341 -51 27025642033775104;2265364263753 -50 27025641899560960;17121563389407 -51 2702\
    5641899557376;-15004521355161 -51 27025641897460224;-1500707622961 -49 27025641895366656;-\
    4512510463523 -49 27025641895363072;2563609714947 -49 27025641891172352;2586426840815 -48 \
    27025641891168768;5419874741183 -51 27025641696137216;-7515226171079 -51 27025641696133632\
    \x3b6197499793343 -50 27025641694040064;27146588462387 -51 27025641694036480;-635633812231\
    9 -50 27025641689845760;-14006530688821 -51 27025641689842176;14259460240731 -50 270256416\
    85647872;-313602286757 -49 27025641496907776;10668527528227 -51 27025641496904192;-5137159\
    736361 -50 27025641494810624;-8528923255661 -51 27025641494807040;-2240263620879 -51 27025\
    641492713472;-93364395837 -48 27025641492709888;5983445634159 -49 27025641488519168;223481\
    0555737 -51 27025641488515584;-1762897437099 -51 27025641484324864;-323667410665 -50 27025\
    641484321280;-361874713539 -49 27025641482227712;7949529548489 -50 27025641482224128;96628\
    07754837 -51 27025641478029824;-79053055449 -45 27025641475936256;-2965489711029 -51 27025\
    641475932672;-5214870895231 -48 27025439899779136;-45979253443683 -51 27025439899779080;-7\
    710609511685 -50 27025439893487680;-1847127564893 -50 27025439893487624;-54677598544829 -5\
    1 27025439891390472;-45294305975429 -50 27025439755075648;-7335426459061 -51 2702543975507\
    5592;22680948598773 -51 27025439620857864;-25586049573939 -49 27025358291210240;-165945272\
    164439 -51 27025358291206656;-12716070671755 -51 27025358289113088;-30075700031669 -50 270\
    25358289109504"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1

theorem checked : ReplayPlan326337.merge 557
    (certificateNumeral% "305891906521621174949499836864722966497969366395717384962794973233267\
    4741249122499637373926003446352826663462134957452358828090960688719972026540536409210276\
    0385870279157574210121986971164995842461988254405604171688061482620772352290856795755445\
    61743088663288120280084209468855874626168580649364051525")
    (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0016.rows.take 275)
      (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0017.rows.take 282) = rows
      := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0008Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0008Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-10616730433957 -50 27025358150697472\
    \x3b-73044535092287 -51 27025358016483328;-3097141417499 -49 27025358016479744;39072193204\
    01 -48 27023655542194688;2052722454373 -49 27023655540097536;-4947015827127 -49 2702365554\
    0097025;-545890533379 -46 27023655538000384;7626772839933 -50 27023655537999880;-790006055\
    8599 -51 27023655407976960;-26715190800473 -50 27023655403782656;-627192835289 -51 2702365\
    5403782152;17090022883271 -51 27023655399588352;2070207934975 -47 27023655273759232;-44598\
    17649061 -50 27023655271662080;-4932802408491 -50 27023655271661569;3034209507995 -50 2702\
    3655269564928;8737942303859 -51 27023655269564424;-24357501640305 -50 27023655265370624;10\
    825788543683 -51 27023655263273472;19548443463693 -51 27023655261176320;-9952244185769 -5\
    0 27023655202456064;-6255609588241 -51 27023655202455560;-33968011277205 -50 2702365520245\
    5553;16014407661087 -51 27023655198261760;-9916945948757 -48 27023655198261249;96474691094\
    749 -51 27023655194067456;-18191125464163 -48 27023655194066952;-34453510956955 -51 270236\
    55194066945;-13732298395035 -50 27023655139541504;2774104152623 -49 27023655135347200;-237\
    60436443917 -51 27023655135346696;4148816876785 -48 27023655131152896;2724621325887 -50 27\
    023655126958592;-20575188498609 -51 27023655124861440;18270586759005 -50 27023655124860929\
    \x3b-5244949488401 -50 27023655122764288;45282339378457 -52 27023653528932352;107983654908\
    77 -50 27023653528928320;7407773764053 -51 27023653126307840;-6764910096865 -51 2702365312\
    6279168;-437731676369 -49 27023653126275584;-15877300459211 -51 27023653126275136;20352113\
    90215 -48 27023653124182016;38964317931897 -52 27023653115822080;34030298611507 -51 270236\
    53115793408;-565967866575 -50 27023653059198976;-3272919591811 -50 27023653059170304;-2023\
    4240246647 -51 27023653059166720;2567057637401 -51 27023653059166272;-6123798661187 -51 27\
    023653055004672;-4705072871781 -50 27023653054976000;1297744158077 -49 27023653050781696;-\
    199503267037 -46 27023653046616064;-1388268251951 -49 27023653046587392;42571949409265 -5\
    2 27023653044518912;19221534400963 -52 27023653044490240;146467158155 -51 2702365292495257\
    6;-2897452408397 -50 27023652924948544;370691346993 -49 27023652912398336;1869439641451 -5\
    1 27023652912369664;-890362857473 -48 27023652910301184;-796986931263 -48 2702365291027251\
    2;14527911018011 -52 27023652906078208;18043678496447 -47 27023586405384193;-3416468325848\
    7 -51 27023243024007232;-66907451078335 -51 27023243024007176;18120136812025 -51 270232430\
    19812928;-51147403310623 -50 27023243019812872;-47499053527499 -51 27023243015619072;-8073\
    804408477 -49 27023243015618624;-74094132568595 -50 27023243015618568;1453301003939 -50 27\
    023242946412608;-66338922074639 -51 27023242946412552;-29518731967679 -50 2702324281219532\
    8;-52315774155525 -51 27023242812194880;16006059607753 -49 27023242812194824;-540600348442\
    1 -51 27023103437574144;10607493255857 -51 27023103437570112;10738550978357 -49 2702310343\
    3379840;48960511229969 -51 27023103433375808;-1780524877191 -48 27023103429185536;24789087\
    088141 -51 27023103429181504;86260894780181 -51 27023103359979520;1548884502651 -46 270231\
    03359975488;-47994073629667 -51 27023103292870656;-41510680764349 -51 27023103292866624;-1\
    340581975651 -51 27023103158652928;11570091292395 -51 27023103158648896;-6255609588241 -5\
    1 27022143503991296;-73635795072233 -50 27022143503990792;-18191125464163 -48 270221433005\
    67552;2087662561055 -51 27022143300567048;18043678496447 -47 27021868556877888;-9860840113\
    777 -51 22518473215181312;4688930657707 -50 22518473215180808;7952319068055 -50 2251847294\
    6749440;-23022296541969 -50 22518472946745856;8899407086259 -51 22518472879640576;21703213\
    423195 -51 22518472879636992;-10039354711331 -50 22518472879636544;3823594236009 -51 22518\
    472879636488;-37587317186071 -51 22518472877543424;30656864704393 -51 22518472877539840;-3\
    3446152759967 -51 22518472873345536;-12114271487311 -50 22518472871251968;45591354698801 -\
    51 22518472871248384;2099844036897 -48 22518472869154816;13759230597391 -50 22518472869151\
    232;-17459288950951 -50 22518472745419264;-2589908868165 -48 22518472745418760;-1380965341\
    301 -48 22518472737034240;-22591985360963 -51 22518472737030656;17623219909283 -50 2251847\
    2734937088;22565071271983 -51 22518472734933504;-4185385570449 -51 22518472730739200;-7314\
    4048929807 -50 22518131490553920;-243833510908749 -51 22518131490553864;-158001893108033 -\
    51 22518131354239040;-2017868305593 -45 22518131354238984"

theorem checked : ReplayPlan326337.merge 127
    (certificateNumeral% "223079621613390921397105336607135683847296653999463285356313538221312")
    ((EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0016.rows.drop 275).take 80)
      ((EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0017.rows.drop 282).take 47) =
      rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0008Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0008



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0016.source ++
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0017.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(275, 282,
    (certificateNumeral% "305891906521621174949499836864722966497969366395717384962794973233267\
    4741249122499637373926003446352826663462134957452358828090960688719972026540536409210276\
    0385870279157574210121986971164995842461988254405604171688061482620772352290856795755445\
    61743088663288120280084209468855874626168580649364051525")
    ), (80, 47,
    (certificateNumeral% "223079621613390921397105336607135683847296653999463285356313538221312")
    )]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0008Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0008Slice001.rows

theorem rowsMatch : ReplayPlan326337.slices schedule
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0016.rows
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0017.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0016.rows.drop 355 =
    [] := List.drop_eq_nil_of_le (by decide +kernel)
  have rightEnd : EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0017.rows.drop 329 =
    [] := List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan326337.slices, List.drop_drop, Nat.reduceAdd,
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0008Slice000.checked,
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0008Slice001.checked, leftEnd,
    rightEnd, List.append_nil, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0016.checked.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0017.checked).trans
    (ReplayPlan326337.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0016.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0017.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0016.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0017.keysMatch).trans
    (ReplayPlan326337.sliceKeys _
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0016.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0017.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0008
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0009Slice000



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "8714616041857 -51 27039119643247104;1\
    2462446030813 -51 27039119636959232;-3548770945449 -51 27039119509032960;-1123725573109 -5\
    1 27039119509029376;-6415705226987 -51 27039119506932224;-9858280977113 -51 27039119504835\
    072;35514951577621 -51 27039119502741504;9545474286035 -51 27039119500644352;372956132565\
    9 -50 27039119498547200;956266586499 -48 27039119368523776;4287969116147 -50 2703911936432\
    9472;-555125436379 -50 27039119234306048;4445591297687 -51 27039119232208896;-456494663930\
    7 -50 27039119230111744;-4756273284023 -49 27039119106376192;-178090275097 -44 27039119102\
    181888;25755649523 -51 27039119100088320;17344753450699 -51 27039119095894016;478557619136\
    1 -50 27039115549605889;-12975749280113 -51 27039115079876608;30953443525847 -51 270391150\
    79844352;46059699385731 -51 27039115079843841;-194242006389 -50 27039115075649600;55009648\
    514621 -51 27039115075649537;6036052703443 -51 27039115073556480;130690657903 -49 27039115\
    073552385;16505716747997 -51 27039115065196544;976958437641 -47 27039115065163777;34266469\
    82761 -51 27039114945626176;758816205765 -49 27039114945626113;10200293542509 -50 27039114\
    939367424;12833193781975 -51 27039114939338752;179072564923 -46 27039114939334720;11248721\
    20699 -47 27039114939334657;2989595145971 -49 27039114937237512;7024463508475 -51 27039114\
    930978816;-4308506134649 -51 27039114930946112;-2288258057283 -51 27039114930946049;123106\
    81788407 -51 27039114928881664;3836027150131 -51 27039114928848904;8231386214319 -51 27039\
    114926751808;13250205481549 -50 27039114811408896;30906619141127 -51 27039114807214592;582\
    9406905223 -51 27039114796761088;4716033521909 -51 27039114792566784;956266586499 -48 2703\
    6986858569728;-1270319709231 -50 27036986856472576;3335340424929 -51 27036986852278272;-25\
    04933488949 -50 27036986850152448;8714616041857 -51 27036986848055296;1126507047071 -48 27\
    036986841792512;12462446030813 -51 27036986839695360;2779144412689 -49 27036986724352000;-\
    4564946639307 -50 27036986718060544;-25440798363079 -51 27036986715934720;1461096032449 -5\
    1 27036986713866240;-6232323354721 -50 27036986713837568;-11454634076083 -51 2703698671174\
    0416;-9858280977113 -51 27036986709643264;4785614967779 -50 27036986707574784;414751194119\
    81 -51 27036986705477632;2372529239771 -51 27036986703380480;3729561325659 -50 27036986701\
    283328;-4517665777319 -50 27036851902611520;-3185643048175 -51 27036851902611464;-33162428\
    86213 -50 27036851835502656;-956841517629 -51 27036851835502600;-8009527992115 -51 2703685\
    1833405504;-2760725762705 -50 27036851833405448;10426933394069 -51 27036851829211144;-4952\
    839666429 -50 27036851827114048;-1980211237637 -48 27036851827113992;8045116228159 -51 270\
    36851825016896;559300310233 -49 27036851825016840;-1373781766349 -48 27036851701284872;305\
    5718017063 -50 27036851692896320;25585815202733 -51 27036851692896264;1503523805107 -51 27\
    036851690799168;-1442344283489 -49 27036851690799112;15697611157659 -51 27036851686604808;\
    3162882532121 -51 27036851497861184;-2142671741215 -51 27036851497861128;1110978251579 -5\
    1 27036851493666880;-2550344699863 -51 27036851493666824;5097087974631 -50 270368514915697\
    28;-13251669353887 -51 27036851491569672;-344000202729 -51 27036851489472576;-355083220385\
    9 -51 27036851489472520;-2139052395 -44 27036851485278272;-11528662775045 -51 270368514852\
    78216;3415520506853 -49 27036851363643456;7427595375129 -51 27036851363643400;-44661136702\
    57 -51 27036851359449152;-4056764532015 -50 27036851359449096;-429773053343 -48 2703685135\
    7352000;10792694984809 -51 27036851357351944;25821565942591 -51 27036851355254848;-1328827\
    9678409 -51 27036851355254792;22648531380999 -51 27036851351060544;-2848535319015 -50 2703\
    6851351060488;15145040103649 -51 27036847808970816;-9048645992415 -51 27036847808970753;16\
    439980957901 -51 27036847672656384;6050875164469 -51 27036847672655936;1239728290369 -47 2\
    7036847672655880;9056716274613 -51 27036847672655873;4785576191361 -50 27036847668461632;-\
    2006663225367 -49 27036847668461569;4398963035197 -51 27036847339241472;941171742179 -47 2\
    7036847339208768;617574503377 -50 27036847339208705;7971629239411 -51 27036847337111553;72\
    8413673185 -50 27036847332950016;-8164169354753 -51 27036847332917312;-4619424206191 -51 2\
    7036847332917249;2989595145971 -49 27036847328727040;-4554619271407 -51 27036847322431489;\
    2936346898729 -49 27036847270003200;66897433127 -50 27036847270002696;634873505897 -50 270\
    36847270002689;13250205481549 -50 27036847265808896;-14197792271445 -51 27036847265808392;\
    6415882893627 -51 27036847265808385;801774310261 -50 27036847263711233;6594512930345 -51 2\
    7036847261614088;-3212350944331 -51 27036847255355392;-4729952535391 -51 27036847255322625\
    \x3b6036052703443 -51 27036847205023744;130690657903 -49 27036847204991040;1483293268339 -\
    50 27036847204990977;10631245278469 -51 27036847202894336;10215262777633 -51 2703684720289\
    3888;-3642039470811 -51 27036847202893832;-2044490253393 -50 27036847202893825;-1297574928\
    0113 -51 27036847198732288;12451284180689 -50 27036847198700032;14809859213915 -50 2703684\
    7198699584;-1686748507717 -48 27036847198699528;-2573191431127 -50 27036847198699521;19161\
    231546211 -51 27036847196602432;-25551301062193 -51 27036847196602376;1961181811889 -51 27\
    036847196602369;12833193781975 -51 27036847194537984;179072564923 -46 27036847194509312;63\
    17377717 -45 27036847194505224;-194242006389 -50 27036847190315008;9509050177435 -50 27036\
    847190310976;-595871706245 -49 27036847190310913;608297005813 -50 27036847188246528;-36751\
    69342091 -50 27036847188213824;-2401883852313 -49 27036847188213761;5829406905223 -51 2703\
    6847186149376;-269585506511 -50 27036847186116609;16505716747997 -51 27036847184052224;976\
    958437641 -47 27036847184019520;3717233608477 -51 27036847184019457;16001624049821 -51 270\
    36847068680192;22962547315 -44 27036847068676608;8156911450489 -51 27036847068676104;19698\
    19636391 -51 27036847064485888;11199434177813 -51 27036847064481856;-5158579260617 -49 270\
    36847064481793;12310681788407 -51 27036847054028800;3836027150131 -51 27036847054000128;-2\
    204386029905 -51 27036847053996033;123881007285 -45 27036847051931648;-2481551469285 -50 2\
    7036847051898881;5807869496849 -51 27036847049834496;-4308506134649 -51 27036847049805824;\
    5062080626899 -51 27036847049801792;-14171417876889 -51 27036847049801729;8231386214319 -5\
    1 27036847045611520;5871761858813 -50 27034787896131584;35769242295597 -51 270347878940057\
    60;46357117138431 -52 27034787885645824;1132870429183 -48 27034787701096448;1417270854941\
    5 -51 27034787694804992;13796513507293 -50 27034787692707840;1964057862389 -47 27034787692\
    679168;8665715109873 -51 27034787688484864;202638925081 -47 27034787686387712;167162737218\
    99 -50 27034787684319232;10158656312811 -50 27034787680124928;18997046320521 -51 270347876\
    78027776;8732998031409 -51 27034513355837440;1419120136483 -51 27034513355833345;-18618707\
    17099 -48 27034513288728576;18902614178339 -51 27034513288724481;587926750281 -47 27034513\
    091596288;-1171581144659 -51 27034513091592193;-24009117126823 -51 27034513087401984;-1173\
    8665704793 -51 27034513087397889;9619610992663 -51 27034513085304832;-1581144021143 -48 27\
    034513085300737;19548912086315 -51 27034513083207680;-6993965161169 -50 27034513083203585;\
    7082029923383 -51 27034513079013376;-8080956294751 -50 27034513079009281;12106297667815 -5\
    1 27034513076916224;4794937644551 -51 27034513076912129;-21786077364679 -51 27034513020293\
    120;429101798497 -48 27034513020289025;-11503650568437 -51 27034513018195968;630466947682\
    1 -51 27034513018191873;-2403948347551 -51 27034513016098816;7192873184529 -50 27034513016\
    094721;-9627775330553 -51 27034513009807360;-972078925005 -50 27034513009803265;-900608290\
    9009 -50 27034513007710208;15797832341285 -51 27034513007706113;788995938809 -47 270345129\
    51087104;-20671515786365 -51 27034512951083009;-12552061377801 -51 27034512948989952;-4724\
    098014981 -51 27034512948985857;14432898976283 -51 27034512942698496;-13183419904731 -51 2\
    7034512942694401;-2278707103441 -51 27034512940601344;-6757664414345 -51 27034512940597249\
    \x3b2152561496103 -51 27034512823160832;16546646385825 -51 27034512823156737;181884908755 \
    -47 27034512818966528;3430859010129 -50 27034512818962433;-7256870718109 -50 2703451281686\
    9376;-25303046047183 -51 27034512816865281;-22272571248305 -51 27034512814772224;-59663555\
    427 -49 27034512814768129;203900618127 -51 27034512810577920;-25717084688805 -51 270345128\
    10573825;-7987360340701 -51 27034512808480768;-19471112045901 -51 27034512808476673;751151\
    2494195 -50 27034512806383616;5859237989141 -51 27034512806379521;-10310854862153 -51 2703\
    4512804286464;13938906057991 -51 27034512804282369;2247926556299 -51 27034512802189312;-77\
    0511399547 -51 27034512802185217;-3946052895869 -51 27034512800092160;-2090388960731 -49 2\
    7034512800088065;-4517665777319 -50 27034506582032448;-3185643048175 -51 27034506582032392\
    \x3b-2142671741215 -51 27034506577838144;3162882532121 -51 27034506577838088;509708797463\
    1 -50 27034506575740992;-13251669353887 -51 27034506575740936;-3316242886213 -50 270345065\
    14923584;-956841517629 -51 27034506514923528;-2550344699863 -51 27034506510729280;11109782\
    51579 -51 27034506510729224;-344000202729 -51 27034506508632128;-3550832203859 -51 2703450\
    6508632072;-8009527992115 -51 27034506506534976;-2760725762705 -50 27034506506534920;10426\
    933394069 -51 27034506502340616;-4952839666429 -50 27034506498146368;-1980211237637 -48 27\
    034506498146312;8045116228159 -51 27034506496049216;559300310233 -49 27034506496049160;341\
    5520506853 -49 27034506372317248;7427595375129 -51 27034506372317192;-4466113670257 -51 27\
    034506368122944;-4056764532015 -50 27034506368122888;-429773053343 -48 27034506363928640;1\
    0792694984809 -51 27034506363928584;25821565942591 -51 27034506361831488;-13288279678409 -\
    51 27034506361831432;-1373781766349 -48 27034506313596936;-2139052395 -44 2703450630730553\
    6;-11528662775045 -51 27034506307305480;3055718017063 -50 27034506296819776;2558581520273\
    3 -51 27034506296819720;1503523805107 -51 27034506294722624;-1442344283489 -49 27034506294\
    722568;22648531380999 -51 27034506290528320;-2848535319015 -50 27034506290528264;156976111\
    57659 -51 27034506288431112;-12298593164513 -51 27034375570849793;80617041984077 -52 27034\
    375568756736;19328960809377 -51 27034375568752641;10872941666233 -50 27034375447117825;483\
    1840532419 -50 27034375436636160;-2315482008929 -50 27034375436632065;-14832332435695 -50 \
    27034375434539008;2066842871595 -51 27034375434534913;28994768750847 -51 27034375432441856\
    \x3b51647625016503 -52 27034375432437761;2466227169925 -51 27034375367430144;-27778477752\
    9 -48 27034375367426049;-1452295083017 -49 27034375363235840;23523541065537 -51 2703437536\
    3231745;20712210438963 -51 27034375361134593;66897433127 -50 27034373706481672;-9048645992\
    415 -51 27034373700190272;-3642039470811 -51 27034373700190216;-14197792271445 -51 2703437\
    3505155080;9056716274613 -51 27034373498863680;-1686748507717 -48 27034373498863624;123972\
    8290369 -47 27034373496766472;-2006663225367 -49 27034373490475016;801774310261 -50 270343\
    73438046216;634873505897 -50 27034373431754816;-25551301062193 -51 27034373431754760;64158\
    82893627 -51 27034373423366152;6594512930345 -51 27034373303828544;6317377717 -45 27034373\
    299634240;7971629239411 -51 27034373297537088;617574503377 -50 27034373295439936;815691145\
    0489 -51 27034373295439880;-4619424206191 -51 27034373289148480;-5158579260617 -49 2703437\
    3289148424;-4729952535391 -51 27034373287051328;-2481551469285 -50 27034373287051272;-2204\
    386029905 -51 27034373284954120;-4554619271407 -51 27034373282857024;1961181811889 -51 270\
    34373169610760;-2044490253393 -50 27034373163319360;-595871706245 -49 27034373163319304;14\
    83293268339 -50 27034373161222152;-2573191431127 -50 27034373154930696;-269585506511 -50 2\
    7034373152833544;-2401883852313 -49 27034373148639296;-14171417876889 -51 2703437314863924\
    0;3717233608477 -51 27034373144444936;32048271597345 -51 27030319320268808;-1512692362293 \
    -50 27030319318171712;-7076822564271 -50 27030318850506816;-850748976631 -49 2703031885050\
    6760;32361253512945 -51 27030318848409664;10118089999005 -49 27030318844215304;-3762666679\
    315 -50 27030318842118208;-4076325772535 -48 27030318835826696;5372192383247 -49 270303188\
    33729600;5871761858813 -50 27025991803109376;35769242295597 -51 27025991800983552;46357117\
    138431 -52 27025991792623616;1132870429183 -48 27025991670988800;2109119436751 -49 2702599\
    1666794496;8214013537933 -51 27025991666765824;-6341558777093 -51 27025991664668672;117649\
    24731489 -51 27025991658405888;20059258755569 -51 27025991656308736;14172708549415 -51 270\
    25991601782784;9578274633791 -50 27025991599685632;23210912260291 -51 27025991599656960;57\
    36565485319 -51 27025991595491328;9270708401647 -51 27025991595462656;202638925081 -47 270\
    25991593365504;21667622712309 -51 27025991591297024;258053870053 -51 27025991587102720;189\
    97046320521 -51 27025991585005568;-10959720683219 -50 27025923352035392;30013669490913 -5\
    1 27025923352035329;-9836473237383 -50 27025923219914760;-26407854596869 -51 2702592321991\
    4753;14016794425809 -51 27025923217817664;-6252758911737 -50 27025923217817601;50576020710\
    67 -50 27025923215720512;-13438009263093 -50 27025923215720449;21933067455211 -51 27025923\
    213623304;35601383878947 -51 27025923213623297;-1512692362293 -50 27025923211526208;124083\
    1961391 -48 27025923211526145;22476448734911 -51 27025923083599936;-9344287080705 -50 2702\
    5923083599873;6579249042875 -50 27025923081502721;-2067117425305 -51 27025923077308480;-17\
    493909786993 -51 27025923077308417;1161574520421 -47 27025923073114113;17995911261109 -51 \
    27025922951479304;9593824725625 -50 27025922951479297;-3762666679315 -50 27025922949382208\
    \x3b8988898944765 -51 27025922949382145;3058559714643 -51 27025922947285056;-145513783668\
    7 -50 27025922947284993;24380182998019 -51 27025922945187904;-1335878481219 -51 2702592294\
    5187848;1890210345233 -48 27025922945187841;573264346473 -46 27025922943090752;43530619861\
    47 -49 27025922943090689;-11496655711343 -51 27025922938896448;-2965915912239 -50 27025922\
    938896385;-21113950468937 -51 27025922936799240;4785004944325 -49 27025922936799233;537219\
    2383247 -49 27025922934702144;2516873362589 -47 27025922934702081;6706327102847 -51 270259\
    22880176129;-25528576863753 -51 27025922875981825;-36145922717467 -51 27025922871787521;36\
    34375198839 -47 27025922867593217;-1861870717099 -48 27025715048219136;18902614178339 -51 \
    27025715048218632;587926750281 -47 27025715046121984;-1171581144659 -51 27025715046121480;\
    8732998031409 -51 27025714909807104;1419120136483 -51 27025714909806600;19548912086315 -5\
    1 27025714846892544;-6993965161169 -50 27025714846892040;7082029923383 -51 270257148447953\
    92;-8080956294751 -50 27025714844794888;-24009117126823 -51 27025714842698240;-11738665704\
    793 -51 27025714842697736;9619610992663 -51 27025714838503936;-1581144021143 -48 270257148\
    38503432;12106297667815 -51 27025714836406784;4794937644551 -51 27025714836406280;-1255206\
    1377801 -51 27025714779783680;-4724098014981 -51 27025714779783176;10912236126237 -50 2702\
    5714777686528;-2048330292953 -49 27025714777686024;788995938809 -47 27025714771395072;-206\
    71515786365 -51 27025714771394568;-7391573276191 -51 27025714769297920;-4990098732919 -51 \
    27025714769297416;-2403948347551 -51 27025714712674816;7192873184529 -50 27025714712674312\
    \x3b-10887791863409 -50 27025714710577664;12042044929049 -51 27025714710577160;-2178607736\
    4679 -51 27025714708480512;429101798497 -48 27025714708480008;-11503650568437 -51 27025714\
    704286208;6304669476821 -51 27025714704285704;12147808396265 -51 27025714702189056;-139862\
    02779059 -51 27025714702188552;-2278707103441 -51 27025714700091904;-6757664414345 -51 270\
    25714700091400;-9006082909009 -50 27025714697994752;15797832341285 -51 27025714697994248;2\
    152561496103 -51 27025714641371648;16546646385825 -51 27025714641371144;2452162482193 -49 \
    27025714635080192;-21087312327429 -51 27025714635079688;146063293665 -51 27025714632983040\
    \x3b5545537235689 -50 27025714632982536;10329726826469 -51 27025714630885888;-525217174210\
    7 -50 27025714630885384;-22272571248305 -51 27025714511348224;-59663555427 -49 27025714511\
    347720;-9604749310645 -51 27025714509251072;-144680386293 -46 27025714509250568;1818849087\
    55 -47 27025714507153920;3430859010129 -50 27025714507153416;-7256870718109 -50 2702571450\
    2959616;-25303046047183 -51 27025714502959112;-7987360340701 -51 27025714500862464;-194711\
    12045901 -51 27025714500861960;-5228459077909 -50 27025714498765312;2847831586613 -51 2702\
    5714498764808;4693298161921 -51 27025714496668160;16363581473355 -51 27025714496667656;224\
    7926556299 -51 27025714494571008;-770511399547 -51 27025714494570504;-3946052895869 -51 27\
    025714490376704;-2090388960731 -49 27025714490376200;30013669490913 -51 27023655542194184;\
    -26407854596869 -51 27023655542194177;-6252758911737 -50 27023655407976449;-1343800926309\
    3 -50 27023655403782152;35601383878947 -51 27023655403782145;1240831961391 -48 27023655399\
    587841;-9344287080705 -50 27023655273758728;9593824725625 -50 27023655273758721;-216675497\
    4255 -49 27023655271661576;6579249042875 -50 27023655269564424;-8826889889973 -51 27023655\
    265370120;-3781594781411 -50 27023655265370113;3312959221269 -51 27023655263272961;1161574\
    520421 -47 27023655261175816;6706327102847 -51 27023655202455560"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-3111130929843 -49 270236\
    55202455553;-13084053144381 -51 27023655198261249;-36145922717467 -51 27023655194066952;28\
    744558704181 -51 27023655194066945;8988898944765 -51 27023655139540993;-1455137836687 -50 \
    27023655135346696;11342436162343 -50 27023655135346689;4353061986147 -49 27023655131152385\
    \x3b-9244791045747 -51 27023655126958088;4785004944325 -49 27023655126958081;2940544447724\
    3 -51 27023655124860929;2516873362589 -47 27023655122763777;10872941666233 -50 27023653124\
    177984;28994768750847 -51 27023653115789824;51647625016503 -52 27023653115789376;-23154820\
    08929 -50 27023653054972416;4831840532419 -50 27023653054971968;-12298593164513 -51 270236\
    53050777664;-14832332435695 -50 27023653046583808;2066842871595 -51 27023653046583360;8061\
    7041984077 -52 27023653044486656;19328960809377 -51 27023653044486208;-1452295083017 -49 2\
    7023652912366080;23523541065537 -51 27023652912365632;2466227169925 -51 27023652910268928;\
    -277784777529 -48 27023652910268480;20712210438963 -51 27023652906074176;43647838611341 -5\
    1 22518543811609088;20416812395571 -51 22518543805321216;938328361867 -49 2251854367739494\
    4;27900418965211 -51 22518543677391360;33200937599485 -51 22518543675294208;-1872243714289\
    1 -51 22518543673197056;39932136048519 -50 22518543671103488;10444410339881 -50 2251854366\
    9006336;974929168369 -46 22518543666909184;-11127421645637 -50 22518472946745408;-16378779\
    81131 -51 22518472946745352;-7509437805003 -50 22518472879636544;-1196405623549 -50 225184\
    72879636488;-26151231963959 -50 22518472877539392;7651944908435 -51 22518472877539336;-565\
    5673851073 -49 22518472873345032;-47585423446113 -51 22518472871247936;-31519135557523 -5\
    1 22518472871247880"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1

theorem checked : ReplayPlan326337.merge 512
    (certificateNumeral% "178527619866665388196709898396954195386493567457370040896723192631089\
    7043542502124582851363691018688999424016637252198724548137535360931927272890087779773039\
    9703134571045179914174832109049271808568786202789778735445675710905331902720855213802578\
    2845982239511862964088533394523859083314721485403569041790293")
    (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0018.rows.take 273)
      (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0019.rows.take 239) = rows
      := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0009Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0009Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "64596274657673 -51 22518472869150784;2850\
    5051949747 -51 22518472869150728;-9825862732145 -51 22518472745418760;2477956672767 -50 225184\
    72737030208;15398473075629 -49 22518472737030152;29264253072257 -51 22518472734933056;-3380151\
    0602833 -51 22518472734933000;6625631598915 -49 22518472730738696"

theorem checked : ReplayPlan326337.merge 8 256
    ((EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0018.rows.drop 273).take 7)
      ((EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0019.rows.drop 239).take 1) =
      rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0009Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0009



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0018.source ++
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0019.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(273, 239,
    (certificateNumeral% "178527619866665388196709898396954195386493567457370040896723192631089\
    7043542502124582851363691018688999424016637252198724548137535360931927272890087779773039\
    9703134571045179914174832109049271808568786202789778735445675710905331902720855213802578\
    2845982239511862964088533394523859083314721485403569041790293")), (7, 1, 256)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0009Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0009Slice001.rows

theorem rowsMatch : ReplayPlan326337.slices schedule
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0018.rows
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0019.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0018.rows.drop 280 =
    [] := List.drop_eq_nil_of_le (by decide +kernel)
  have rightEnd : EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0019.rows.drop 240 =
    [] := List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan326337.slices, List.drop_drop, Nat.reduceAdd,
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0009Slice000.checked,
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0009Slice001.checked, leftEnd,
    rightEnd, List.append_nil, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0018.checked.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0019.checked).trans
    (ReplayPlan326337.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0018.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0019.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0018.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0019.keysMatch).trans
    (ReplayPlan326337.sliceKeys _
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0018.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0019.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0009
end
end

/- ENReplay.Coefficients.Block329UpperMerge03Part0005 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge03Part0005



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0010.source ++
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0011.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "2349916769053 -51 27039119645347840;-\
    3100912824223 -50 27039119645344256;-321805393289 -50 27039119645343752;1287445509265 -50 \
    27039119643247104;-1032444726243 -51 27039119643246600;18499099251121 -51 2703911963695564\
    8;-7705293030797 -51 27039119636955144;-6921993661733 -51 27039119511130112;-652740955801 \
    -49 27039119511126528;1397687906519 -50 27039119511126080;29225844768733 -51 2703911950903\
    2960;6115017584921 -51 27039119509029376;-1393847076583 -48 27039119509028928;-71097656938\
    17 -51 27039119509028872;432346234455 -50 27039119506932224;16723931925895 -51 27039119506\
    931720;1346708591947 -48 27039119504835072;9460252857861 -50 27039119504834624;-5919228458\
    309 -51 27039119502737920;-426175116183 -51 27039119502737472;-6341241697709 -51 270391195\
    02737416;456616788613 -49 27039119500640768;-251249059225 -48 27039119500640264;9885088971\
    337 -51 27039119498543616;19094741247327 -51 27039119498543168;13434151815929 -51 27039119\
    376908800;244783499791 -48 27039119376908296;5198979096705 -50 27039119368520192;417674730\
    5457 -51 27039119368519688;-21512284705627 -51 27039119364325888;-2049356113417 -49 270391\
    19364325440;-5453788112253 -51 27039119364325384;1862167014193 -48 27039119242691072;62288\
    1364157 -48 27039119242690624;-3464155625641 -51 27039119234302464;364499835125 -47 270391\
    19234302016;-663753989071 -48 27039119232205312;-665710600391 -48 27039119232204864;-21989\
    54360601 -51 27039119230108160;13137143163735 -51 27039119230107712;-1267435988145 -51 270\
    39119108476928;-2749964709517 -50 27039119108473344;12699636116263 -51 27039119108472840;4\
    510573842129 -51 27039119106379776;-2531493416599 -49 27039119106375688;7796814986379 -50 \
    27039119102185472;2577374540187 -51 27039119102181440;-4855129029387 -50 27039119102181384\
    \x3b-2501246587175 -50 27039119100084736;8310432864519 -51 27039119100084232;1150242027571\
    7 -51 27039119095890432;-7417323090693 -50 27039119095889984;7847184433101 -51 27039119095\
    889928;-63952025037 -46 27039115549605896;995535423975 -47 27039115079876608;570255844850\
    5 -50 27039115079847936;28823484372083 -51 27039115079844352;-7557224326341 -51 2703911507\
    9843848;10856066827893 -51 27039115075649600;1168861722695 -51 27039115075649544;222709285\
    45441 -51 27039115075649537;2588104039825 -51 27039115073552896;-404089024801 -50 27039115\
    073552392;12977673256627 -50 27039115065164288;8024150712737 -51 27039115065163784;1265698\
    1995273 -51 27039114945626176;21035069671075 -51 27039114945626120;11498658924855 -51 2703\
    9114945626113;-37945594297779 -51 27039114939335168;1538816347509 -49 27039114939334720;23\
    64760601831 -50 27039114939334664;3924709039007 -51 27039114939334657;-5207248817591 -50 2\
    7039114937237505;25867084311479 -51 27039114930946560;-1671941456331 -51 27039114930946112\
    \x3b4275959661355 -51 27039114930946056;-199049854887 -48 27039114930946049;5585556091367 \
    -51 27039114928849408;-1203577292379 -51 27039114928848897;10041198136265 -51 270391149267\
    51745;2870562811421 -49 27039114813505544;2415819344255 -50 27039114813505537;358078549372\
    5 -50 27039114811412480;1326608307653 -49 27039114811408392;273217800501 -46 2703911481140\
    8385;4456973426505 -51 27039114807218176;-4417411622841 -51 27039114807214144;-66967213862\
    05 -51 27039114807214088;1226550003039 -49 27039114807214081;19374949137541 -51 2703911479\
    6728832;-5841153005463 -51 27039114796728328;2580459456339 -50 27039114796728321;700624423\
    9859 -50 27039114792534528;-2428346167559 -50 27039114792534080;4885765275475 -50 27039114\
    792534024;26113013013919 -51 27039114792534017;13434151815929 -51 27036987395411968;244783\
    499791 -48 27036987395407936;6342449331395 -51 27036987395407873;1862167014193 -48 2703698\
    7259097088;622881364157 -48 27036987259093504;5198979096705 -50 27036986858541056;41767473\
    05457 -51 27036986858537472;13285524037159 -50 27036986858536968;-3592847270395 -51 270369\
    86858536961;2349916769053 -51 27036986856472576;-8244841360309 -51 27036986856443904;-3218\
    05393289 -50 27036986856440320;-5453788112253 -51 27036986856439872;13045269926811 -50 270\
    36986856439816;5569069203983 -50 27036986856439809;-8774187538209 -51 27036986852249600;36\
    4499835125 -47 27036986852246016;-665710600391 -48 27036986852245568;369806096741 -51 2703\
    6986850152448;-7109765693817 -51 27036986850148416;33424637277735 -51 27036986850148353;12\
    87445509265 -50 27036986848055296;-1032444726243 -51 27036986848051712;22794458134753 -51 \
    27036986848051208;-903122517237 -48 27036986848051201;-31412986017 -46 27036986841763840;-\
    6341241697709 -51 27036986841759808;10275064670979 -50 27036986841759745;18499099251121 -5\
    1 27036986839666688;-7705293030797 -51 27036986839663104;3470718023481 -49 270369868396626\
    00;943435166427 -49 27036986839662593;-1267435988145 -51 27036986724352000;-1248459920639\
    9 -50 27036986724323328;-2049356113417 -49 27036986724319744;12699636116263 -51 2703698672\
    4319296;-140872498389 -47 27036986724319240;6195359686907 -50 27036986724319233;-692199366\
    1733 -51 27036986722254848;-652740955801 -49 27036986722226176;1397687906519 -50 270369867\
    22222592;-2198954360601 -51 27036986718031872;13137143163735 -51 27036986718028288;5375266\
    311039 -51 27036986715963392;16723931925895 -51 27036986715931136;-2531493416599 -49 27036\
    986715930688;-9130232878865 -51 27036986715930632;7305299725155 -50 27036986715930625;1195\
    145333041 -46 27036986713866240;1436302872045 -49 27036986713837568;-1393847076583 -48 270\
    36986713833984;-4855129029387 -50 27036986713833536;451952971497 -50 27036986713833480;-91\
    83189518863 -51 27036986713833473;6574824084179 -51 27036986711740416;2577374540187 -51 27\
    036986711736384;4394774943155 -50 27036986711736321;1346708591947 -48 27036986709643264;94\
    60252857861 -50 27036986709639680;-1588013009949 -50 27036986707546112;-251249059225 -48 2\
    7036986707542528;8310432864519 -51 27036986707542080;5353883417407 -51 27036986707542024;5\
    033460120937 -49 27036986707542017;705081574309 -47 27036986705448960;-426175116183 -51 27\
    036986705445376;7847184433101 -51 27036986705444928;-4845462703817 -50 27036986705444872;4\
    97300101607 -48 27036986705444865;-293306113687 -47 27036986703351808;-7417323090693 -50 2\
    7036986703347776;13783069919107 -51 27036986703347713;9885088971337 -51 27036986701254656;\
    19094741247327 -51 27036986701251072;-586229348875 -51 27036847808974848;2330206984429 -5\
    1 27036847672688640;5702558448505 -50 27036847672659968;-63952025037 -46 27036847668465664\
    \x3b2364760601831 -50 27036847339212800;-12078354157775 -51 27036847339209216;210350696710\
    75 -51 27036847332921344;6673379230295 -50 27036847332917760;-5207248817591 -50 2703684732\
    8723008;8623995179245 -51 27036847270035456;-6696721386205 -51 27036847270006784;-20187300\
    3815 -47 27036847270002752;3580785493725 -50 27036847265841152;1326608307653 -49 270368472\
    65812480;273217800501 -46 27036847265808448;2870562811421 -49 27036847263715328;2415819344\
    255 -50 27036847263711296;4885765275475 -50 27036847255326720;2450143472307 -51 2703684725\
    5323136;8669800666771 -50 27036847255322688;-404089024801 -50 27036847204995072;2588104039\
    825 -51 27036847204991488;628353092953 -48 27036847202926592;877545535785 -50 270368472028\
    97920;995535423975 -47 27036847198732288;-4943715655385 -50 27036847198703616;288234843720\
    83 -51 27036847198700032;-4417411622841 -51 27036847196635136;-1041755438185 -49 270368471\
    96606464;2034042018299 -49 27036847196602880;-12531377082655 -51 27036847194505728;3924709\
    039007 -51 27036847194505280;5829242084269 -51 27036847190315008;22270928545441 -51 270368\
    47190310976;4275959661355 -51 27036847188217856;3187589755481 -49 27036847188214272;-58411\
    53005463 -51 27036847186120704;19374949137541 -51 27036847186117120;2580459456339 -50 2703\
    6847186116672;8024150712737 -51 27036847184023552;12977673256627 -50 27036847184019968;153\
    8816347509 -49 27036847068708864;-13335863057349 -51 27036847068676160;12656981995273 -51 \
    27036847064485888;-1848099535735 -51 27036847064481856;5585556091367 -51 27036847053996544\
    \x3b-1203577292379 -51 27036847053996096;-2428346167559 -50 27036847051902976;115623450074\
    11 -51 27036847051899392;8773411680377 -51 27036847051898944;-1671941456331 -51 2703684704\
    9805824;13116725289555 -51 27036847049802240;-199049854887 -48 27036847049801792;100411981\
    36265 -51 27036847045607488;6342449331395 -51 27035887883780097;13045269926811 -50 2703588\
    7212691968;4442089216871 -50 27035887212691464;6195359686907 -50 27035887212691457;1328552\
    4037159 -50 27035887210594816;-3592847270395 -51 27035887210594312;-9130232878865 -51 2703\
    5887204302856;7305299725155 -50 27035887204302849;34328543220729 -51 27035887200108608;-39\
    3639632553 -51 27035887200108545;22794458134753 -51 27035887198011904;-903122517237 -48 27\
    035887198011400;5353883417407 -51 27035887195914248;5033460120937 -49 27035887195914241;27\
    14800983581 -49 27035887191720000;17761470731963 -51 27035887191719937;3470718023481 -49 2\
    7035887189623296;943435166427 -49 27035887189622792;42096447501407 -52 27034788233744384;1\
    3849189327851 -51 27034788233740800;1449934161383 -50 27034787896102912;4487521926257 -51 \
    27034787896098880;-3365598755497 -51 27034787894001672;73995682575653 -52 2703478788561715\
    2;41823350412799 -52 27034787885613064;6787585845625 -51 27034787701067776;2708168375643 -\
    51 27034787701063688;-494709987259 -50 27034787694776320;4574126951615 -51 270347876947727\
    36;4463257629037 -51 27034787692675584;-292701071299 -49 27034787692675080;4260053622611 -\
    49 27034787688480832;-4406880225733 -51 27034787688480776;3956060781123 -50 27034787686384\
    128;28523872464015 -51 27034787684290560;-3347728951891 -50 27034787684286976;184412972240\
    35 -51 27034787684286472;23060820582439 -51 27034787680096256;-2659612222665 -51 270347876\
    80092224;48612421833171 -52 27034787680092168;37845453099255 -52 27034787677999104;1510147\
    8908003 -50 27034787677995520;36760833117089 -51 27030323413909512;2571573514311 -51 27030\
    323413909505;5430838523437 -50 27030323411812416;23129757643787 -51 27030323411812353;-950\
    8565631831 -51 27030323407618056;7414821593765 -49 27030323407618049;19688535432247 -51 27\
    030323405520960;1016854742705 -46 27030323405520897;-14543592803195 -50 27030323139182656;\
    -1691333049121 -47 27030323139182600;28074078747843 -51 27030323139182593;-173726699551 -4\
    5 27030323137085504;44439642101811 -51 27030323137085441;16222066815205 -50 27030323009159\
    232;-23416496183881 -50 27030323009159169;-8441096640871 -50 27030323002867776;74520188010\
    331 -51 27030323002867713;4558291564347 -50 27030319320268808;7385153944957 -49 2703031932\
    0268801;16530133530705 -51 27030319318171649;10732121072061 -49 27030318850506816;-9704604\
    572781 -51 27030318850506760;8043660820343 -50 27030318850506753;44484008800497 -51 270303\
    18848409601;-409103557549 -51 27030318844215304;-7175784926157 -51 27030318844215297;13155\
    610600939 -51 27030318842118145;-3466642225427 -51 27030318835826696;19144032055659 -51 27\
    030318835826689;24710941911177 -51 27030318833729537;11448358411555 -51 27030318714191936;\
    -4492484080427 -50 27030318714191873;677775028355 -48 27030318699511872;-3205629425007 -4\
    8 27030318699511809;42096447501407 -52 27025992140722176;13849189327851 -51 27025992140718\
    592;1449934161383 -50 27025991803080704;4487521926257 -51 27025991803077120;-380460070504\
    9 -51 27025991803076672;28074078747843 -51 27025991803076616;15286832820039 -50 2702599180\
    3076609;-3365598755497 -51 27025991800979968;3305143770907 -51 27025991800979464;313615254\
    41395 -51 27025991800979457;73995682575653 -52 27025991792594944;41823350412799 -52 270259\
    91792591360;25301688221781 -51 27025991792590856;42226637726019 -51 27025991792590849;6787\
    585845625 -51 27025991670960128;2708168375643 -51 27025991670956544;-1691333049121 -47 270\
    25991670956096;-6836936360571 -50 27025991670956040;-2093914909813 -48 27025991670956033;8\
    69314578369 -50 27025991668858944;44439642101811 -51 27025991668858888;4323483646783 -51 2\
    7025991668858881;-292701071299 -49 27025991666762240;-27371678358045 -51 27025991666761792\
    \x3b1702663341691 -49 27025991666761736;109321554205927 -51 27025991666761729;-44068802257\
    33 -51 27025991664665088;49241877373829 -51 27025991664664584;-13068106401615 -50 27025991\
    664664577;-5120438994263 -50 27025991662567488;23129757643787 -51 27025991662567432;322264\
    0271769 -51 27025991662567425;5849295217443 -49 27025991658377216;18441297224035 -51 27025\
    991658373632;-17867925697 -41 27025991658373184;13679760223915 -49 27025991658373128;67574\
    27652605 -51 27025991658373121;16299279010859 -51 27025991656280064;48612421833171 -52 270\
    25991656276480;2375154088613 -51 27025991656275976;57914683737 -46 27025991656275969;10205\
    714301643 -51 27025991654178880;1016854742705 -46 27025991654178824;-14651189127267 -51 27\
    025991654178817;-494709987259 -50 27025991601754112;4574126951615 -51 27025991601750528;44\
    63257629037 -51 27025991599653376;-7609621776021 -50 27025991599652872;16336924744325 -50 \
    27025991599652865;4260053622611 -49 27025991595459072;63959546878659 -51 27025991595458624\
    \x3b-39802964439937 -51 27025991595458568;-52958892637039 -51 27025991595458561;3956060781\
    123 -50 27025991593361920;5126691594243 -51 27025991591268352;-3347728951891 -50 270259915\
    91264768;1866940141923 -46 27025991591264264;-93989996473 -45 27025991591264257;1690385392\
    895 -49 27025991587074048;-2659612222665 -51 27025991587070464;-7105052310425 -51 27025991\
    587070016;69931407188703 -51 27025991587069960;10409092248465 -49 27025991587069953;378454\
    53099255 -52 27025991584976896;15101478908003 -50 27025991584973312;1241999166063 -47 2702\
    5923352035336;-5710235148563 -51 27025923219914816;15803011138515 -51 27025923217817608;73\
    85153944957 -49 27025923215720456;4558291564347 -50 27025923213623304;16530133530705 -51 2\
    7025923211526152;-7175784926157 -51 27025923083599880;-6703866486893 -51 27025923077308424\
    \x3b-409103557549 -51 27025922951479360;13155610600939 -51 27025922949382152;291920147057\
    1 -51 27025922947285000;10732121072061 -49 27025922945187904;-1997184712109 -50 2702592294\
    5187848;14340498830991 -50 27025922943090696;19144032055659 -51 27025922938896392;-3466642\
    225427 -51 27025922936799240;24710941911177 -51 27025922934702088;-7842418255083 -50 27025\
    922880176136;11448358411555 -51 27025922875981888;52342721479 -44 27025922875981832;-12747\
    71227997 -50 27025922871787528;677775028355 -48 27025922867593280;-11547746472031 -50 2702\
    5922867593224;11608712180199 -51 27023792712712256;15286832820039 -50 27023792712712200;-2\
    093914909813 -48 27023792712712193;4239079852453 -51 27023792710615104;68151150912161 -51 \
    27023792710615041;3305143770907 -51 27023792708517952;29473331909613 -50 27023792708517896\
    \x3b47237825219025 -51 27023792708517889;3132469315075 -48 27023792702226496;-859630309760\
    1 -50 27023792702226433;25301688221781 -51 27023792700129344;273814190419397 -52 270237927\
    00129288;155636036497399 -51 27023792700129281;6428568964001 -50 27023792578494976;4323483\
    646783 -51 27023792578494465;-14890634101305 -51 27023792574300672;-8189215624217 -51 2702\
    3792574300224;68042145865217 -50 27023792574300168;43342549182319 -51 27023792574300161;31\
    515413248249 -51 27023792572203072;-128483292523 -44 27023792572203009;-2637819379425 -48 \
    27023792570106368;3222640271769 -51 27023792570105857;-1603259048321 -49 27023792565912064\
    \x3b13788325929977 -49 27023792565911616;-54466167446489 -51 27023792565911560;19390591271\
    8839 -51 27023792565911553;9777140971317 -51 27023792563814464;65213025112279 -50 27023792\
    563814401;-2370705282651 -49 27023792561717760;-14651189127267 -51 27023792561717249;31120\
    019474009 -50 27022693060575296;26497948294911 -49 27022693060575233;27585138377831 -51 27\
    022693058478592;47237825219025 -51 27022693058478081;-9050105190003 -48 27022693052186688;\
    280842324069953 -51 27022693052186625;189360914967359 -52 27022693050089984;15563603649739\
    9 -51 27022693050089473;564898426835 -46 22518543813709824;-722373107237 -48 2251854381370\
    6240;596724734517 -50 22518543813705736;11664299740451 -50 22518543811609088;-439080586046\
    1 -50 22518543811608584;1396417509049 -45 22518543805317632;39309735008747 -51 22518543805\
    317128;3863710950425 -50 22518543679492096;-312704700079 -49 22518543679488512;77603163338\
    17 -50 22518543679488064;4083391022351 -47 22518543677394944;-13827946100293 -51 225185436\
    77391360;60944203180393 -51 22518543677390912;-7426518708595 -50 22518543677390856;4439784\
    44751 -46 22518543675294208;26567656546845 -51 22518543675293704;-1561615483609 -51 225185\
    43673197056;18274883089105 -51 22518543673196608;119915085078263 -51 22518543671099904;133\
    03872737549 -51 22518543671099456;40206496181637 -51 22518543671099400;40111393480277 -51 \
    22518543669002752;-17549386614435 -51 22518543669002248;56268709862647 -51 225185436669056\
    00;12262434587079 -49 22518543666905152;4214145702741 -48 22518268797386760;-697687754282\
    1 -51 22518268797386753;9552465060287 -50 22518268795289664;51755254858533 -51 22518268795\
    289601;-20750056988043 -47 22518268791095304;132262583636887 -50 22518268791095297;6366107\
    0993455 -51 22518268788998208;19933701855741 -47 22518268788998145"

theorem rowsMatch : ReplayPlan326337.merge 494
    (certificateNumeral% "208581414077761433738264975835638581473471312672406994151708882714171\
    2563301162735366221087072142539893056814789382830696469840027511692523940244557903700850\
    4035586827492293482904896434592963201514387642026049730105981805157848048126848947690608\
    4689807717996390642842928943376")
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0010.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0011.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0010.checked.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0011.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0010.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0011.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0010.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0011.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0010.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0011.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block329UpperMerge03Part0005
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge03Part0006



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0012.source ++
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0013.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "5257102892063 -50 27055681175552001;8\
    285975499775 -51 27055681171358208;-2440361341805 -51 27055681171357760;5162200490649 -51 \
    27055681171357697;62831056370349 -52 27055681169260552;15958686246845 -50 2705568116926054\
    5;-6131810986543 -51 27055680569475584;-9053873530525 -51 27055680569475136;5023436769275 \
    -50 27055680569475080;-11255594817915 -51 27055680569475073;14281078052329 -51 27055680565\
    281280;1822025906541 -49 27055680565280832;3806949096889 -51 27055680565280776;29298961921\
    59 -49 27055680565280769;-9999978284567 -51 27055680558989320;8057655089053 -51 2705568055\
    8989313;453630953577 -46 27055680556892224;2291826618301 -50 27055680556892161;99412803350\
    81 -50 27055680554795520;25553855469645 -51 27055680554795072;22122448783009 -50 270556805\
    54795009;-3796421129267 -49 27055678411509760;46895253983 -51 27055678411505672;-159896986\
    4431 -50 27055678411505665;12515198149295 -50 27055678409408576;2291826618301 -50 27055678\
    409408513;14281078052329 -51 27055678403149824;1822025906541 -49 27055678403121152;3806949\
    096889 -51 27055678403117064;2929896192159 -49 27055678403117057;28168536169937 -51 270556\
    78401052672;722296691495 -46 27055678401024000;5162200490649 -51 27055678401019968;2212244\
    8783009 -50 27055678401019905;62831056370349 -52 27055678398923264;15958686246845 -50 2705\
    5678398922816;36315531100789 -51 27039119645343745;26037286910223 -51 27039119643246593;16\
    37302601287 -48 27039119636955137;-326035980111 -50 27039119511126017;-106777783495 -47 27\
    039119509028872;25729517348479 -51 27039119509028865;8191398204393 -51 27039119506931720;-\
    12050452222525 -50 27039119506931713;2870786019049 -50 27039119504834561;1107707375957 -5\
    1 27039119502737416;27346661925189 -51 27039119502737409;12990923311345 -51 27039119500640\
    264;307824211229 -51 27039119500640257;-5327756424637 -51 27039119498543105;7372100214377 \
    -51 27039119376908289;16628374700391 -51 27039119368519681;-10613283977489 -51 27039119364\
    325384;9463641998341 -50 27039119364325377;-9729483687867 -50 27039119242690561;9753817952\
    301 -51 27039119234301953;4934050108379 -50 27039119232204864;-1358047522849 -47 270391192\
    32204801;4114087526523 -50 27039119230107649;3518920098147 -50 27039119108472833;117244338\
    5115 -49 27039119106375681;-504352352173 -50 27039119102181384;-3641557467429 -48 27039119\
    102181377;4737513309731 -50 27039119100084225;10536030032145 -51 27039119095889928;5784137\
    4863293 -51 27039119095889921;7372100214377 -51 27036987395407873;-9729483687867 -50 27036\
    987259093000;16628374700391 -51 27036986858536968;-10613283977489 -51 27036986856439872;36\
    315531100789 -51 27036986856439816;-6742847744423 -51 27036986856439809;4934050108379 -50 \
    27036986852245568;9753817952301 -51 27036986852245512;-1358047522849 -47 27036986852245505\
    \x3b-106777783495 -47 27036986850148416;-2658705095827 -50 27036986850148353;2603728691022\
    3 -51 27036986848051208;1107707375957 -51 27036986841759808;4207210023915 -50 270369868417\
    59745;1637302601287 -48 27036986839662600;25670131741105 -51 27036986724319240;29571652661\
    621 -51 27036986724319233;-326035980111 -50 27036986722222088;4114087526523 -50 2703698671\
    8027784;8191398204393 -51 27036986715931136;-12050452222525 -50 27036986715930632;22694851\
    607767 -51 27036986715930625;-504352352173 -50 27036986713833536;31046927540133 -51 270369\
    86713833480;-6324286516087 -50 27036986713833473;-1159816582301 -47 27036986711736321;2870\
    786019049 -50 27036986709639176;12990923311345 -51 27036986707542528;307824211229 -51 2703\
    6986707542024;8351483854065 -51 27036986707542017;10536030032145 -51 27036986705444928;189\
    32241877359 -51 27036986705444872;26691390434317 -50 27036986705444865;19424992326753 -51 \
    27036986703347713;-5327756424637 -51 27036986701250568;22533812465327 -51 2703588721269145\
    7;18005078067307 -51 27035887204302849;-1036589304779 -50 27035887200108545;-112354276539\
    7 -51 27035887195914241;7483199166047 -50 27035887191719937;10588670704855 -50 27034788233\
    740289;4683824626889 -48 27034787896098817;18321604164715 -51 27034787894001665;4830263732\
    6439 -51 27034787885613057;-2238261655555 -50 27034787701063681;23663139847923 -51 2703478\
    7694772225;14285788919857 -51 27034787692675073;-40886435791659 -51 27034787688480769;-571\
    8269644687 -51 27034787686383617;3453158824867 -48 27034787684286465;17307591105005 -51 27\
    034787680092168;129524411678263 -52 27034787680092161;84156674028331 -52 27034787677995009\
    \x3b10588670704855 -50 27025992140718081;4683824626889 -48 27025991803076609;1832160416471\
    5 -51 27025991800979457;48302637326439 -51 27025991792590849;-2238261655555 -50 2702599167\
    0956033;7898696861451 -51 27025991666761729;-12149994651137 -51 27025991664664577;-5680438\
    109 -49 27025991658373121;17307591105005 -51 27025991656276480;116102570855889 -52 2702599\
    1656275969;23663139847923 -51 27025991601750017;3193546029203 -50 27025991599652865;-14368\
    220570261 -50 27025991595458561;-5718269644687 -51 27025991593361409;6911998087843 -49 270\
    25991591264257;6710920411187 -51 27025991587069953;84156674028331 -52 27025991584972801;23\
    674675978157 -50 22519061493579777;37389175861735 -51 22519061489385984;-21344614277985 -5\
    1 22519061489385536;5006548729441 -50 22519061489385473;60850936395325 -51 225190614872883\
    28;82547753477091 -51 22519061487288321;28254984578425 -51 22519061155938816;-367002622312\
    1 -48 22519061155938368;54163220414647 -51 22519061155938312;-89091119374025 -51 225190611\
    55938305;2697278534797 -48 22519061151744512;90477666417721 -51 22519061151744064;-2475880\
    9241725 -51 22519061151744008;5541282636033 -47 22519061151744001;178471331127 -43 2251854\
    3813705729;698545931411 -46 22518543811608577;23433336926077 -50 22518543805317121;2121485\
    4922509 -51 22518543679488001;-14410951166257 -51 22518543677390856;73285450244607 -50 225\
    18543677390849;26387853791841 -51 22518543675293704;-136725473458885 -51 22518543675293697\
    \x3b14655512966873 -49 22518543673196545;36975078249241 -51 22518543671099400;444293173843\
    33 -50 22518543671099393;22477500919459 -51 22518543669002248;6697687051043 -50 2251854366\
    9002241;12342501170191 -49 22518543666905089"

theorem rowsMatch : ReplayPlan326337.merge 164
    (certificateNumeral% "679011989581978575337230501710076695840699221531344845196240148154831\
    265529074903915255125")
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0012.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0013.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0012.checked.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0013.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0012.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0013.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0012.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0013.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0012.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge02Part0013.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block329UpperMerge03Part0006
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource329UpperRows112Count001



open ReplayOrbitCoefficients.Generated.UpperBlock329

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock329.termSlice 112 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "37320600611877 -50 3828;-23815\
    10932321 -51 3829;-15482648839381 -49 3830;59813481444971 -51 3831"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "59813481444971 -51 18014463009488897;-238\
    1510932321 -51 18014463005295104;-15482648839381 -49 18014463005294593;37320600611877 -50 1801\
    4463003197448"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 112 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block329.matrixQ orbit (112 : Fin
    116)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block329.matrixQ orbit (112 : Fin 116)
    (ReplaySquareRows.Block329.matrixRow (112 : Fin 116)) 4503599627370496 true 112 4 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 112 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 112 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource329UpperRows112Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource329UpperRows113Count001



open ReplayOrbitCoefficients.Generated.UpperBlock329

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock329.termSlice 113 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "147217306814977 -52 3828;48930\
    692924289 -50 3831;-33765895544275 -50 3830"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "48930692924289 -50 18014463009488897;-337\
    65895544275 -50 18014463005294593;147217306814977 -52 18014463003197448"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 113 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block329.matrixQ orbit (113 : Fin
    116)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block329.matrixQ orbit (113 : Fin 116)
    (ReplaySquareRows.Block329.matrixRow (113 : Fin 116)) 4503599627370496 true 113 3 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 113 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 113 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource329UpperRows113Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0056



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows112Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows113Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "157674867293549 -51 18014463009488897;-23\
    81510932321 -51 18014463005295104;-64731193223037 -50 18014463005294593;296499709262485 -52 18\
    014463003197448"

theorem rowsMatch : ReplayPlan326337.merge 7 162
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows112Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows113Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource329UpperRows112Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows113Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows112Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows113Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource329UpperRows112Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows113Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows112Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows113Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0056
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource329UpperRows114Count001



open ReplayOrbitCoefficients.Generated.UpperBlock329

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock329.termSlice 114 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "176845171879841 -51 3832;11990\
    01957933 -48 3833"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1199001957933 -48 18014463005294656;17684\
    5171879841 -51 18014463003197441"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 114 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block329.matrixQ orbit (114 : Fin
    116)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block329.matrixQ orbit (114 : Fin 116)
    (ReplaySquareRows.Block329.matrixRow (114 : Fin 116)) 4503599627370496 true 114 2 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 114 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 114 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource329UpperRows114Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource329UpperRows115Count001



open ReplayOrbitCoefficients.Generated.UpperBlock329

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock329.termSlice 115 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "13354329957265 -47 3832"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "13354329957265 -47 18014463003197441"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 115 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block329.matrixQ orbit (115 : Fin
    116)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block329.matrixQ orbit (115 : Fin 116)
    (ReplaySquareRows.Block329.matrixRow (115 : Fin 116)) 4503599627370496 true 115 1 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 115 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 115 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource329UpperRows115Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0057



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows114Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows115Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1199001957933 -48 18014463005294656;39051\
    4451196081 -51 18014463003197441"

theorem rowsMatch : ReplayPlan326337.merge 3 8
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows114Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows115Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource329UpperRows114Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows115Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows114Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows115Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource329UpperRows114Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource329UpperRows115Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows114Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource329UpperRows115Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0057
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0028



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0056.source ++
    EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0057.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "157674867293549 -51 18014463009488897;-23\
    81510932321 -51 18014463005295104;1199001957933 -48 18014463005294656;-64731193223037 -50 1801\
    4463005294593;296499709262485 -52 18014463003197448;390514451196081 -51 18014463003197441"

theorem rowsMatch : ReplayPlan326337.merge 6 16
    EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0056.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0057.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0056.checked.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0057.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0056.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0057.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0056.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0057.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0056.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge00Part0057.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0028
end

section
namespace EN.Certificate.ReplayResidualRows.Block329UpperMerge04Part0003



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block329UpperMerge03Part0006.source ++
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0028.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "5257102892063 -50 27055681175552001;8\
    285975499775 -51 27055681171358208;-2440361341805 -51 27055681171357760;5162200490649 -51 \
    27055681171357697;62831056370349 -52 27055681169260552;15958686246845 -50 2705568116926054\
    5;-6131810986543 -51 27055680569475584;-9053873530525 -51 27055680569475136;5023436769275 \
    -50 27055680569475080;-11255594817915 -51 27055680569475073;14281078052329 -51 27055680565\
    281280;1822025906541 -49 27055680565280832;3806949096889 -51 27055680565280776;29298961921\
    59 -49 27055680565280769;-9999978284567 -51 27055680558989320;8057655089053 -51 2705568055\
    8989313;453630953577 -46 27055680556892224;2291826618301 -50 27055680556892161;99412803350\
    81 -50 27055680554795520;25553855469645 -51 27055680554795072;22122448783009 -50 270556805\
    54795009;-3796421129267 -49 27055678411509760;46895253983 -51 27055678411505672;-159896986\
    4431 -50 27055678411505665;12515198149295 -50 27055678409408576;2291826618301 -50 27055678\
    409408513;14281078052329 -51 27055678403149824;1822025906541 -49 27055678403121152;3806949\
    096889 -51 27055678403117064;2929896192159 -49 27055678403117057;28168536169937 -51 270556\
    78401052672;722296691495 -46 27055678401024000;5162200490649 -51 27055678401019968;2212244\
    8783009 -50 27055678401019905;62831056370349 -52 27055678398923264;15958686246845 -50 2705\
    5678398922816;36315531100789 -51 27039119645343745;26037286910223 -51 27039119643246593;16\
    37302601287 -48 27039119636955137;-326035980111 -50 27039119511126017;-106777783495 -47 27\
    039119509028872;25729517348479 -51 27039119509028865;8191398204393 -51 27039119506931720;-\
    12050452222525 -50 27039119506931713;2870786019049 -50 27039119504834561;1107707375957 -5\
    1 27039119502737416;27346661925189 -51 27039119502737409;12990923311345 -51 27039119500640\
    264;307824211229 -51 27039119500640257;-5327756424637 -51 27039119498543105;7372100214377 \
    -51 27039119376908289;16628374700391 -51 27039119368519681;-10613283977489 -51 27039119364\
    325384;9463641998341 -50 27039119364325377;-9729483687867 -50 27039119242690561;9753817952\
    301 -51 27039119234301953;4934050108379 -50 27039119232204864;-1358047522849 -47 270391192\
    32204801;4114087526523 -50 27039119230107649;3518920098147 -50 27039119108472833;117244338\
    5115 -49 27039119106375681;-504352352173 -50 27039119102181384;-3641557467429 -48 27039119\
    102181377;4737513309731 -50 27039119100084225;10536030032145 -51 27039119095889928;5784137\
    4863293 -51 27039119095889921;7372100214377 -51 27036987395407873;-9729483687867 -50 27036\
    987259093000;16628374700391 -51 27036986858536968;-10613283977489 -51 27036986856439872;36\
    315531100789 -51 27036986856439816;-6742847744423 -51 27036986856439809;4934050108379 -50 \
    27036986852245568;9753817952301 -51 27036986852245512;-1358047522849 -47 27036986852245505\
    \x3b-106777783495 -47 27036986850148416;-2658705095827 -50 27036986850148353;2603728691022\
    3 -51 27036986848051208;1107707375957 -51 27036986841759808;4207210023915 -50 270369868417\
    59745;1637302601287 -48 27036986839662600;25670131741105 -51 27036986724319240;29571652661\
    621 -51 27036986724319233;-326035980111 -50 27036986722222088;4114087526523 -50 2703698671\
    8027784;8191398204393 -51 27036986715931136;-12050452222525 -50 27036986715930632;22694851\
    607767 -51 27036986715930625;-504352352173 -50 27036986713833536;31046927540133 -51 270369\
    86713833480;-6324286516087 -50 27036986713833473;-1159816582301 -47 27036986711736321;2870\
    786019049 -50 27036986709639176;12990923311345 -51 27036986707542528;307824211229 -51 2703\
    6986707542024;8351483854065 -51 27036986707542017;10536030032145 -51 27036986705444928;189\
    32241877359 -51 27036986705444872;26691390434317 -50 27036986705444865;19424992326753 -51 \
    27036986703347713;-5327756424637 -51 27036986701250568;22533812465327 -51 2703588721269145\
    7;18005078067307 -51 27035887204302849;-1036589304779 -50 27035887200108545;-112354276539\
    7 -51 27035887195914241;7483199166047 -50 27035887191719937;10588670704855 -50 27034788233\
    740289;4683824626889 -48 27034787896098817;18321604164715 -51 27034787894001665;4830263732\
    6439 -51 27034787885613057;-2238261655555 -50 27034787701063681;23663139847923 -51 2703478\
    7694772225;14285788919857 -51 27034787692675073;-40886435791659 -51 27034787688480769;-571\
    8269644687 -51 27034787686383617;3453158824867 -48 27034787684286465;17307591105005 -51 27\
    034787680092168;129524411678263 -52 27034787680092161;84156674028331 -52 27034787677995009\
    \x3b10588670704855 -50 27025992140718081;4683824626889 -48 27025991803076609;1832160416471\
    5 -51 27025991800979457;48302637326439 -51 27025991792590849;-2238261655555 -50 2702599167\
    0956033;7898696861451 -51 27025991666761729;-12149994651137 -51 27025991664664577;-5680438\
    109 -49 27025991658373121;17307591105005 -51 27025991656276480;116102570855889 -52 2702599\
    1656275969;23663139847923 -51 27025991601750017;3193546029203 -50 27025991599652865;-14368\
    220570261 -50 27025991595458561;-5718269644687 -51 27025991593361409;6911998087843 -49 270\
    25991591264257;6710920411187 -51 27025991587069953;84156674028331 -52 27025991584972801;23\
    674675978157 -50 22519061493579777;37389175861735 -51 22519061489385984;-21344614277985 -5\
    1 22519061489385536;5006548729441 -50 22519061489385473;60850936395325 -51 225190614872883\
    28;82547753477091 -51 22519061487288321;28254984578425 -51 22519061155938816;-367002622312\
    1 -48 22519061155938368;54163220414647 -51 22519061155938312;-89091119374025 -51 225190611\
    55938305;2697278534797 -48 22519061151744512;90477666417721 -51 22519061151744064;-2475880\
    9241725 -51 22519061151744008;5541282636033 -47 22519061151744001;178471331127 -43 2251854\
    3813705729;698545931411 -46 22518543811608577;23433336926077 -50 22518543805317121;2121485\
    4922509 -51 22518543679488001;-14410951166257 -51 22518543677390856;73285450244607 -50 225\
    18543677390849;26387853791841 -51 22518543675293704;-136725473458885 -51 22518543675293697\
    \x3b14655512966873 -49 22518543673196545;36975078249241 -51 22518543671099400;444293173843\
    33 -50 22518543671099393;22477500919459 -51 22518543669002248;6697687051043 -50 2251854366\
    9002241;12342501170191 -49 22518543666905089;157674867293549 -51 18014463009488897;-238151\
    0932321 -51 18014463005295104;1199001957933 -48 18014463005294656;-64731193223037 -50 1801\
    4463005294593;296499709262485 -52 18014463003197448;390514451196081 -51 18014463003197441"

theorem rowsMatch : ReplayPlan326337.merge 170 0
    EN.Certificate.ReplayResidualRows.Block329UpperMerge03Part0006.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0028.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge03Part0006.checked.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0028.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block329UpperMerge03Part0006.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0028.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block329UpperMerge03Part0006.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0028.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block329UpperMerge03Part0006.rows
      EN.Certificate.ReplayResidualRows.Block329UpperMerge01Part0028.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block329UpperMerge04Part0003
end
end
end
