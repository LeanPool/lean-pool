/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Coefficients.Block344UpperMerge01Part0062.FirstHalf

public import LeanPool.ErdosNesetril.Replay.ReplayPlan338345
public import LeanPool.ErdosNesetril.Replay.RunCollect
import LeanPool.ErdosNesetril.Replay.RankedCollect
public import LeanPool.ErdosNesetril.Replay.StreamRow
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock344
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.ZipColumns

/-! Check one source partition of this rational coefficient computation. -/

@[expose] public section
section
section
section
section
end
end
end

/- ENReplay.Coefficients.Block344UpperMerge02Part0037 -/
section
section
namespace EN.Certificate.ReplayResidualRows.BlockSource344UpperRows296Count001



open ReplayOrbitCoefficients.Generated.UpperBlock344

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock344.termSlice 296 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "6871026547321 -50 24837;-33318\
    07920801 -50 24838;3597933960207 -51 24842;-812770241875 -50 24844;-12320556836787 -51 24843;7\
    686539962351 -51 24845"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "3597933960207 -51 465567186;687102654732\
    1 -50 465567182;7686539962351 -51 465566894;-812770241875 -50 465566833;-12320556836787 -51 46\
    5566830;-3331807920801 -50 465566766;3597933960207 -51 465566162;6871026547321 -50 465566158;7\
    686539962351 -51 465565870;-812770241875 -50 465565809;-12320556836787 -51 465565806;-33318079\
    20801 -50 465565742"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 296 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block344.matrixQ orbit (296 : Fin
    302)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (296 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (296 : Fin 302)) 4503599627370496 true 296 6 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 296 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 296 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource344UpperRows296Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource344UpperRows297Count001



open ReplayOrbitCoefficients.Generated.UpperBlock344

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock344.termSlice 297 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "890048782123 -47 24846;-781839\
    5725463 -50 24850;-1071329054403 -51 24852;3978885444939 -50 24851;-8470143248759 -51 24853"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-7818395725463 -50 465566770;-84701432487\
    59 -51 465566762;-1071329054403 -51 465566761;3978885444939 -50 465566760;890048782123 -47 465\
    566758;-7818395725463 -50 465565746;-8470143248759 -51 465565738;-1071329054403 -51 465565737;\
    3978885444939 -50 465565736;890048782123 -47 465565734"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 297 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block344.matrixQ orbit (297 : Fin
    302)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (297 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (297 : Fin 302)) 4503599627370496 true 297 5 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 297 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 297 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource344UpperRows297Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block344UpperMerge00Part0148



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource344UpperRows296Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource344UpperRows297Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "3597933960207 -51 465567186;687102654732\
    1 -50 465567182;7686539962351 -51 465566894;-812770241875 -50 465566833;-12320556836787 -51 46\
    5566830;-7818395725463 -50 465566770;-3331807920801 -50 465566766;-8470143248759 -51 465566762;\
    -1071329054403 -51 465566761;3978885444939 -50 465566760;890048782123 -47 465566758;359793396\
    0207 -51 465566162;6871026547321 -50 465566158;7686539962351 -51 465565870;-812770241875 -50 4\
    65565809;-12320556836787 -51 465565806;-7818395725463 -50 465565746;-3331807920801 -50 4655657\
    42;-8470143248759 -51 465565738;-1071329054403 -51 465565737;3978885444939 -50 465565736;89004\
    8782123 -47 465565734"

theorem rowsMatch : ReplayPlan338345.merge 22 4296360960
    EN.Certificate.ReplayResidualRows.BlockSource344UpperRows296Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource344UpperRows297Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource344UpperRows296Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource344UpperRows297Count001.checked).trans
    (ReplayPlan338345.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource344UpperRows296Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource344UpperRows297Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource344UpperRows296Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource344UpperRows297Count001.keysMatch).trans
    (ReplayPlan338345.keys
      EN.Certificate.ReplayResidualRows.BlockSource344UpperRows296Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource344UpperRows297Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block344UpperMerge00Part0148
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource344UpperRows298Count001



open ReplayOrbitCoefficients.Generated.UpperBlock344

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock344.termSlice 298 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "38429471358929 -52 24854;68463\
    8457925 -51 24855;-4103511857403 -49 24855;24623338101 -48 24856"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "24623338101 -48 24856;-157294\
    08971687 -51 24855;38429471358929 -52 24854"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "38429471358929 -52 465567314;24623338101 \
    -48 465566898;-15729408971687 -51 465566834;38429471358929 -52 465566290;24623338101 -48 46556\
    5874;-15729408971687 -51 465565810"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 298 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block344.matrixQ orbit (298 : Fin
    302)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (298 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (298 : Fin 302)) 4503599627370496 true 298 4 (by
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

end EN.Certificate.ReplayResidualRows.BlockSource344UpperRows298Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource344UpperRows299Count001



open ReplayOrbitCoefficients.Generated.UpperBlock344

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock344.termSlice 299 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "11007194110475 -51 24857;87490\
    03762163 -51 24858;-4931593441943 -51 24859"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-4931593441943 -51 465566826;874900376216\
    3 -51 465566825;11007194110475 -51 465566824;-4931593441943 -51 465565802;8749003762163 -51 46\
    5565801;11007194110475 -51 465565800"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 299 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block344.matrixQ orbit (299 : Fin
    302)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (299 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (299 : Fin 302)) 4503599627370496 true 299 3 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 299 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 299 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource344UpperRows299Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block344UpperMerge00Part0149



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource344UpperRows298Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource344UpperRows299Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "38429471358929 -52 465567314;24623338101 \
    -48 465566898;-15729408971687 -51 465566834;-4931593441943 -51 465566826;8749003762163 -51 465\
    566825;11007194110475 -51 465566824;38429471358929 -52 465566290;24623338101 -48 465565874;-15\
    729408971687 -51 465565810;-4931593441943 -51 465565802;8749003762163 -51 465565801;1100719411\
    0475 -51 465565800"

theorem rowsMatch : ReplayPlan338345.merge 12 1344
    EN.Certificate.ReplayResidualRows.BlockSource344UpperRows298Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource344UpperRows299Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource344UpperRows298Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource344UpperRows299Count001.checked).trans
    (ReplayPlan338345.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource344UpperRows298Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource344UpperRows299Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource344UpperRows298Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource344UpperRows299Count001.keysMatch).trans
    (ReplayPlan338345.keys
      EN.Certificate.ReplayResidualRows.BlockSource344UpperRows298Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource344UpperRows299Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block344UpperMerge00Part0149
end

section
namespace EN.Certificate.ReplayResidualRows.Block344UpperMerge01Part0074



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block344UpperMerge00Part0148.source ++
    EN.Certificate.ReplayResidualRows.Block344UpperMerge00Part0149.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "38429471358929 -52 465567314;359793396020\
    7 -51 465567186;6871026547321 -50 465567182;24623338101 -48 465566898;7686539962351 -51 465566\
    894;-15729408971687 -51 465566834;-812770241875 -50 465566833;-12320556836787 -51 465566830;-4\
    931593441943 -51 465566826;8749003762163 -51 465566825;11007194110475 -51 465566824;-781839572\
    5463 -50 465566770;-3331807920801 -50 465566766;-8470143248759 -51 465566762;-1071329054403 -5\
    1 465566761;3978885444939 -50 465566760;890048782123 -47 465566758;38429471358929 -52 46556629\
    0;3597933960207 -51 465566162;6871026547321 -50 465566158;24623338101 -48 465565874;7686539962\
    351 -51 465565870;-15729408971687 -51 465565810;-812770241875 -50 465565809;-12320556836787 -5\
    1 465565806;-4931593441943 -51 465565802;8749003762163 -51 465565801;11007194110475 -51 465565\
    800;-7818395725463 -50 465565746;-3331807920801 -50 465565742;-8470143248759 -51 465565738;-10\
    71329054403 -51 465565737;3978885444939 -50 465565736;890048782123 -47 465565734"

theorem rowsMatch : ReplayPlan338345.merge 34 23662606922613825
    EN.Certificate.ReplayResidualRows.Block344UpperMerge00Part0148.rows
      EN.Certificate.ReplayResidualRows.Block344UpperMerge00Part0149.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block344UpperMerge00Part0148.checked.append
    EN.Certificate.ReplayResidualRows.Block344UpperMerge00Part0149.checked).trans
    (ReplayPlan338345.coefficients
      EN.Certificate.ReplayResidualRows.Block344UpperMerge00Part0148.rows
      EN.Certificate.ReplayResidualRows.Block344UpperMerge00Part0149.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block344UpperMerge00Part0148.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block344UpperMerge00Part0149.keysMatch).trans
    (ReplayPlan338345.keys EN.Certificate.ReplayResidualRows.Block344UpperMerge00Part0148.rows
      EN.Certificate.ReplayResidualRows.Block344UpperMerge00Part0149.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block344UpperMerge01Part0074
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource344UpperRows300Count001



open ReplayOrbitCoefficients.Generated.UpperBlock344

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock344.termSlice 300 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "27246016688225 -52 24857;-1569\
    629819875 -50 24859"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1569629819875 -50 465566826;272460166882\
    25 -52 465566824;-1569629819875 -50 465565802;27246016688225 -52 465565800"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 300 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block344.matrixQ orbit (300 : Fin
    302)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (300 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (300 : Fin 302)) 4503599627370496 true 300 2 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 300 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 300 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource344UpperRows300Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource344UpperRows301Count001



open ReplayOrbitCoefficients.Generated.UpperBlock344

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock344.termSlice 301 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "22553799132063 -52 24860"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "22553799132063 -52 465566890;225537991320\
    63 -52 465565866"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 301 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block344.matrixQ orbit (301 : Fin
    302)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (301 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (301 : Fin 302)) 4503599627370496 true 301 1 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 301 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 301 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource344UpperRows301Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block344UpperMerge00Part0150



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource344UpperRows300Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource344UpperRows301Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "22553799132063 -52 465566890;-15696298198\
    75 -50 465566826;27246016688225 -52 465566824;22553799132063 -52 465565866;-1569629819875 -50 \
    465565802;27246016688225 -52 465565800"

theorem rowsMatch : ReplayPlan338345.merge 6 65
    EN.Certificate.ReplayResidualRows.BlockSource344UpperRows300Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource344UpperRows301Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource344UpperRows300Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource344UpperRows301Count001.checked).trans
    (ReplayPlan338345.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource344UpperRows300Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource344UpperRows301Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource344UpperRows300Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource344UpperRows301Count001.keysMatch).trans
    (ReplayPlan338345.keys
      EN.Certificate.ReplayResidualRows.BlockSource344UpperRows300Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource344UpperRows301Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block344UpperMerge00Part0150
end

section
namespace EN.Certificate.ReplayResidualRows.Block344UpperMerge02Part0037



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block344UpperMerge01Part0074.source ++
    EN.Certificate.ReplayResidualRows.Block344UpperMerge00Part0150.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "38429471358929 -52 465567314;359793396020\
    7 -51 465567186;6871026547321 -50 465567182;24623338101 -48 465566898;7686539962351 -51 465566\
    894;22553799132063 -52 465566890;-15729408971687 -51 465566834;-812770241875 -50 465566833;-12\
    320556836787 -51 465566830;-8070853081693 -51 465566826;8749003762163 -51 465566825;4926040490\
    9175 -52 465566824;-7818395725463 -50 465566770;-3331807920801 -50 465566766;-8470143248759 -5\
    1 465566762;-1071329054403 -51 465566761;3978885444939 -50 465566760;890048782123 -47 46556675\
    8;38429471358929 -52 465566290;3597933960207 -51 465566162;6871026547321 -50 465566158;2462333\
    8101 -48 465565874;7686539962351 -51 465565870;22553799132063 -52 465565866;-15729408971687 -5\
    1 465565810;-812770241875 -50 465565809;-12320556836787 -51 465565806;-8070853081693 -51 46556\
    5802;8749003762163 -51 465565801;49260404909175 -52 465565800;-7818395725463 -50 465565746;-33\
    31807920801 -50 465565742;-8470143248759 -51 465565738;-1071329054403 -51 465565737;3978885444\
    939 -50 465565736;890048782123 -47 465565734"

theorem rowsMatch : ReplayPlan338345.merge 40 612559918075479040
    EN.Certificate.ReplayResidualRows.Block344UpperMerge01Part0074.rows
      EN.Certificate.ReplayResidualRows.Block344UpperMerge00Part0150.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block344UpperMerge01Part0074.checked.append
    EN.Certificate.ReplayResidualRows.Block344UpperMerge00Part0150.checked).trans
    (ReplayPlan338345.coefficients
      EN.Certificate.ReplayResidualRows.Block344UpperMerge01Part0074.rows
      EN.Certificate.ReplayResidualRows.Block344UpperMerge00Part0150.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block344UpperMerge01Part0074.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block344UpperMerge00Part0150.keysMatch).trans
    (ReplayPlan338345.keys EN.Certificate.ReplayResidualRows.Block344UpperMerge01Part0074.rows
      EN.Certificate.ReplayResidualRows.Block344UpperMerge00Part0150.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block344UpperMerge02Part0037
end
end
end

/- ENReplay.Coefficients.BlockSource344UpperRows006Count001 -/
section
/- ENReplay.Coefficients.BlockSource344UpperRows006Count001 -/
section
section
namespace EN.Certificate.ReplayResidualRows.BlockSource344UpperRows006Count001



open ReplayOrbitCoefficients.Generated.UpperBlock344

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock344.termSlice 6 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "8584402326163 -51 922;10797119424\
    21 -48 923;636363669995 -47 924;10763093316383 -50 925;191587325569 -47 926;-2127609227515 -5\
    0 927;-4246413579909 -51 928;-98280737573 -46 929;2586398913169 -50 930;-1153593169369 -51 931;\
    59313502531 -48 932;1189169925681 -50 933;-5279415366431 -49 934;46719744853 -44 935;89058715\
    87345 -51 936;3247492923803 -49 937;4036763950811 -49 938;1817650710681 -51 939;-198059515460\
    9 -48 940;3523613157831 -49 941;6271090461951 -50 942;604951789657 -49 943;5219658699285 -51 9\
    44;17180094140161 -51 945;1865960045295 -50 946;-5681987509343 -51 947;-4906085659611 -51 948;\
    -3663379676677 -51 949;-8731436263969 -51 950;-4059189919273 -51 951;-2827981147349 -49 952;22\
    36850693233 -50 953;6734397216427 -51 954;-16868826582575 -51 955;7325135926081 -51 956;155898\
    0527017 -51 957;146263095381 -46 958;33873385983469 -51 959;-317396072401 -51 960;-63961642093\
    47 -51 961;1027302739757 -51 962;2034094630345 -49 963;-5818599740821 -51 964;238121107009 -4\
    9 965;-502933053583 -47 966;-1112761659159 -51 967;-10583965402829 -51 968;2253522610537 -51 9\
    69;1420999122265 -50 970;-5414258375649 -51 971;-2504708866171 -50 972;20520957912377 -51 973;\
    -282305945571 -50 974;-21422900959787 -51 975;-9215233164135 -50 976;-2115289609467 -50 977;19\
    26579749639 -51 978;-3170864242215 -51 979;1133317161911 -50 980;-658811477801 -50 981;2477941\
    550141 -51 982;-8111807650509 -51 983;-161130902071 -50 984;-56689019215 -45 985"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (6 : Fin 302) 6 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (6 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (6 : Fin 302)) 4503599627370496 true 6 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "9186241134409 -51 986;-5983838994\
    93 -47 987;1783630179217 -51 988;-1350078385457 -50 989;1321218822019 -48 990;-37101345339 -4\
    5 991;1504198595947 -50 992;-10527045765867 -50 993;3192508573301 -50 994;-248967915025 -46 99\
    5;9170026523155 -50 996;6123088248215 -51 997;92330467353 -51 998;-10662865208605 -50 999;-449\
    2336972399 -50 1000;5698301233971 -51 1001;-416808520935 -51 1002;10523601950169 -51 1003;-117\
    41787744865 -51 1004;158402692751 -50 1005;13490461811303 -51 1006;1496613260085 -51 1007;-634\
    058151185 -49 1008;478126598777 -50 1009;6707910978547 -51 1010;5821580501915 -51 1011;-605372\
    4695519 -51 1012;5952867595461 -51 1013;-2898513789093 -49 1014;7398965282821 -51 1015;7919095\
    332667 -51 1016;-2750992291731 -51 1017;-3569444718215 -50 1018;-815336386355 -49 1019;-133101\
    20962349 -51 1020;-13310749952165 -50 1021;-2131198665183 -48 1022;412761804677 -48 1023;-8255\
    13454453 -50 1024;4335884146119 -51 1025;-3502119500905 -51 1026;18890689625 -47 1027;41742773\
    48137 -51 1028;1464029430025 -50 1029;145951136283 -47 1030;5583676929975 -51 1031;-1061921309\
    257 -48 1032;2366896382701 -51 1033;-143892625035 -47 1034;3649193742217 -51 1035;-19314475442\
    19 -50 1036;-2423038258241 -49 1037;-12899203219963 -51 1038;-1325050756161 -48 1039;263592320\
    2979 -51 1040;8305818781685 -50 1041;3618574846363 -51 1042;1048712469001 -48 1043;19545820977\
    37 -51 1044;7096928941451 -51 1045;-365518995077 -49 1046;6654849516975 -51 1047;402751677667\
    3 -50 1048;5621190358165 -51 1049"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (6 : Fin 302) 70 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (6 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (6 : Fin 302)) 4503599627370496 true 70 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "1031875837893 -49 1050;6536056059\
    791 -51 1051;-5171895033923 -51 1052;3276818242569 -51 1053;-4084439307941 -50 1054;2358111125\
    325 -51 1055;-112675343453 -50 1056;-1480303887271 -50 1057;6709219130683 -51 1058;56291622338\
    91 -51 1059;-316608575123 -51 1060;1493505041811 -51 1061;4297640251273 -51 1062;-794240222630\
    5 -51 1063;-1157372439003 -50 1064;-4014445300631 -50 1065;6907694095013 -51 1066;-35005451825\
    17 -49 1067;2455083761905 -50 1068;-1033205265161 -51 1069;14485634808755 -51 1070;46249300113\
    53 -49 1071;527523085993 -49 1072;-7744757787 -49 1073;-47294448127 -46 1074;700511888879 -50 \
    1075;5373388185905 -50 1076;1682187101241 -48 1077;-17606385027961 -51 1078;-1625777066271 -4\
    7 1079;13305593558307 -51 1080;-951075998781 -51 1081;9254564748171 -51 1082;2630466759623 -5\
    1 1083;8552968518791 -51 1084;2425929783759 -51 1085;8487321842293 -51 1086;3419910673559 -51 \
    1087;425845142375 -49 1088;9327101024253 -51 1089;4503719722913 -51 1090;5871459464063 -50 109\
    1;-2765134270419 -49 1092;-3481669368753 -51 1093;783915811689 -49 1094;-4514729991969 -50 109\
    5;-292826933557 -51 1096;10961006012741 -51 1097;-3170766195559 -51 1098;113295276991 -45 1099;\
    -2362545827047 -51 1100;7517878086245 -51 1101;-14768012963609 -51 1102;-2651173357381 -50 11\
    03;3073271070111 -49 1104;-13147103888667 -51 1105;9099525651755 -51 1106;16235694847217 -51 1\
    107;-1506903934755 -49 1108;1406734972979 -51 1109;1242243318549 -51 1110;-18724149083795 -51 \
    1111;-3718664903149 -49 1112;-11238476426775 -50 1113"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (6 : Fin 302) 134 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (6 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (6 : Fin 302)) 4503599627370496 true 134 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-1935586185885 -50 1114;-19387847\
    69561 -50 1115;1468704892017 -50 1116;-1651842349957 -49 1117;-5294774953097 -50 1118;-6525924\
    159677 -50 1119;-1985436832567 -49 1120;-83450521031 -50 1121;-14843001773769 -51 1122;2881816\
    87475 -50 1123;849902137343 -49 1124;-157872698963 -47 1125;-1936160122125 -51 1126;-143592708\
    5567 -50 1127;1786601441993 -48 1128;-732051434437 -48 1129;-44764317949 -48 1130;-6182782740\
    7 -50 1131;512176998085 -50 1132;3028898085425 -50 1133;-10600132869023 -51 1134;-51564631001\
    9 -50 1135;-2227433186375 -51 1136;-2061948325183 -50 1137;10122291947835 -51 1138;96010448314\
    7 -48 1139;2067037360167 -49 1140;-938357210843 -51 1141;-1453856212593 -49 1142;1222526299692\
    3 -51 1143;6576488336969 -51 1144;846561565389 -47 1145;-808571335803 -51 1146;-1112450345616\
    9 -50 1147;6303934744455 -50 1148;-5221076979459 -50 1149;-3691792146223 -51 1150;30358097197\
    9 -50 1151;-1260644464505 -51 1152;3223278891369 -50 1153;1332201093923 -50 1154;366289577405\
    3 -51 1155;514060941595 -49 1156;-1523615785185 -50 1157;-6076100974471 -50 1158;207758320139 \
    -51 1159;15302185491387 -51 1160;-1450811763115 -48 1161;2263557295691 -50 1162;-538952869833\
    1 -51 1163;-5653446774169 -50 1164;-19511466659557 -51 1165;1184080816785 -48 1166;-3615555570\
    983 -50 1167;-1854750245423 -51 1168;-1259267924797 -50 1169;-65761106929 -45 1170;-7944024643\
    55 -50 1171;-219763761033 -48 1172;-778710211223 -50 1173;225898090715 -48 1174;-559061494757 \
    -48 1175;1631397878719 -51 1176;2879009670413 -51 1177"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (6 : Fin 302) 198 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (6 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (6 : Fin 302)) 4503599627370496 true 198 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "8431812316821 -51 1178;-131366084\
    06241 -51 1179;3371208575657 -51 1180;-2374422338703 -50 1181;454005886931 -50 1182;1167408697\
    8567 -51 1183;6569952809123 -51 1184;5177654974417 -51 1185;-4612026837105 -50 1186;1922295284\
    65 -46 1187;2162709622033 -51 1188;-798741778315 -50 1189;2492717828493 -51 1190;-14140582637\
    3 -48 1191;-5071809826383 -51 1192;-8334589822641 -51 1193;1269812285537 -51 1194;-19619281305\
    37 -50 1195;-644538606965 -47 1196;2323164657893 -51 1197;-732594778103 -47 1198;-55491313286\
    7 -48 1199;297311557737 -48 1200;-9865169534083 -51 1201;-364636702437 -47 1202;330532242543 -\
    50 1203;-6120647090599 -51 1204;-8446338790049 -51 1205;6787364346095 -51 1206;-589289503871 -\
    51 1207;-2878472440693 -51 1208;-3241354496491 -50 1209;5523461338329 -50 1210;5472117632353 -\
    50 1211;190799730013 -51 1212;-1519172193677 -51 1213;-2919397913295 -51 1214;375240378943 -5\
    1 1215;78356209269 -49 1216;787588118287 -51 1217"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (6 : Fin 302) 262 40 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (6 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (6 : Fin 302)) 4503599627370496 true 262 40 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-2919397913295 -51 27036851701285376;-324\
    1354496491 -50 27036851692900352;190799730013 -51 27036851692896768;-2878472440693 -51 2703685\
    1690803200;5472117632353 -50 27036851690799616;-589289503871 -51 27036851686605312;78758811828\
    7 -51 27036851619496448;375240378943 -51 27036851485282304;78356209269 -49 27036851485278720;5\
    523461338329 -50 27036851351064576;-1519172193677 -51 27036851351060992;-5071809826383 -51 270\
    36847205023744;-554913132867 -48 27036847204991040;-8334589822641 -51 27036847202926592;330532\
    242543 -50 27036847202893888;-141405826373 -48 27036847198732288;-732594778103 -47 27036847198\
    699584;-1961928130537 -50 27036847196635136;-6120647090599 -51 27036847196602432;-64453860696\
    5 -47 27036847194537984;6787364346095 -51 27036847194505280;1269812285537 -51 2703684719031500\
    8;-8446338790049 -51 27036847190310976;2162709622033 -51 27036847188246528;297311557737 -48 27\
    036847188213824;-798741778315 -50 27036847186149376;-9865169534083 -51 27036847186116672;19222\
    9528465 -46 27036847184052224;2323164657893 -51 27036847184019520;2492717828493 -51 2703684704\
    9834496;-364636702437 -47 27036847049801792;11674086978567 -51 27036845055410177;-461202683710\
    5 -50 27036845047021632;6569952809123 -51 27036845042831360;5177654974417 -51 2703684504282732\
    8;-13136608406241 -51 27036845040762880;-2374422338703 -50 27036845040730176;3371208575657 -5\
    1 27036845038665728;454005886931 -50 27036845038632968;8431812316821 -51 27036845036535872;-93\
    8357210843 -51 27034512823189504;2879009670413 -51 27034512823157248;-2061948325183 -50 270345\
    12818995200;-65761106929 -45 27034512818962944;10122291947835 -51 27034512816898048;-794402464\
    355 -50 27034512816865792;960104483147 -48 27034512814800896;-559061494757 -48 270345128147686\
    40;2067037360167 -49 27034512810606592;1631397878719 -51 27034512810574336;-2227433186375 -51 \
    27034512808509440;-1259267924797 -50 27034512808477184;3028898085425 -50 27034512806412288;-21\
    9763761033 -48 27034512806380032;-10600132869023 -51 27034512804315136;-778710211223 -50 27034\
    512804282880;-515646310019 -50 27034512802217984;225898090715 -48 27034512802185280;5121769980\
    85 -50 27034512800120832;-1854750245423 -51 27034512800088576;-4014445300631 -50 2703450631360\
    1024;6907694095013 -51 27034506307338240;-3500545182517 -49 27034506307309568;-316608575123 -5\
    1 27034506296852480;-7942402226305 -51 27034506296823808;5629162233891 -51 27034506294755328;4\
    297640251273 -51 27034506294726656;1493505041811 -51 27034506290561024;-1157372439003 -50 2703\
    4506290532352;6709219130683 -51 27034506288435200;-61827827407 -50 27034504233254912;-60761009\
    74471 -50 27034504233222656;-1435927085567 -50 27034504229060608;-1260644464505 -51 2703450422\
    9028352;1786601441993 -48 27034504226963456;3223278891369 -50 27034504226931200;-732051434437 \
    -48 27034504224866304;514060941595 -49 27034504224834048;-44764317949 -48 27034504220672000;-1\
    523615785185 -50 27034504220639744;-1936160122125 -51 27034504218546176;303580971979 -50 27034\
    504218542592;849902137343 -49 27034504216477696;1332201093923 -50 27034504216445440;-157872698\
    963 -47 27034504214380544;3662895774053 -51 27034504214348288;288181687475 -50 270345042101862\
    40;-3691792146223 -51 27034504210153984;-13147103888667 -51 27034375384203776;3073271070111 -4\
    9 27034375375815168;-3170766195559 -51 27034375367458816;7517878086245 -51 27034375367426560;4\
    888351900377 -51 27034375363264512;-20070359678371 -51 27034375363232256;10961006012741 -51 27\
    034375361135104;4027516776673 -50 27034373169643520;-112675343453 -50 27034373169614848;519277\
    3536667 -51 27034373163352064;-602496649217 -51 27034373163323392;7096928941451 -51 2703437316\
    1254912;6536056059791 -51 27034373161226240;1954582097737 -51 27034373154963456;1031875837893 \
    -49 27034373154934784;3618574846363 -51 27034373152866304;3276818242569 -51 27034373152837632;\
    12500668657689 -50 27034373148672000;-13340773649805 -51 27034373148643328;2635923202979 -51 2\
    7034373144477696;5621190358165 -51 27034373144449024;-12899203219963 -51 27034355985580032;-13\
    25050756161 -48 27034355985551360;-2423038258241 -49 27034355983450176;-143892625035 -47 27034\
    355972997120;-1931447544219 -50 27034355972968448;2366896382701 -51 27034355968802816;36491937\
    42217 -51 27034355968774144;-1061921309257 -48 27034355964579840;-14843001773769 -51 270259229\
    51512064;-3615555570983 -50 27025922951479360;-6525924159677 -50 27025922949414912;-1450811763\
    115 -48 27025922949382208;-1985436832567 -49 27025922947317760;-19511466659557 -51 27025922947\
    285056;-83450521031 -50 27025922945220608;1184080816785 -48 27025922945187904;-5294774953097 -\
    50 27025922943123456;15302185491387 -51 27025922943090752;-1938784769561 -50 27025922938929152;\
    2263557295691 -50 27025922938896448;-1651842349957 -49 27025922936832000;-5653446774169 -50 2\
    7025922936799240;-1935586185885 -50 27025922934734848;207758320139 -51 27025922934702144;14687\
    04892017 -50 27025922867625984;-5389528698331 -51 27025922867593280;1504198595947 -50 27025714\
    511380480;145951136283 -47 27025714511351808;-10527045765867 -50 27025714509283328;55836769299\
    75 -51 27025714509254656;1321218822019 -48 27025714507186176;4335884146119 -51 270257145071575\
    04;-37101345339 -45 27025714502991872;-3502119500905 -51 27025714502963200;-1350078385457 -50 \
    27025714500894720;-825513454453 -50 27025714500866048;-598383899493 -47 27025714498797568;4174\
    277348137 -51 27025714498768896;9186241134409 -51 27025714496700416;18890689625 -47 2702571449\
    6671744;1783630179217 -51 27025714494603264;1464029430025 -50 27025714494574592;-56689019215 -\
    45 27025714490408960;412761804677 -48 27025714490380288;-11238476426775 -50 27025712766521344;\
    -5221076979459 -50 27025712766517312;1242243318549 -51 27025712764420608;6576488336969 -51 270\
    25712764420160;16235694847217 -51 27025712762327040;846561565389 -47 27025712762323008;9099525\
    651755 -51 27025712758132736;-1453856212593 -49 27025712758128704;-1506903934755 -49 270257126\
    91023872;-808571335803 -51 27025712691019840;-18724149083795 -51 27025712563094016;-1112450345\
    6169 -50 27025712563093568;-3718664903149 -49 27025712556806144;6303934744455 -50 270257125568\
    02112;1406734972979 -51 27025712489697280;12225262996923 -51 27025712489693248;3419910673559 -\
    51 27025645926121472;-4514729991969 -50 27025645926088768;2425929783759 -51 27025645924024320;\
    4503719722913 -51 27025645923991616;425845142375 -49 27025645921927168;-292826933557 -51 27025\
    645921894464;8487321842293 -51 27025645917732864;5871459464063 -50 27025645917700160;855296851\
    8791 -51 27025645913538560;783915811689 -49 27025645913505856;9254564748171 -51 27025645911441\
    408;-2765134270419 -49 27025645911408704;-951075998781 -51 27025645909344256;9327101024253 -5\
    1 27025645909311552;2630466759623 -51 27025645775126528;-3481669368753 -51 27025645775093824;-\
    2898513789093 -49 27025641496936448;-161130902071 -50 27025641496907776;5952867595461 -51 2702\
    5641494839296;-8111807650509 -51 27025641494810624;-6053724695519 -51 27025641492742144;-31708\
    64242215 -51 27025641492713472;5821580501915 -51 27025641488547840;1926579749639 -51 270256414\
    88519168;478126598777 -50 27025641484353536;-658811477801 -50 27025641484324864;6707910978547 \
    -51 27025641482256384;2477941550141 -51 27025641482227712;-634058151185 -49 27025641478062080;\
    1133317161911 -50 27025641478029824;1496613260085 -51 27025641475964928;-2115289609467 -50 270\
    25641475936256;-1625777066271 -47 27025354136748096;4624930011353 -49 27025354130460672;700511\
    888879 -50 27025354130456640;-1033205265161 -51 27025354128359488;13305593558307 -51 270253539\
    94141760;-7744757787 -49 27025353725710336;1682187101241 -48 27025353725706304;-282305945571 -\
    50 27023655139573760;-2750992291731 -51 27023655139541504;-39853367288057 -51 2702365513537945\
    6;-21835544612897 -50 27023655135347200;20520957912377 -51 27023655131185152;7919095332667 -5\
    1 27023655131152896;-541854871953 -49 27023655126990848;-20449010398779 -51 27023655126958592;\
    -5414258375649 -51 27023655124893696;-815336386355 -49 27023655124861440;2253522610537 -51 270\
    23655122796544;7398965282821 -51 27023655122764288;-16868826582575 -51 27023652924952576;-6395\
    313091621 -50 27023652912398336;11208098602893 -51 27023652912369664;-3663379676677 -51 270236\
    52910301184;-2827981147349 -49 27023652910272512;-4906085659611 -51 27023652906078208;23812110\
    7009 -49 27023234501185536;-10662865208605 -50 27023234501181952;33873385983469 -51 2702323449\
    6991232;5698301233971 -51 27023234496987648;-6396164209347 -51 27023234494894080;1052360195016\
    9 -51 27023234494890496;1558980527017 -51 27023234492796928;-248967915025 -46 2702323449279334\
    4;-10583965402829 -51 27023234425688064;13490461811303 -51 27023234425684480;-1112761659159 -5\
    1 27023234358579200;158402692751 -50 27023234358575616;2034094630345 -49 27023234224361472;612\
    3088248215 -51 27023234224357888;-5279415366431 -49 27023103169167360;-5681987509343 -51 27023\
    103169138688;59313502531 -48 27023103164973056;-1980595154609 -48 27023103164944384;2586398913\
    169 -50 27023103160778752;4036763950811 -49 27023103160750080;-4246413579909 -51 2702310315868\
    1600;17180094140161 -51 27023103158652928;-2127609227515 -50 27023103156584448;5219658699285 -\
    51 27023103156555776;10763093316383 -50 27023103154487296;6271090461951 -50 27023103154458624;\
    1079711942421 -48 27023103150292992;8905871587345 -51 27023103150264320;1865960045295 -50 2251\
    8472745423360;1189169925681 -50 22518472745419776;-11741787744865 -51 22518472745419328;-50293\
    3053583 -47 22518472745419272;-17606385027961 -51 22518472745419265;191587325569 -47 225184727\
    37038336;4237457869309 -51 22518472737034752;-317396072401 -51 22518472737034304;92330467353 -\
    51 22518472737034248;527523085993 -49 22518472737034241;-1153593169369 -51 22518472737031168;-\
    416808520935 -51 22518472737030720;-5818599740821 -51 22518472737030664;5373388185905 -50 2251\
    8472737030657;636363669995 -47 22518472734941184;3385553040817 -48 22518472734937600;146263095\
    381 -46 22518472734937152;9170026523155 -50 22518472734937096;14485634808755 -51 2251847273493\
    7089;-98280737573 -46 22518472734934016;-4492336972399 -50 22518472734933568;1027302739757 -5\
    1 22518472734933512;-47294448127 -46 22518472734933505;46719744853 -44 22518472730743296;85844\
    02326163 -51 22518472730739712;3192508573301 -50 22518472730739264;7325135926081 -51 225184727\
    30739208;2455083761905 -50 22518472730739201"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 6 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ)
    orbit (6 : Fin 302) 6 296 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block344.matrixQ orbit (6 : Fin 302)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (6 : Fin 302) 6 64 232 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (6 : Fin
      302) 70 64 168 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (6 : Fin
      302) 134 64 104 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (6 : Fin
      302) 198 64 40 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 6 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 6 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource344UpperRows006Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource344UpperRows007Count001



open ReplayOrbitCoefficients.Generated.UpperBlock344

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock344.termSlice 7 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "190709093863171 -52 1218;12551308\
    780451 -51 1219;95442704624563 -51 1220;-19100364072351 -51 1221;-8871436358527 -49 1222;13477\
    5112129157 -51 1223;-19921997303203 -51 1224;800887697293 -44 1225;13329915671771 -51 1226;408\
    9383833091 -51 1227;10114372255783 -51 1228;1766655450409 -50 1229;-356058988199 -50 1230;9900\
    8109293141 -51 1231;31594529223273 -51 1232;33712438450425 -49 1233;8331784063437 -51 1234;-42\
    54366334081 -49 1235;1501316055683 -50 1236;127334156096025 -51 1237;-227623871265 -47 1238;-5\
    25481462145 -47 1239;31522189098581 -49 1240;4818604587649 -51 1241;89847349809687 -51 1242;-2\
    3399515670401 -50 1243;-1289585894605 -48 1244;-7709550292383 -49 1245;-2515138839495 -50 1246;\
    -3008758978699 -51 1247;-367317668957 -51 1248;-2060128414085 -48 1249;9771759546779 -50 1250;\
    -20510991102501 -51 1251;6979070540409 -48 1252;1401232892807 -49 1253;80334773514935 -51 125\
    4;3917637634083 -51 1255;-6661947746827 -49 1256;-28816239608417 -51 1257;-8836778773085 -51 1\
    258;-3557524102047 -48 1259;2657646780337 -49 1260;-5117639971495 -50 1261;35767591588855 -51 \
    1262;6488469363217 -49 1263;-17511678691197 -51 1264;-141112177269 -42 1265;-11672920867183 -5\
    1 1266;-7713476976913 -48 1267;-87537422780023 -51 1268;367846294345 -51 1269;-10740390284643\
    5 -51 1270;-87921287284049 -51 1271;31942450633619 -51 1272;14172174491167 -50 1273;2758357078\
    683 -50 1274;485715090923 -46 1275;-15216809533441 -50 1276;-35367798974335 -51 1277;188624135\
    42329 -51 1278;-5936851429455 -50 1279;5757677723061 -50 1280;4991178954743 -48 1281"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (7 : Fin 302) 7 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (7 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (7 : Fin 302)) 4503599627370496 true 7 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "818017452053 -48 1282;21683755537\
    91 -50 1283;-13127476126649 -51 1284;-17017054854919 -51 1285;3511865859469 -51 1286;117549772\
    0583 -50 1287;-6451456721647 -51 1288;27975687406873 -51 1289;11818891810261 -51 1290;28930508\
    5773 -49 1291;-25978468311201 -51 1292;-22150303676093 -51 1293;24874286792079 -50 1294;246208\
    8159089 -51 1295;10388279473065 -51 1296;122719307901 -47 1297;11263407795447 -51 1298;-385348\
    19903729 -51 1299;49248300016083 -51 1300;-19681744162023 -50 1301;14553279087003 -50 1302;501\
    8923115183 -50 1303;-18720869190875 -51 1304;-30725091064169 -51 1305;1303848749529 -48 1306;-\
    9983872500527 -50 1307;26778584740583 -51 1308;-23041638071803 -51 1309;-7117426921229 -50 131\
    0;-32340516355933 -51 1311;-11043337392363 -49 1312;-51762872057615 -50 1313;-12429548612611 -\
    51 1314;-47983884267409 -50 1315;-81556853688253 -50 1316;-52419237914007 -50 1317;31426203144\
    571 -51 1318;2014201315139 -48 1319;3901066874499 -50 1320;-22432681811831 -51 1321;1122045143\
    8143 -51 1322;-2523505499269 -49 1323;12165142284835 -51 1324;-7569266198631 -50 1325;30850258\
    29509 -51 1326;2380769454601 -48 1327;1330344817115 -50 1328;-1474943360691 -50 1329;726617648\
    559 -50 1330;-9684689041385 -50 1331;-2179811383027 -50 1332;-21654939091165 -51 1333;-1598267\
    5091833 -50 1334;21348137610227 -51 1335;-7427628403345 -51 1336;-4762733043411 -49 1337;52276\
    25475043 -49 1338;20136555589227 -51 1339;6604477895361 -51 1340;-532084546651 -47 1341;-11531\
    383349223 -50 1342;2691530570977 -51 1343;19637703649775 -51 1344;-7090123890217 -50 1345"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (7 : Fin 302) 71 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (7 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (7 : Fin 302)) 4503599627370496 true 71 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "37956259326079 -51 1346;122641636\
    11501 -51 1347;-10480757628803 -50 1348;-24530707701527 -51 1349;-8603240956735 -50 1350;11066\
    80411505 -46 1351;-19665103922637 -51 1352;1208327301857 -47 1353;10460179500069 -49 1354;5100\
    57755765 -50 1355;16319995175999 -51 1356;-7054968764965 -51 1357;-17185286594711 -51 1358;170\
    69500079827 -51 1359;8959481603191 -50 1360;28061749784497 -51 1361;-8910859352421 -51 1362;20\
    19474668237 -47 1363;-1382588657709 -50 1364;-187296608209 -50 1365;9165452021105 -51 1366;132\
    2037522151 -46 1367;7422255821999 -51 1368;-7410497446283 -49 1369;-13601052058613 -51 1370;87\
    59099449631 -50 1371;-3410909944173 -51 1372;-15845063210263 -51 1373;-45879549030655 -51 1374;\
    -2506977637747 -49 1375;36789333383707 -51 1376;24639071092747 -50 1377;-6941410106487 -51 13\
    78;24718111812185 -51 1379;-6191743783579 -51 1380;20752928317005 -51 1381;-20430413375551 -5\
    1 1382;1446329218613 -50 1383;9930582100559 -51 1384;-9733953369201 -51 1385;-1449371399033 -4\
    9 1386;4353181867941 -48 1387;12017408369375 -50 1388;-23578561054489 -51 1389;37586179430571 \
    -51 1390;-12173779141047 -49 1391;-15907396725197 -50 1392;-13465023779795 -50 1393;-715510077\
    3349 -49 1394;522734150837 -50 1395;2370614649167 -49 1396;10717152757451 -51 1397;21547910753\
    847 -51 1398;19033389670819 -51 1399;-140260958677 -44 1400;84090555467115 -51 1401;2336471584\
    5481 -51 1402;-29550347701407 -51 1403;2617093846891 -50 1404;-13624022904737 -50 1405;-100756\
    71676633 -49 1406;41157980735711 -51 1407;-16527124150189 -49 1408;-407986804919 -45 1409"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (7 : Fin 302) 135 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (7 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (7 : Fin 302)) 4503599627370496 true 135 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "11557151015021 -50 1410;-12838648\
    94509 -51 1411;-29624045149553 -51 1412;23063700802295 -51 1413;1573559244245 -49 1414;-679476\
    76851117 -51 1415;14694601278101 -50 1416;15651563127627 -51 1417;-15985055039603 -51 1418;-63\
    8541179731 -49 1419;-14005243551061 -50 1420;4476349625481 -50 1421;3648230690821 -51 1422;889\
    9856636701 -51 1423;-21023966423149 -51 1424;-10673968421859 -51 1425;-3880445570669 -48 1426;\
    16011951043871 -51 1427;-4151377116249 -49 1428;3111445530201 -50 1429;27349788316305 -51 1430;\
    -25856667086441 -51 1431;-802831439383 -48 1432;18225011869589 -51 1433;13728613236991 -51 14\
    34;-4313611369215 -49 1435;-14190863088077 -51 1436;87852062711839 -51 1437;4702520390209 -47 \
    1438;-261526427655 -48 1439;44985322380149 -50 1440;-31338204406613 -50 1441;-26417544527981 -\
    51 1442;12661854053677 -50 1443;-21739052356787 -49 1444;-23590521125365 -51 1445;-10790151342\
    955 -51 1446;330351010433 -48 1447;553720429245 -47 1448;-10741200229861 -51 1449;-14326364457\
    465 -50 1450;9929171865531 -50 1451;-11210534497205 -51 1452;-53667330426359 -51 1453;-8511161\
    571553 -50 1454;-2763982380949 -51 1455;6884057600213 -48 1456;-19099255668491 -49 1457;176874\
    05924041 -50 1458;-12035211355081 -49 1459;-54252695189493 -51 1460;-41340274598593 -51 1461;2\
    9132616994617 -51 1462;1841092242907 -50 1463;48734177995109 -51 1464;16685785497693 -51 1465;\
    3512049683489 -51 1466;-16271020078615 -51 1467;7482496268623 -50 1468;11066044452885 -51 1469;\
    13548567716225 -50 1470;-12691995258115 -51 1471;-12401063477935 -51 1472;-10234707569137 -5\
    0 1473"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (7 : Fin 302) 199 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (7 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (7 : Fin 302)) 4503599627370496 true 199 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "18630552710729 -51 1474;280928432\
    11937 -51 1475;9559234140631 -51 1476;-21759346613021 -51 1477;11259103567037 -49 1478;1833523\
    4866347 -51 1479;-3923907368065 -51 1480;-4646704920703 -50 1481;3827879575473 -51 1482;147927\
    96299233 -51 1483;-3467662202973 -48 1484;-17361755208219 -51 1485;-15744778270647 -50 1486;-4\
    751745868919 -51 1487;20233712404233 -51 1488;-9217362104143 -51 1489;-12317071407971 -51 1490;\
    -2220012029035 -47 1491;2793604285727 -49 1492;14307808924235 -51 1493;18306020255173 -51 149\
    4;5952006154831 -49 1495;-12047017784537 -51 1496;14967732120067 -51 1497;32710414941429 -51 1\
    498;-1385983688163 -48 1499;986908731215 -48 1500;-8379995574825 -51 1501;-1712319010513 -50 1\
    502;9822864270917 -51 1503;-42216402713541 -51 1504;170813836893 -51 1505;-11344013160771 -49 \
    1506;-625074519549 -48 1507;-4387445407011 -51 1508;-37244484413445 -51 1509;2449742086695 -5\
    0 1510;29570481227291 -51 1511;-1124931440049 -49 1512"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (7 : Fin 302) 263 39 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (7 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (7 : Fin 302)) 4503599627370496 true 263 39 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-37244484413445 -51 46005455;-62507451954\
    9 -48 46005453;-11344013160771 -49 46005451;-42216402713541 -51 46005449;9822864270917 -51 460\
    05448;-1712319010513 -50 46005446;-1124931440049 -49 46005382;29570481227291 -51 46005350;2449\
    742086695 -50 46005318;-4387445407011 -51 46005286;170813836893 -51 46005254;32710414941429 -5\
    1 46004431;-12047017784537 -51 46004429;5952006154831 -49 46004427;18306020255173 -51 46004425;\
    14307808924235 -51 46004424;2793604285727 -49 46004422;-8379995574825 -51 46004358;9869087312\
    15 -48 46004326;-1385983688163 -48 46004294;14967732120067 -51 46004262;-4751745868919 -51 460\
    03279;20233712404233 -51 46003277;-15744778270647 -50 46003275;-12317071407971 -51 46003273;-2\
    220012029035 -47 46003272;-9217362104143 -51 46003270;14792796299233 -51 46003268;-34676622029\
    73 -48 46003267;3827879575473 -51 46003266;-17361755208219 -51 46003202;-21759346613021 -51 46\
    002255;11259103567037 -49 46002253;9559234140631 -51 46002251;-3923907368065 -51 46002249;-464\
    6704920703 -50 46002248;18335234866347 -51 46002246;18630552710729 -51 46002244;2809284321193\
    7 -51 46002243;-10234707569137 -50 46002242;13548567716225 -50 46001199;7482496268623 -50 4600\
    1197;-16271020078615 -51 46001195;-12401063477935 -51 46001193;-12691995258115 -51 46001192;11\
    066044452885 -51 46001190;16685785497693 -51 46001188;48734177995109 -51 46001187;184109224290\
    7 -50 46001185;3512049683489 -51 46001153;-54252695189493 -51 46000175;17687405924041 -50 4600\
    0173;-19099255668491 -49 46000171;29132616994617 -51 46000169;-41340274598593 -51 46000168;-12\
    035211355081 -49 46000166;6884057600213 -48 46000164;-2763982380949 -51 46000163;-851116157155\
    3 -50 46000161;9929171865531 -50 45935663;-14326364457465 -50 45935661;-10741200229861 -51 459\
    35659;-53667330426359 -51 45935657;-11210534497205 -51 45935656;330351010433 -48 45935652;-107\
    90151342955 -51 45935651;-23590521125365 -51 45935649;553720429245 -47 45935617;-2641754452798\
    1 -51 45934639;-31338204406613 -50 45934637;44985322380149 -50 45934635;-21739052356787 -49 45\
    934633;12661854053677 -50 45934632;-261526427655 -48 45934628;4702520390209 -47 45934627;87852\
    062711839 -51 45934625;-802831439383 -48 45610063;13728613236991 -51 45610061;-25856667086441 \
    -51 45610059;-14190863088077 -51 45610056;18225011869589 -51 45610055;-4313611369215 -49 45610\
    054;-4151377116249 -49 45610052;3111445530201 -50 45610051;16011951043871 -51 45610050;2734978\
    8316305 -51 45609986;3648230690821 -51 45609039;-21023966423149 -51 45609037;4476349625481 -5\
    0 45609035;-3880445570669 -48 45609032;8899856636701 -51 45609031;-10673968421859 -51 45609030;\
    -638541179731 -49 45609028;-14005243551061 -50 45609027;-15985055039603 -51 45609026;89594816\
    03191 -50 45607983;-17185286594711 -51 45607981;-7054968764965 -51 45607979;-8910859352421 -5\
    1 45607976;28061749784497 -51 45607975;17069500079827 -51 45607974;510057755765 -50 45607972;1\
    0460179500069 -49 45607971;1208327301857 -47 45607969;16319995175999 -51 45607937;-86032409567\
    35 -50 45606959;-10480757628803 -50 45606957;12264163611501 -51 45606955;-19665103922637 -51 4\
    5606952;1106680411505 -46 45606951;-24530707701527 -51 45606950;37956259326079 -51 45606948;-7\
    090123890217 -50 45606947;19637703649775 -51 45606945;10717152757451 -51 45544527;190333896708\
    19 -51 45544525;2370614649167 -49 45544523;-140260958677 -44 45544520;21547910753847 -51 45544\
    519;-13465023779795 -50 45544516;-7155100773349 -49 45544515;-15907396725197 -50 45544514;5227\
    34150837 -50 45544450;12017408369375 -50 45543503;37586179430571 -51 45543501;4353181867941 -4\
    8 45543499;-12173779141047 -49 45543496;-23578561054489 -51 45543495;-9733953369201 -51 455434\
    92;-1449371399033 -49 45543491;9930582100559 -51 45543490;-532084546651 -47 45542447;660447789\
    5361 -51 45542445;20136555589227 -51 45542443;2691530570977 -51 45542440;-11531383349223 -50 4\
    5542439;-4762733043411 -49 45542436;-7427628403345 -51 45542435;21348137610227 -51 45542433;52\
    27625475043 -49 45542401;-2179811383027 -50 45541423;-9684689041385 -50 45541421;726617648559 \
    -50 45541419;-15982675091833 -50 45541416;-21654939091165 -51 45541415;-1474943360691 -50 4554\
    1412;1330344817115 -50 45541411;2380769454601 -48 45541409;1573559244245 -49 45478991;-6794767\
    6851117 -51 45478989;23063700802295 -51 45478987;15651563127627 -51 45478984;14694601278101 -5\
    0 45478982;11557151015021 -50 45478980;-1283864894509 -51 45478979;-407986804919 -45 45478978;\
    -29624045149553 -51 45478914;-13624022904737 -50 45477967;-10075671676633 -49 45477965;2617093\
    846891 -50 45477963;-16527124150189 -49 45477960;41157980735711 -51 45477958;23364715845481 -5\
    1 45477956;-29550347701407 -51 45477955;84090555467115 -51 45477954;-7569266198631 -50 4547278\
    3;3085025829509 -51 45472779;-2523505499269 -49 45472778;11220451438143 -51 45472776;121651422\
    84835 -51 45472774;3901066874499 -50 45472773;2014201315139 -48 45472770;-22432681811831 -51 4\
    5472769;31426203144571 -51 45472768;-81556853688253 -50 45470733;-52419237914007 -50 45470731;\
    -56602898182063 -51 45470725;-51762872057615 -50 45470724;-128308284890751 -51 45470722;-71174\
    26921229 -50 45470720;20752928317005 -51 45413455;-20430413375551 -51 45413453;-6191743783579 \
    -51 45413451;1446329218613 -50 45413448;24639071092747 -50 45413444;-6941410106487 -51 4541344\
    3;36789333383707 -51 45413442;24718111812185 -51 45413378;-3410909944173 -51 45412431;-4587954\
    9030655 -51 45412429;-13601052058613 -51 45412427;-2506977637747 -49 45412424;9165452021105 -5\
    1 45412420;7422255821999 -51 45412419;-1382588657709 -50 45412418;26778584740583 -51 45407247;\
    -23041638071803 -51 45407243;-9983872500527 -50 45407242;1303848749529 -48 45407240;-187208691\
    90875 -51 45407237;5018923115183 -50 45407234;-30725091064169 -51 45407233;14553279087003 -50 \
    45407232;49248300016083 -51 45405199;-19681744162023 -50 45405195;11263407795447 -51 45405194;\
    10388279473065 -51 45405192;24874286792079 -50 45405189;-25978468311201 -51 45405186;118188918\
    10261 -51 45405184;1175497720583 -50 45345807;-6451456721647 -51 45345803;-17017054854919 -51 \
    45345802;-13127476126649 -51 45345799;3511865859469 -51 45345798;818017452053 -48 45345797;499\
    1178954743 -48 45345795;2168375553791 -50 45345793;5757677723061 -50 45345792;18862413542329 -\
    51 45343757;-5936851429455 -50 45343755;-15216809533441 -50 45343754;-19824916064799 -51 45343\
    750;2758357078683 -50 45343749;14172174491167 -50 45343747;31942450633619 -51 45343744;-372444\
    84413445 -51 45083695;-625074519549 -48 45083693;-11344013160771 -49 45083691;-1124931440049 -\
    49 45083689;29570481227291 -51 45083688;2449742086695 -50 45083687;-4387445407011 -51 45083686;\
    -42216402713541 -51 45083684;9822864270917 -51 45083683;-1712319010513 -50 45083681;170813836\
    893 -51 45083649;32710414941429 -51 45082671;-12047017784537 -51 45082669;5952006154831 -49 45\
    082667;-8379995574825 -51 45082665;986908731215 -48 45082664;-1385983688163 -48 45082663;14967\
    732120067 -51 45082662;18306020255173 -51 45082660;14307808924235 -51 45082659;2793604285727 -\
    49 45082657;-4751745868919 -51 44954703;20233712404233 -51 44954701;-15744778270647 -50 449546\
    99;-12317071407971 -51 44954697;-2220012029035 -47 44954696;-9217362104143 -51 44954694;147927\
    96299233 -51 44954692;-3467662202973 -48 44954691;3827879575473 -51 44954690;-17361755208219 -\
    51 44954626;-21759346613021 -51 44953679;11259103567037 -49 44953677;9559234140631 -51 4495367\
    5;-3923907368065 -51 44953673;-4646704920703 -50 44953672;18335234866347 -51 44953670;18630552\
    710729 -51 44953668;28092843211937 -51 44953667;-10234707569137 -50 44953666;13548567716225 -5\
    0 44948495;-12401063477935 -51 44948493;-12691995258115 -51 44948491;7482496268623 -50 4494848\
    9;-16271020078615 -51 44948488;11066044452885 -51 44948486;16685785497693 -51 44948484;4873417\
    7995109 -51 44948482;3512049683489 -51 44948481;1841092242907 -50 44948480;-54252695189493 -5\
    1 44946447;29132616994617 -51 44946445;-41340274598593 -51 44946443;17687405924041 -50 4494644\
    1;-19099255668491 -49 44946440;-12035211355081 -49 44946438;6884057600213 -48 44946436;-276398\
    2380949 -51 44946434;-8511161571553 -50 44946432;-53667330426359 -51 44874767;9929171865531 -5\
    0 44874765;-11210534497205 -51 44874763;-10741200229861 -51 44874761;-14326364457465 -50 44874\
    760;330351010433 -48 44874755;553720429245 -47 44874754;-10790151342955 -51 44874753;-23590521\
    125365 -51 44874752;-21739052356787 -49 44866607;44985322380149 -50 44866605;-31338204406613 -\
    50 44866603;-26417544527981 -51 44866601;12661854053677 -50 44866600;-261526427655 -48 4486659\
    4;87852062711839 -51 44866593;4702520390209 -47 44866561;367846294345 -51 43251757;-1074039028\
    46435 -51 43251754;-87921287284049 -51 43251751;-87537422780023 -51 43251750;-141112177269 -4\
    2 43251749;-11672920867183 -51 43251748;-7713476976913 -48 43251746;-17511678691197 -51 432517\
    45;9771759546779 -50 43248655;-367317668957 -51 43248650;-3008758978699 -51 43248647;-20601284\
    14085 -48 43248646;-7709550292383 -49 43248645;-1289585894605 -48 43248643;-2515138839495 -50 \
    43248641;-23399515670401 -50 43248640;2657646780337 -49 43247661;35767591588855 -51 43247658;6\
    488469363217 -49 43247655;-8836778773085 -51 43247654;80334773514935 -51 43247653;-66619477468\
    27 -49 43247652;6979070540409 -48 43247649;89847349809687 -51 43246605;-6356292182661 -49 4324\
    6597;388272666292049 -51 43246595;99008109293141 -51 43246592;1766655450409 -50 43119629;40893\
    83833091 -51 43119626;800887697293 -44 43119622;-8871436358527 -49 43119621;95442704624563 -5\
    1 43119620;134775112129157 -51 43119618;190709093863171 -52 43119616;-14190863088077 -51 40630\
    319;-802831439383 -48 40630316;18225011869589 -51 40630315;13728613236991 -51 40630313;-431361\
    1369215 -49 40630311;-25856667086441 -51 40630310;-4151377116249 -49 40630308;3111445530201 -5\
    0 40630307;27349788316305 -51 40630306;16011951043871 -51 40630305;8959481603191 -50 40627215;\
    -8910859352421 -51 40627212;28061749784497 -51 40627211;-17185286594711 -51 40627209;-70549687\
    64965 -51 40627207;17069500079827 -51 40627206;510057755765 -50 40627204;10460179500069 -49 40\
    627203;16319995175999 -51 40627201;1208327301857 -47 40627200;-3880445570669 -48 40626223;3648\
    230690821 -51 40626220;8899856636701 -51 40626219;-21023966423149 -51 40626217;-1067396842185\
    9 -51 40626215;4476349625481 -50 40626214;-638541179731 -49 40626212;-14005243551061 -50 40626\
    211;-15985055039603 -51 40626209;-36871585836107 -51 40625164;1106680411505 -46 40625163;-1048\
    0757628803 -50 40625161;-6133272045013 -50 40625158;37956259326079 -51 40625156;-709012389021\
    7 -50 40625155;19637703649775 -51 40625152;-140260958677 -44 40499247;16132531755649 -50 40499\
    243;19033389670819 -51 40499241;2370614649167 -49 40499238;-13465023779795 -50 40499236;-13787\
    467395861 -50 40499234;-15907396725197 -50 40499233;2691530570977 -51 40498191;-1578805972243\
    1 -50 40498187;6604477895361 -51 40498185;20136555589227 -51 40498182;-4762733043411 -49 40498\
    180;13482873496827 -51 40498178;21348137610227 -51 40498176;-12173779141047 -49 40491055;-2357\
    8561054489 -51 40491052;12017408369375 -50 40491051;37586179430571 -51 40491049;4353181867941 \
    -48 40491046;-9733953369201 -51 40491044;-1449371399033 -49 40491042;9930582100559 -51 4049104\
    1;-15982675091833 -50 40489999;-21654939091165 -51 40489996;-2179811383027 -50 40489995;-96846\
    89041385 -50 40489993;726617648559 -50 40489990;-1474943360691 -50 40489988;1330344817115 -50 \
    40489986;2380769454601 -48 40489984;15651563127627 -51 7272524;1573559244245 -49 7272523;-6794\
    7676851117 -51 7272521;14694601278101 -50 7272520;23063700802295 -51 7272519;11557151015021 -5\
    0 7272516;-29624045149553 -51 7272515;-407986804919 -45 7272514;-1283864894509 -51 7272482;-75\
    69266198631 -50 7265292;3085025829509 -51 7265291;-2523505499269 -49 7265289;11220451438143 -5\
    1 7265288;12165142284835 -51 7265287;3901066874499 -50 7265284;-22432681811831 -51 7265282;201\
    4201315139 -48 7265281;31426203144571 -51 7265280;-16527124150189 -49 7264332;-13624022904737 \
    -50 7264331;-10075671676633 -49 7264329;41157980735711 -51 7264328;2617093846891 -50 7264327;2\
    3364715845481 -51 7264324;84090555467115 -51 7264322;-29550347701407 -51 7264290;-334940229005\
    65 -48 7261195;-12429548612611 -51 7261193;-3117086135157 -45 7261191;-11043337392363 -49 7261\
    188;-32340516355933 -51 7261185;-7117426921229 -50 7261184;1175497720583 -50 7074828;-64514567\
    21647 -51 7074827;-17017054854919 -51 7074825;3511865859469 -51 7074823;-13127476126649 -51 70\
    74822;818017452053 -48 7074820;4991178954743 -48 7074819;2168375553791 -50 7074818;57576777230\
    61 -50 7074816;18862413542329 -51 7070732;-5936851429455 -50 7070731;-15216809533441 -50 70707\
    29;-35367798974335 -51 7070727;485715090923 -46 7070726;2758357078683 -50 7070724;141721744911\
    67 -50 7070723;31942450633619 -51 7070720;-20430413375551 -51 7009356;-6191743783579 -51 70093\
    55;1446329218613 -50 7009353;20752928317005 -51 7009351;24718111812185 -51 7009348;24639071092\
    747 -50 7009347;36789333383707 -51 7009346;-6941410106487 -51 7009282;-23041638071803 -51 7007\
    244;26778584740583 -51 7007243;-9983872500527 -50 7007241;1303848749529 -48 7007239;-187208691\
    90875 -51 7007236;-30725091064169 -51 7007235;5018923115183 -50 7007233;14553279087003 -50 700\
    7232;-45879549030655 -51 6992972;-13601052058613 -51 6992971;-2506977637747 -49 6992969;-34109\
    09944173 -51 6992967;9165452021105 -51 6992963;-1382588657709 -50 6992962;7422255821999 -51 69\
    92898;11263407795447 -51 6990892;10388279473065 -51 6990891;-19681744162023 -50 6990889;492483\
    00016083 -51 6990887;24874286792079 -50 6990883;11818891810261 -51 6990881;-25978468311201 -5\
    1 6990849;367846294345 -51 3012651;-48831297532621 -49 3012648;-87537422780023 -51 3012646;-16\
    744656322129 -48 3012643;-11672920867183 -51 3012642;-17511678691197 -51 3012641;977175954677\
    9 -50 3011595;-16848344981637 -51 3011592;-3008758978699 -51 3011590;-17934239424261 -50 30115\
    87;-1289585894605 -48 3011586;-23399515670401 -50 3011584;2657646780337 -49 2996267;6488469363\
    217 -49 2996265;35767591588855 -51 2996264;-8836778773085 -51 2996262;80334773514935 -51 29962\
    59;-6661947746827 -49 2996258;6979070540409 -48 2996257;89847349809687 -51 2995211;31522189098\
    581 -49 2995205;-6356292182661 -49 2995203;262183909897725 -51 2995202;99008109293141 -51 2995\
    200;1766655450409 -50 2487307;4089383833091 -51 2487304;800887697293 -44 2487302;1347751121291\
    57 -51 2487300;-8871436358527 -49 2487299;95442704624563 -51 2487298;190709093863171 -52 24872\
    96;10114372255783 -51 27023103169167360;4818604587649 -51 27023103169138688;-5117639971495 -5\
    0 27023103169135104;-38534819903729 -51 27023103169134656;-15845063210263 -51 2702310316913460\
    0;13329915671771 -51 27023103164973056;-227623871265 -47 27023103164944384;-3557524102047 -48 \
    27023103164940800;122719307901 -47 27023103164940352;8759099449631 -50 27023103164940296;-1992\
    1997303203 -51 27023103160778752;1501316055683 -50 27023103160750080;-28816239608417 -51 27023\
    103160746496;2462088159089 -51 27023103160746048;-7410497446283 -49 27023103160745992;-1910036\
    4072351 -51 27023103156584448;8331784063437 -51 27023103156555776;3917637634083 -51 2702310315\
    6552192;-22150303676093 -51 27023103156551744;1322037522151 -46 27023103156551688;125513087804\
    51 -51 27023103154487296;31594529223273 -51 27023103154458624;1401232892807 -49 27023103154455\
    040;289305085773 -49 27023103154454592;-187296608209 -50 27023103154454536;-356058988199 -50 2\
    7023103150264320;-20510991102501 -51 27023103150260736;27975687406873 -51 27023103150260288;20\
    19474668237 -47 27023103150260232"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 7 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ)
    orbit (7 : Fin 302) 7 295 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block344.matrixQ orbit (7 : Fin 302)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (7 : Fin 302) 7 64 231 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (7 : Fin
      302) 71 64 167 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (7 : Fin
      302) 135 64 103 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (7 : Fin
      302) 199 64 39 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 7 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 7 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource344UpperRows007Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource344UpperRows008Count001



open ReplayOrbitCoefficients.Generated.UpperBlock344

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock344.termSlice 8 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "71040039248447 -52 1513;217147691\
    26455 -50 1514;734879328217 -48 1515;7348992469009 -50 1516;48089276059343 -51 1517;2904222535\
    5711 -51 1518;25696012336479 -50 1519;1079730346821 -51 1520;6177686547577 -49 1521;3198828276\
    217 -48 1522;4672367172245 -50 1523;1356405519059 -51 1524;-3121663878607 -47 1525;-1004798820\
    1955 -51 1526;-62573637562001 -51 1527;12738984557329 -51 1528;-18407011596191 -50 1529;-67568\
    94098527 -49 1530;-5986721954331 -49 1531;-661055900773 -47 1532;-1069363376313 -49 1533;-6340\
    0759516967 -51 1534;-5144030076467 -49 1535;-45393380730479 -51 1536;2058943236751 -50 1537;-4\
    563811856813 -50 1538;-3433981477853 -49 1539;3463962476385 -51 1540;184881926413 -48 1541;994\
    7789253501 -50 1542;26338349659347 -51 1543;-13515972914287 -50 1544;4438448884245 -50 1545;15\
    15547837415 -51 1546;6262627834775 -51 1547;36517852575393 -51 1548;-7991349509753 -51 1549;-7\
    472745145291 -51 1550;-8007423774951 -51 1551;15786763166549 -51 1552;-27207215481423 -51 1553;\
    511989665373 -51 1554;-20495255967171 -51 1555;-1731516832953 -47 1556;261476106257 -49 1557;\
    1048605056983 -47 1558;107881359797 -51 1559;12137091306931 -49 1560;-1909435639825 -49 1561;-\
    5264717289923 -49 1562;1874996281399 -50 1563;101174260579 -50 1564;-3187982090507 -51 1565;24\
    0359148369 -48 1566;25601519292665 -51 1567;-1061265600845 -51 1568;1647066204053 -50 1569;-13\
    071256953269 -51 1570;233657806719 -46 1571;823691632823 -51 1572;-5470795170701 -51 1573;-127\
    64086647489 -51 1574;1487248026037 -49 1575;26254009457095 -51 1576"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (8 : Fin 302) 8 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (8 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (8 : Fin 302)) 4503599627370496 true 8 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "3384215912441 -50 1577;-142279029\
    65695 -51 1578;-5197623677853 -51 1579;-5011213028887 -51 1580;5570589851 -45 1581;-2297070951\
    3521 -51 1582;12922430462361 -50 1583;8438271003713 -50 1584;13726363743147 -50 1585;324984993\
    1807 -48 1586;10655130803851 -51 1587;6497160337399 -49 1588;-9122576720629 -50 1589;-81201525\
    3441 -48 1590;-759618643521 -51 1591;4435562753591 -49 1592;-1293295687909 -51 1593;-264694038\
    96577 -51 1594;-7634183747467 -51 1595;14886037424755 -51 1596;-5167060174913 -50 1597;-254425\
    9046419 -49 1598;3786416591311 -50 1599;-10646359786945 -51 1600;-2881829467627 -51 1601;-1050\
    1359941927 -51 1602;-15757813979589 -51 1603;7519850263285 -51 1604;45317290956525 -51 1605;20\
    87915606481 -47 1606;6294824894811 -51 1607;-16495040168709 -51 1608;4875167611387 -50 1609;-2\
    3491364295851 -50 1610;-51719934096515 -51 1611;10765086710065 -51 1612;-1190733182659 -48 161\
    3;-9243765490023 -51 1614;-1454147394761 -50 1615;3732343340619 -51 1616;-8132209130485 -51 16\
    17;6214863748809 -51 1618;6490237468083 -50 1619;563322755813 -47 1620;-7902925692661 -51 1621;\
    7446952322465 -51 1622;10189148634745 -51 1623;-966450612871 -51 1624;3926662231405 -51 1625;\
    -37887308165 -44 1626;27353162021 -44 1627;1350682331535 -51 1628;4792197669175 -51 1629;94968\
    2205829 -49 1630;-1182217583907 -51 1631;-3075324885059 -51 1632;-389235441361 -50 1633;377308\
    22913 -50 1634;6189538470175 -51 1635;-6200003402011 -51 1636;-10016770620787 -50 1637;-936558\
    693319 -51 1638;9151386238797 -51 1639;6086849836687 -50 1640"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (8 : Fin 302) 72 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (8 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (8 : Fin 302)) 4503599627370496 true 72 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-16357873612841 -51 1641;19795271\
    43161 -50 1642;-732267584591 -47 1643;-223818485601 -48 1644;-4863483707319 -50 1645;-73395002\
    3889 -48 1646;3250083439745 -50 1647;948039862097 -47 1648;11081933963143 -51 1649;63187074442\
    27 -50 1650;1532694669449 -51 1651;-5384174817481 -51 1652;5203467462123 -51 1653;595234023110\
    9 -51 1654;8931668456165 -51 1655;-102635736887 -48 1656;13614586684029 -51 1657;111255477351 \
    -48 1658;-6651240771447 -51 1659;2035632288845 -50 1660;3611115581371 -49 1661;13863169150519 \
    -51 1662;8060180731443 -51 1663;-1384154750147 -49 1664;9367911984691 -51 1665;-1638108437193\
    7 -51 1666;-8418639676227 -51 1667;-25363258596977 -51 1668;-577443710519 -48 1669;16477122480\
    757 -51 1670;9784262548745 -50 1671;4141318009619 -50 1672;17165608411543 -50 1673;19464630697\
    475 -51 1674;1176473279743 -48 1675;3248331096401 -51 1676;4233325465027 -49 1677;-13785421139\
    79 -50 1678;-3858479691877 -49 1679;508440442341 -45 1680;-19131941459499 -51 1681;59851386284\
    17 -51 1682;-30524738329927 -51 1683;-397778593287 -45 1684;6635393142583 -51 1685;-1027234208\
    9997 -51 1686;6476246679465 -50 1687;4359829357445 -49 1688;2273452345 -43 1689;-980077724515\
    3 -51 1690;-13851284488181 -51 1691;2967805392527 -50 1692;3991208276991 -49 1693;-15587429480\
    375 -51 1694;8504702608011 -51 1695;2539040374509 -49 1696;16214873656607 -49 1697;46951764565\
    31 -51 1698;15404466176887 -51 1699;-3553258764125 -51 1700;11711040815009 -50 1701;1900789138\
    3085 -49 1702;-11325462860445 -51 1703;-13294722901295 -51 1704"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (8 : Fin 302) 136 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (8 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (8 : Fin 302)) 4503599627370496 true 136 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-664842221537 -48 1705;-549901498\
    9203 -49 1706;6007946591391 -50 1707;-6553857974291 -49 1708;-35636593939287 -51 1709;-1087180\
    2292209 -50 1710;-16272735934267 -51 1711;-3079977966175 -51 1712;-1753653583491 -51 1713;1292\
    5128383119 -50 1714;9242906307669 -51 1715;-7510705926637 -51 1716;1643582677913 -50 1717;1205\
    3304922445 -50 1718;8298305192623 -51 1719;13206806968651 -51 1720;-1877600171303 -51 1721;534\
    3300392777 -50 1722;-15394201769121 -51 1723;-2401956857423 -51 1724;1410585904095 -50 1725;74\
    46964936451 -51 1726;12200687013547 -51 1727;2730009741983 -51 1728;-12817942149629 -51 1729;-\
    16418858468627 -51 1730;-7663356682953 -50 1731;-6256997002423 -50 1732;-506394660405 -46 1733;\
    -35720754265725 -51 1734;-27645640018413 -51 1735;-65902744701631 -51 1736;-12741119826499 -5\
    0 1737;-34389220511257 -50 1738;-20300552630073 -51 1739;-4288589521807 -50 1740;227515381047\
    9 -51 1741;6877140077395 -51 1742;-10423057395993 -50 1743;6925760171 -50 1744;-2413763481479\
    5 -51 1745;-8115167223631 -51 1746;-7885477332941 -49 1747;8932946547049 -50 1748;571852817062\
    1 -51 1749;15215528108349 -51 1750;1021760335887 -51 1751;13516522030599 -51 1752;189540753568\
    7 -50 1753;10155806946951 -51 1754;2664710651107 -49 1755;-5205336102579 -50 1756;-38217064992\
    65 -49 1757;4373321061905 -50 1758;6896076634811 -51 1759;9725106283571 -51 1760;259228779880\
    3 -51 1761;3329012460163 -51 1762;1884804096249 -50 1763;561638196609 -49 1764;-9592312195347 \
    -51 1765;-11632708170475 -51 1766;327549963975 -47 1767;-1699761298733 -47 1768"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (8 : Fin 302) 200 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (8 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (8 : Fin 302)) 4503599627370496 true 200 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-23353477820555 -51 1769;65942060\
    45921 -50 1770;-9023714584707 -51 1771;1912142291643 -48 1772;431520011375 -50 1773;-254847047\
    067 -46 1774;-2548665645393 -48 1775;3090411834227 -49 1776;7387666031853 -51 1777;-1279394472\
    8981 -50 1778;-6831413203557 -51 1779;12173357235703 -51 1780;-3889157951455 -49 1781;10623202\
    220785 -51 1782;10048421654127 -50 1783;-1780525076219 -49 1784;-16335353221407 -51 1785;-7597\
    08168645 -51 1786;-4821641922075 -51 1787;8016051146383 -51 1788;15020255501779 -51 1789;-8887\
    322945659 -50 1790;-91698469311 -44 1791;-1946148716559 -50 1792;-7378954723509 -51 1793;30365\
    81083963 -48 1794;-2874354917549 -51 1795;-10776595091387 -51 1796;11974124139957 -51 1797;-11\
    221622820391 -49 1798;10223191983891 -49 1799;5910779996707 -50 1800;783280385651 -50 1801;-26\
    73651811291 -50 1802;330613927619 -46 1803;3623857141031 -49 1804;5407925005009 -51 1805;51595\
    57957361 -51 1806"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (8 : Fin 302) 264 38 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (8 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (8 : Fin 302)) 4503599627370496 true 264 38 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "330613927619 -46 27036851835506688;783280\
    385651 -50 27036851833409536;5910779996707 -50 27036851829211648;-11221622820391 -49 270368518\
    27118080;11974124139957 -51 27036851825020928;-10776595091387 -51 27036851690803200;5159557957\
    361 -51 27036851623694336;5407925005009 -51 27036851493667328;3623857141031 -49 27036851489476\
    608;-2673651811291 -50 27036851359449600;10223191983891 -49 27036851355258880;8016051146383 -5\
    1 27036847672656384;-1946148716559 -50 27036847672655936;-4821641922075 -51 27036847668461632;\
    -3889157951455 -49 27036847339241472;10623202220785 -51 27036847337144320;12173357235703 -51 2\
    7036847332950016;-2874354917549 -51 27036847332917760;15020255501779 -51 27036847332917312;-16\
    335353221407 -51 27036847328727040;7387666031853 -51 27036847322464256;-7378954723509 -51 2703\
    6847265808896;-8887322945659 -50 27036847265808448;-1780525076219 -49 27036847261618176;-12793\
    944728981 -50 27036847255355392;3036581083963 -48 27036847198700032;-759708168645 -51 27036847\
    198699584;10048421654127 -50 27036847194509312;3090411834227 -49 27036847188246528;-9169846931\
    1 -44 27036847064481856;-6831413203557 -51 27036847054028800;-3600456535651 -50 27036845181239\
    297;-1699761298733 -47 27036845174947841;431520011375 -50 27036845047025664;-9023714584707 -5\
    1 27036845047021576;-18112678396955 -51 27036845040762880;892754103375 -48 27036845040730113;-\
    11632708170475 -51 27034513091592704;6896076634811 -51 27034513087398400;9725106283571 -51 270\
    34513085301248;561638196609 -49 27034513083204096;-9592312195347 -51 27034513079009344;4373321\
    061905 -50 27034513076912640;-560743345761 -47 27034513020321792;12200687013547 -51 2703451301\
    8224640;2730009741983 -51 27034513016127488;-9996770341439 -51 27034513009836032;259228779880\
    3 -51 27034513009803776;5343300392777 -50 27034513007738880;3329012460163 -51 2703451294269491\
    2;-15394201769121 -51 27034512940630016;1884804096249 -50 27034512810573888;-3821706499265 -4\
    9 27034512808477184;-2139778514363 -50 27034512806412288;5952340231109 -51 27034506514956288;-\
    102635736887 -48 27034506510761984;8931668456165 -51 27034506508664832;-5384174817481 -51 2703\
    4506506567680;1532694669449 -51 27034506502344704;11081933963143 -51 27034506498179072;9480398\
    62097 -47 27034506496081920;5203467462123 -51 27034506368126976;6318707444227 -50 270345063618\
    64192;3250083439745 -50 27034506294755328;13206806968651 -51 27034504434581504;-7510705926637 \
    -51 27034504430387200;1643582677913 -50 27034504428290048;12053304922445 -50 27034504426164224;\
    -1753653583491 -51 27034504417804288;8298305192623 -51 27034504359055360;12925128383119 -50 2\
    7034504350695424;-7885477332941 -49 27034504233222656;6877140077395 -51 27034504229028352;2275\
    153810479 -51 27034504226931200;9242906307669 -51 27034504224837632;-10423057395993 -50 270345\
    04224834048;6925760171 -50 27034504220639744;-20300552630073 -51 27034504218542592;-3079977966\
    175 -51 27034504216477696;-24137634814795 -51 27034504216445440;-8115167223631 -51 27034504214\
    348288;-4288589521807 -50 27034504210153984;-15587429480375 -51 27034375585562624;399120827699\
    1 -49 27034375577174016;-9800777245153 -51 27034375570850304;6476246679465 -50 270343755687854\
    08;-7915673703127 -51 27034375436632576;4505330307525 -49 27034375434567680;-10272342089997 -5\
    1 27034375367458816;-4863483707319 -50 27034373505159168;-478884254745 -47 27034373498867712;6\
    086849836687 -50 27034373496770560;9151386238797 -51 27034373490479104;1979527143161 -50 27034\
    373423370240;-10016770620787 -50 27034373303861248;-6200003402011 -51 27034373299666944;618953\
    8470175 -51 27034373297569792;37730822913 -50 27034373295472640;-389235441361 -50 270343732891\
    81184;-28074154966297 -51 27034373289152512;-1182217583907 -51 27034373287084032;-307532488505\
    9 -51 27034373284986880;949682205829 -49 27034373282889728;-936558693319 -51 27034373154934784;\
    4792197669175 -51 27034373148672000;3926662231405 -51 27034356115603456;27353162021 -44 27034\
    356115570752;-966450612871 -51 27034356109279296;10189148634745 -51 27034356107214848;13506823\
    31535 -51 27034356107182144;7446952322465 -51 27034356102987840;-7902925692661 -51 27034355968\
    802816;-37887308165 -44 27034355968770112;-5205336102579 -50 27025923219914816;15215528108349 \
    -51 27025923217817664;10155806946951 -51 27025923215720512;2664710651107 -49 27025923213623304;\
    5718528170621 -51 27025923211526208;-42488167831431 -51 27025923083632640;-35636593939287 -5\
    1 27025923081535488;-2431927850409 -49 27025923077341184;1021760335887 -51 27025923077308480;-\
    13294722901295 -51 27025923073146880;1895407535687 -50 27025922945187848;8932946547049 -50 270\
    25922943090752;-33321522817257 -51 27025922938929152;13516522030599 -51 27025922875981888;-664\
    842221537 -48 27025922871820288;6490237468083 -50 27025714846896128;563322755813 -47 270257148\
    44798976;-9243765490023 -51 27025714842701824;-1454147394761 -50 27025714838507520;-1190733182\
    659 -48 27025714836410368;-8132209130485 -51 27025714769301504;5570589851 -45 2702571471270707\
    2;-22970709513521 -51 27025714710609920;-5197623677853 -51 27025714708512768;-5011213028887 -5\
    1 27025714704318464;-14227902965695 -51 27025714702221312;3732343340619 -51 27025714702192640;\
    26254009457095 -51 27025714700124160;1487248026037 -49 27025714698027008;6214863748809 -51 270\
    25714635083776;3384215912441 -50 27025714630918144;10765086710065 -51 27025714500866048;-12764\
    086647489 -51 27025714496700416;19007891383085 -49 27025712900735488;2539040374509 -49 2702571\
    2896544768;15404466176887 -51 27025712766517760;8504702608011 -51 27025712762327040;1621487365\
    6607 -49 27025712695218176;-3553258764125 -51 27025712565191168;11711040815009 -50 27025712561\
    000448;4695176456531 -51 27025712493891584;-104499195288239 -51 27025712493887552;-15765671249\
    433 -50 27025712489693248;-27645640018413 -51 27025712487596096;-91384984354629 -51 2702571248\
    3401792;-6256997002423 -50 27025712481304640;-397778593287 -45 27025646395850816;-385847969187\
    7 -49 27025646393753664;6635393142583 -51 27025646326644800;508440442341 -45 27025646192427072;\
    -30524738329927 -51 27025646058209344;3248331096401 -51 27025645993230336;19464630697475 -51 \
    27025645991133184;-19131941459499 -51 27025645991100480;4233325465027 -49 27025645989036032;11\
    76473279743 -48 27025645984841728;17165608411543 -50 27025645980647424;9784262548745 -50 27025\
    645978550272;-1378542113979 -50 27025645923991616;16477122480757 -51 27025645911441408;5985138\
    628417 -51 27025645789773888;4141318009619 -50 27025645777223680;-5470795170701 -51 2702564189\
    9560960;823691632823 -51 27025641897460224;-1061265600845 -51 27025641895366656;2560151929266\
    5 -51 27025641891172352;-13071256953269 -51 27025641696133632;233657806719 -46 270256416898457\
    60;-2881829467627 -51 27025641496936448;-10646359786945 -51 27025641494839296;1647066204053 -5\
    0 27025641494807040;-15757813979589 -51 27025641492742144;-10501359941927 -51 2702564148854784\
    0;240359148369 -48 27025641488519168;3786416591311 -50 27025641484353536;-2544259046419 -49 27\
    025641482256384;14886037424755 -51 27025641478062080;-5167060174913 -50 27025641475964928;-253\
    63258596977 -51 27025354203860992;-1384154750147 -49 27025354201759808;2035632288845 -50 27025\
    354197569536;111255477351 -48 27025354130460672;-577443710519 -48 27025353996242944;-163810843\
    71937 -51 27025353731997760;13863169150519 -51 27025353727807488;2087915606481 -47 27023655407\
    976960;-98702662688217 -51 27023655403782656;45317290956525 -51 27023655399588352;187499628139\
    9 -50 27023655273791488;-3187982090507 -51 27023655271694336;101174260579 -50 2702365526959718\
    4;-5264717289923 -49 27023655265402880;16045160117585 -51 27023655265370624;-1909435639825 -4\
    9 27023655263305728;107881359797 -51 27023655261208576;-16495040168709 -51 27023655198261760;1\
    2137091306931 -49 27023655194099712;7519850263285 -51 27023655131152896;1048605056983 -47 2702\
    3655126990848;-13515972914287 -50 27023653059198976;46233928166349 -51 27023653055004672;18488\
    1926413 -48 27023653050781696;-10271963435027 -51 27023653046616064;-4563811856813 -50 2702365\
    3044518912;2058943236751 -50 27023652910301184;511989665373 -51 27023234635403264;365178525753\
    93 -51 27023234631208960;-7472745145291 -51 27023234564100096;1515547837415 -51 27023234496991\
    232;261476106257 -49 27023234429882368;-1731516832953 -47 27023234362773504;6497160337399 -49 \
    27023234232746496;15786763166549 -51 27023234228555776;-812015253441 -48 27023234228552192;443\
    5562753591 -49 27023234226455040;8438271003713 -50 27023234224357888;-7634183747467 -51 270232\
    34222260736;-26469403896577 -51 27023234220163584;3249849931807 -48 27023234215969280;-4539338\
    0730479 -51 27023103504683008;-18407011596191 -50 27023103500488704;-62573637562001 -51 270231\
    03496294400;-63400759516967 -51 27023103429185536;-1069363376313 -49 27023103362076672;4672367\
    172245 -50 27023103303385088;6177686547577 -49 27023103299190784;25696012336479 -50 2702310329\
    4996480;-5986721954331 -49 27023103294967808;48089276059343 -51 27023103292899328;734899246900\
    9 -50 27023103290802176;21714769126455 -50 27023103288705024;-3121663878607 -47 27023103160750\
    080;3198828276217 -48 22518472879644672;-5144030076467 -49 22518472879641088;-20495255967171 -\
    51 22518472879640640;-1293295687909 -51 22518472879640584;-8418639676227 -51 22518472879640577;\
    1079730346821 -51 22518472877547520;-661055900773 -47 22518472877543936;-27207215481423 -51 2\
    2518472877543488;-759618643521 -51 22518472877543432;9367911984691 -51 22518472877543425;-6756\
    894098527 -49 22518472873349632;29042225355711 -51 22518472873346048;-9122576720629 -50 225184\
    72873345600;-8007423774951 -51 22518472873345544;8060180731443 -51 22518472873345537;734879328\
    217 -48 22518472871256064;12738984557329 -51 22518472871252480;-7991349509753 -51 225184728712\
    52032;10655130803851 -51 22518472871251976;3611115581371 -49 22518472871251969;71040039248447 \
    -52 22518472869158912;-10047988201955 -51 22518472869155328;6262627834775 -51 2251847286915488\
    0;13726363743147 -50 22518472869154824;-6651240771447 -51 22518472869154817;1356405519059 -51 \
    22518472734937600;4438448884245 -50 22518472734937152;12922430462361 -50 22518472734937096;136\
    14586684029 -51 22518472734937089"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 8 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ)
    orbit (8 : Fin 302) 8 294 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block344.matrixQ orbit (8 : Fin 302)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (8 : Fin 302) 8 64 230 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (8 : Fin
      302) 72 64 166 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (8 : Fin
      302) 136 64 102 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (8 : Fin
      302) 200 64 38 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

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

end EN.Certificate.ReplayResidualRows.BlockSource344UpperRows008Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource344UpperRows009Count001



open ReplayOrbitCoefficients.Generated.UpperBlock344

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock344.termSlice 9 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "152636654925177 -52 1807;37863797\
    17011 -50 1808;16707025751455 -51 1809;111881284586257 -51 1810;1752722836911 -51 1811;8720462\
    6481555 -51 1812;6480364748825 -51 1813;43421794024145 -51 1814;9093021618431 -49 1815;-114247\
    76163427 -48 1816;-11021140789611 -51 1817;185763367589 -46 1818;2040151110893 -48 1819;-56961\
    962288713 -51 1820;1281370529493 -47 1821;-16412929615867 -50 1822;-19667776715327 -51 1823;28\
    289509911073 -50 1824;-21921495353441 -50 1825;-7838323979129 -49 1826;-14329503830699 -50 182\
    7;11174136769 -51 1828;-140091369603 -41 1829;-2246477935411 -49 1830;1748854845437 -49 1831;-\
    23788121687111 -51 1832;2142846274049 -50 1833;17171918252733 -50 1834;9180927440413 -51 1835;\
    1036472465243 -50 1836;-38174165995865 -51 1837;3574847839363 -50 1838;9876056106199 -49 1839;\
    12246625678189 -51 1840;124309185973977 -51 1841;-1157102341981 -48 1842;3986646499465 -50 184\
    3;-3218996384875 -48 1844;14110796028125 -51 1845;-14056180966067 -49 1846;15273377995355 -50 \
    1847;-9755649326753 -49 1848;-15325358394225 -50 1849;-2809766359363 -49 1850;16475324618703 -\
    51 1851;-30334774479761 -51 1852;10371952473739 -51 1853;-13670269980337 -51 1854;-15968880275\
    293 -51 1855;18110647616215 -51 1856;-12260574600937 -47 1857;-72344300325567 -50 1858;1158274\
    9604549 -50 1859;28268187771873 -51 1860;-557720360721 -48 1861;29943444924093 -51 1862;-67034\
    89678519 -50 1863;-6003984287725 -50 1864;7033650043161 -50 1865;-9087243527923 -49 1866;75542\
    99260091 -50 1867;6851038840925 -49 1868;-3451882934149 -51 1869;-3091322175135 -49 1870"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (9 : Fin 302) 9 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (9 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (9 : Fin 302)) 4503599627370496 true 9 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-677054845775 -49 1871;-423328220\
    6331 -50 1872;-4238193342971 -50 1873;-30790304032327 -51 1874;-12341082796633 -49 1875;368348\
    69409607 -51 1876;43946840502041 -51 1877;59418025100895 -51 1878;55488879208613 -51 1879;3078\
    110384819 -50 1880;47562250263943 -50 1881;-29632375081017 -51 1882;17369207023183 -50 1883;-1\
    967112975075 -51 1884;15511756878363 -50 1885;-43584024405623 -51 1886;-8875312572633 -50 1887;\
    15698526164391 -51 1888;8824830429617 -49 1889;-2109734039879 -50 1890;-2604744134451 -51 189\
    1;-4175668497627 -50 1892;-4735218089147 -49 1893;-8286732410803 -51 1894;127060426669 -45 189\
    5;-30155294934943 -51 1896;6445692565043 -50 1897;82073422516575 -51 1898;573579154151 -45 189\
    9;-66251931314975 -51 1900;-7939222926921 -49 1901;-70735959088281 -51 1902;-231178168028569 -\
    51 1903;-80468368018309 -50 1904;28418810061905 -51 1905;27196236154081 -51 1906;-309741062223\
    7 -51 1907;-22101335645839 -51 1908;25646305313209 -51 1909;-1346732943269 -48 1910;2323595381\
    4175 -51 1911;-3275726113593 -50 1912;-12301036105377 -51 1913;21201690464049 -51 1914;6459254\
    479829 -49 1915;12370704617767 -51 1916;3440070972609 -49 1917;-8874791930627 -50 1918;-685535\
    1093287 -51 1919;-8797188607661 -49 1920;-2564741273223 -47 1921;-12686249073 -44 1922;-401142\
    8681829 -51 1923;-1543814605711 -48 1924;-1674048443561 -50 1925;-19477241858097 -51 1926;2645\
    6612626361 -51 1927;-1041427468989 -48 1928;-27759875395223 -51 1929;18442919056425 -51 1930;1\
    8197948066237 -51 1931;-5167068774745 -50 1932;30868176494151 -51 1933;-572065597081 -51 1934"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (9 : Fin 302) 73 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (9 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (9 : Fin 302)) 4503599627370496 true 73 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "217437481149 -47 1935;-3757807322\
    3311 -51 1936;-2195481799069 -50 1937;6925752574433 -50 1938;-18305993096849 -50 1939;21497290\
    47303 -48 1940;4813877924311 -48 1941;6480484985585 -51 1942;17242605026419 -51 1943;794956889\
    7329 -50 1944;-12226062217817 -51 1945;32250323947487 -51 1946;1318592049113 -50 1947;10488812\
    637571 -50 1948;-23809297419559 -51 1949;7457051651495 -50 1950;-5129450353851 -50 1951;152819\
    92869121 -50 1952;9526519237753 -49 1953;3083058944073 -49 1954;34523387574119 -51 1955;-12035\
    52580223 -50 1956;-15774540793369 -51 1957;3057015402167 -50 1958;-15763074217403 -51 1959;-11\
    037812952925 -49 1960;-43356111738639 -50 1961;-47185867105887 -51 1962;45424426705389 -51 196\
    3;4664415121289 -47 1964;6216324376871 -51 1965;1908983884145 -46 1966;21912597169297 -51 1967;\
    2156310527611 -47 1968;-22954573692907 -50 1969;11735735216883 -50 1970;7606659334685 -51 197\
    1;-9357405523785 -51 1972;26272596557785 -51 1973;-3595922503457 -50 1974;28189334242411 -51 1\
    975;-46652019958335 -51 1976;-6864630327653 -48 1977;-36505016546593 -51 1978;-2468832022771 -\
    49 1979;-6041574436095 -49 1980;7177130347769 -50 1981;992104752211 -48 1982;-5818027173705 -5\
    1 1983;-990426162231 -49 1984;11123791545015 -51 1985;26969646861603 -50 1986;-47801429093539 \
    -51 1987;40097940673831 -50 1988;27201792598173 -49 1989;23674901016719 -50 1990;4250384251495\
    9 -51 1991;6458168764445 -49 1992;-87619107407633 -51 1993;2690269306767 -46 1994;375672549728\
    15 -50 1995;-32733811443645 -51 1996;526188730477 -48 1997;204452968405 -51 1998"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (9 : Fin 302) 137 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (9 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (9 : Fin 302)) 4503599627370496 true 137 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-65668741318129 -51 1999;-3203007\
    8825929 -51 2000;-12526909712421 -49 2001;-136184429083983 -51 2002;-5064090618527 -49 2003;-9\
    812696131535 -49 2004;-1532165375191 -51 2005;537873562335 -45 2006;7577550218305 -50 2007;342\
    75186789557 -51 2008;3278614029235 -51 2009;18506577532827 -51 2010;2607301805349 -51 2011;119\
    98029486579 -51 2012;3357540686205 -48 2013;5399314902867 -51 2014;-13399528908735 -51 2015;-9\
    58271268457 -47 2016;1739833903381 -47 2017;1156894905867 -48 2018;1833684114459 -48 2019;1368\
    1300235043 -51 2020;50198322804993 -51 2021;2681757290499 -49 2022;-3313274452813 -49 2023;960\
    4776013087 -50 2024;3842903221099 -50 2025;3468441723587 -50 2026;84414372368025 -51 2027;-931\
    5970272019 -50 2028;-139245804450533 -51 2029;10329990716473 -49 2030;-55318482562375 -50 2031;\
    -31741975470995 -51 2032;5922520306627 -50 2033;-944985929031 -50 2034;15364347741 -45 2035;-\
    6235994858415 -51 2036;-3391212773069 -51 2037;-2369645430339 -49 2038;-15184410257627 -51 203\
    9;-51506022375303 -51 2040;-20865026670981 -51 2041;2287042436525 -47 2042;2340016900169 -50 2\
    043;-50759768681169 -51 2044;8870246951957 -50 2045;-27385185512281 -51 2046;-78275590113443 -\
    51 2047;-9788887068953 -51 2048;-13430345571829 -51 2049;3827593907557 -49 2050;936588704573 -\
    46 2051;23149562504985 -51 2052;4175594530665 -51 2053;-4601231775193 -51 2054;8105780728945 -\
    50 2055;4488287459813 -51 2056;39605473708877 -51 2057;-811447233313 -50 2058;-590879903479 -5\
    0 2059;26244738838457 -51 2060;-27062564152995 -51 2061;8345742088523 -51 2062"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (9 : Fin 302) 201 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (9 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (9 : Fin 302)) 4503599627370496 true 201 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "1730567743117 -50 2063;-263325269\
    80507 -51 2064;15943565808659 -50 2065;19824453126271 -51 2066;1930152997143 -49 2067;-2434042\
    61903 -47 2068;4040317786337 -49 2069;11310826994411 -50 2070;-24690380175643 -51 2071;-163870\
    19506659 -51 2072;-1314786160185 -51 2073;-10353097708865 -51 2074;11086677918535 -50 2075;125\
    8950986025 -49 2076;-17892533443391 -51 2077;-10415560284027 -50 2078;1848873889539 -48 2079;-\
    10567087751175 -51 2080;36170204953 -50 2081;2251932977193 -51 2082;-5224784805019 -50 2083;-7\
    529072340369 -51 2084;23205207761063 -51 2085;919294117567 -51 2086;24268514927111 -51 2087;66\
    47844591547 -50 2088;-1036017499573 -47 2089;1692660499821 -48 2090;-37649680748897 -51 2091;2\
    3253386117741 -50 2092;-8324032103351 -51 2093;-8383273462069 -50 2094;9762705655253 -51 2095;\
    -16558679824237 -51 2096;1155713299771 -48 2097;14542249434327 -50 2098;-9416357658381 -50 209\
    9"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (9 : Fin 302) 265 37 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (9 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (9 : Fin 302)) 4503599627370496 true 265 37 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-16558679824237 -51 46005519;-83832734620\
    69 -50 46005517;-8324032103351 -51 46005515;-37649680748897 -51 46005513;1692660499821 -48 460\
    05512;-1036017499573 -47 46005448;-9416357658381 -50 46005384;14542249434327 -50 46005352;1155\
    713299771 -48 46005320;9762705655253 -51 46005288;23253386117741 -50 46005256;23205207761063 -\
    51 46004495;-5224784805019 -50 46004493;2251932977193 -51 46004491;36170204953 -50 46004489;-1\
    0567087751175 -51 46004488;1848873889539 -48 46004424;6647844591547 -50 46004360;2426851492711\
    1 -51 46004328;919294117567 -51 46004296;-7529072340369 -51 46004264;-10353097708865 -51 46003\
    343;11086677918535 -50 46003341;-1314786160185 -51 46003339;-10415560284027 -50 46003336;11310\
    826994411 -50 46003332;-17892533443391 -51 46003304;-24690380175643 -51 46003300;125895098602\
    5 -49 46003272;4040317786337 -49 46003268;-16387019506659 -51 46003204;-26332526980507 -51 460\
    02319;15943565808659 -50 46002317;1730567743117 -50 46002315;-243404261903 -47 46002312;-27062\
    564152995 -51 46002308;1930152997143 -49 46002280;8345742088523 -51 46002276;19824453126271 -5\
    1 46002248;26244738838457 -51 46002244;39605473708877 -51 46001263;8105780728945 -50 46001261;\
    -4601231775193 -51 46001259;-590879903479 -50 46001257;-811447233313 -50 46001256;231495625049\
    85 -51 46001252;936588704573 -46 46001251;4488287459813 -51 46001192;3827593907557 -49 4600118\
    7;4175594530665 -51 46001155;-78275590113443 -51 46000239;8870246951957 -50 46000237;-50759768\
    681169 -51 46000235;-13430345571829 -51 46000233;-9788887068953 -51 46000232;2340016900169 -5\
    0 46000228;2287042436525 -47 46000227;-27385185512281 -51 46000168;-20865026670981 -51 4600016\
    3;-2369645430339 -49 45935727;-3391212773069 -51 45935725;-6235994858415 -51 45935723;-5150602\
    2375303 -51 45935721;-15184410257627 -51 45935720;-944985929031 -50 45935716;5922520306627 -5\
    0 45935715;-31741975470995 -51 45935651;15364347741 -45 45935619;-139245804450533 -51 45934703;\
    -9315970272019 -50 45934701;84414372368025 -51 45934699;-55318482562375 -50 45934697;10329990\
    716473 -49 45934696;3468441723587 -50 45934692;3842903221099 -50 45934691;9604776013087 -50 45\
    934627;1833684114459 -48 45610127;50198322804993 -51 45610125;1156894905867 -48 45610123;-3313\
    274452813 -49 45610120;13681300235043 -51 45610119;2681757290499 -49 45610118;-13399528908735 \
    -51 45610116;-958271268457 -47 45610084;5399314902867 -51 45610052;1739833903381 -47 45609988;\
    3278614029235 -51 45609103;2607301805349 -51 45609101;34275186789557 -51 45609099;335754068620\
    5 -48 45609096;18506577532827 -51 45609095;11998029486579 -51 45609094;537873562335 -45 456090\
    92;7577550218305 -50 45609060;-1532165375191 -51 45609028;1318592049113 -50 45608047;-12226062\
    217817 -51 45608045;7949568897329 -50 45608043;-23809297419559 -51 45608040;10488812637571 -5\
    0 45608039;32250323947487 -51 45608038;6480484985585 -51 45608036;4813877924311 -48 45608035;2\
    149729047303 -48 45607971;17242605026419 -51 45607939;-2195481799069 -50 45607023;21743748114\
    9 -47 45607021;-572065597081 -51 45607019;-18305993096849 -50 45607016;6925752574433 -50 45607\
    015;-37578073223311 -51 45607014;30868176494151 -51 45607012;-5167068774745 -50 45607011;18197\
    948066237 -51 45606947;-990426162231 -49 45544591;26969646861603 -50 45544589;-5818027173705 -\
    51 45544587;-47801429093539 -51 45544584;11123791545015 -51 45544583;-6041574436095 -49 455445\
    80;7177130347769 -50 45544548;-2468832022771 -49 45544516;992104752211 -48 45544452;2818933424\
    2411 -51 45543567;-6864630327653 -48 45543565;-3595922503457 -50 45543563;-36505016546593 -51 \
    45543560;-46652019958335 -51 45543559;-9357405523785 -51 45543556;26272596557785 -51 45543524;\
    7606659334685 -51 45543492;-1041427468989 -48 45542511;26456612626361 -51 45542509;-1947724185\
    8097 -51 45542507;18442919056425 -51 45542504;-27759875395223 -51 45542503;-1543814605711 -48 \
    45542500;-4011428681829 -51 45542499;-12686249073 -44 45542435;-1674048443561 -50 45542403;-68\
    55351093287 -51 45541487;-8874791930627 -50 45541485;3440070972609 -49 45541483;-256474127322\
    3 -47 45541480;-8797188607661 -49 45541479;12370704617767 -51 45541476;6459254479829 -49 45541\
    475;21201690464049 -51 45541411;-12526909712421 -49 45479055;-136184429083983 -51 45479053;-32\
    030078825929 -51 45479051;-9812696131535 -49 45479048;-5064090618527 -49 45479046;52618873047\
    7 -48 45479044;204452968405 -51 45479012;-32733811443645 -51 45478980;-65668741318129 -51 4547\
    8916;6458168764445 -49 45478031;-87619107407633 -51 45478029;42503842514959 -51 45478027;37567\
    254972815 -50 45478024;2690269306767 -46 45478022;27201792598173 -49 45478020;23674901016719 -\
    50 45477957;40097940673831 -50 45477956;-3275726113593 -50 45472847;-12301036105377 -51 454728\
    43;-1346732943269 -48 45472842;25646305313209 -51 45472840;23235953814175 -51 45472838;-309741\
    0622237 -51 45472837;27196236154081 -51 45472834;-22101335645839 -51 45472802;28418810061905 -\
    51 45472770;-231178168028569 -51 45470799;-80468368018309 -50 45470795;-7939222926921 -49 4547\
    0794;-66251931314975 -51 45470792;-70735959088281 -51 45470790;573579154151 -45 45470789;82073\
    422516575 -51 45470786;6445692565043 -50 45470722;2156310527611 -47 45413519;-22954573692907 -\
    50 45413517;21912597169297 -51 45413515;11735735216883 -50 45413512;4664415121289 -47 45413508;\
    6216324376871 -51 45413476;45424426705389 -51 45413444;1908983884145 -46 45413380;-1576307421\
    7403 -51 45412495;-43356111738639 -50 45412493;-15774540793369 -51 45412491;-47185867105887 -5\
    1 45412488;9526519237753 -49 45412484;34523387574119 -51 45412421;-5129450353851 -50 45412420;\
    127060426669 -45 45407311;-30155294934943 -51 45407307;-8286732410803 -51 45407306;-4735218089\
    147 -49 45407304;-2604744134451 -51 45407301;-2109734039879 -50 45407298;-4175668497627 -50 45\
    407266;8824830429617 -49 45407234;-8875312572633 -50 45405263;15698526164391 -51 45405259;1551\
    1756878363 -50 45405258;17369207023183 -50 45405256;47562250263943 -50 45405253;5548887920861\
    3 -51 45405250;43946840502041 -51 45405186;-30790304032327 -51 45345903;-4233282206331 -50 453\
    45898;-1627267205301 -46 45345895;-4238193342971 -50 45345894;-3451882934149 -51 45345892;6851\
    038840925 -49 45345891;1371654909821 -50 45345795;7033650043161 -50 45343855;-9087243527923 -4\
    9 45343851;-6703489678519 -50 45343850;29943444924093 -51 45343847;-6003984287725 -50 45343846;\
    -557720360721 -48 45343845;28268187771873 -51 45343843;11582749604549 -50 45343747;-165586798\
    24237 -51 45083759;-8383273462069 -50 45083757;-8324032103351 -51 45083755;-9416357658381 -50 \
    45083753;14542249434327 -50 45083752;1155713299771 -48 45083751;9762705655253 -51 45083750;-37\
    649680748897 -51 45083748;1692660499821 -48 45083747;-1036017499573 -47 45083683;2325338611774\
    1 -50 45083651;23205207761063 -51 45082735;-5224784805019 -50 45082733;2251932977193 -51 45082\
    731;6647844591547 -50 45082729;24268514927111 -51 45082728;919294117567 -51 45082727;-75290723\
    40369 -51 45082726;36170204953 -50 45082724;-10567087751175 -51 45082723;1848873889539 -48 450\
    82659;-10353097708865 -51 44954767;11086677918535 -50 44954765;-1314786160185 -51 44954763;-17\
    892533443391 -51 44954761;-10415560284027 -50 44954760;1258950986025 -49 44954758;113108269944\
    11 -50 44954756;-24690380175643 -51 44954724;4040317786337 -49 44954692;-16387019506659 -51 44\
    954628;-26332526980507 -51 44953743;19803871802945 -50 44953737;-216666352107 -50 44953736;198\
    24453126271 -51 44953734;-27062564152995 -51 44953732;8647620231745 -49 44953668;3960547370887\
    7 -51 44948559;-590879903479 -50 44948557;-811447233313 -50 44948555;8105780728945 -50 4494855\
    3;-4601231775193 -51 44948552;4488287459813 -51 44948550;23149562504985 -51 44948548;936588704\
    573 -46 44948546;4175594530665 -51 44948514;3827593907557 -49 44948482;-78275590113443 -51 449\
    46511;-13430345571829 -51 44946509;-9788887068953 -51 44946507;8870246951957 -50 44946505;-507\
    59768681169 -51 44946504;-27385185512281 -51 44946502;2340016900169 -50 44946500;228704243652\
    5 -47 44946498;-20865026670981 -51 44946434;-51506022375303 -51 44874767;-6235994858415 -51 44\
    874765;-3391212773069 -51 44874763;-2369645430339 -49 44874761;-15184410257627 -51 44874760;15\
    364347741 -45 44874755;-944985929031 -50 44874754;-31741975470995 -51 44874753;5922520306627 -\
    50 44874752;-26222592756725 -51 44866573;-9315970272019 -50 44866571;-97925841584641 -51 44866\
    568;6536608868337 -49 44866561;3842903221099 -50 44866560;18110647616215 -51 43251885;-1226057\
    4600937 -47 43251882;-160657480926427 -51 43251878;-30334774479761 -51 43251877;1037195247373\
    9 -51 43251813;1402527319183 -50 43251749;-38174165995865 -51 43248751;9180927440413 -51 43248\
    746;17171918252733 -50 43248743;1036472465243 -50 43248742;-23788121687111 -51 43248741;174885\
    4845437 -49 43248739;2142846274049 -50 43248675;-2246477935411 -49 43248643;15273377995355 -5\
    0 43247789;-15325358394225 -50 43247786;-2809766359363 -49 43247783;14110796028125 -51 4324778\
    2;124309185973977 -51 43247781;3986646499465 -50 43247749;9876056106199 -49 43247653;-14009136\
    9603 -41 43246703;-7838323979129 -49 43246698;28289509911073 -50 43246695;-14329503830699 -50 \
    43246694;-16412929615867 -50 43246693;-56961962288713 -51 43246691;185763367589 -46 43246595;-\
    11424776163427 -48 43119757;43421794024145 -51 43119754;87204626481555 -51 43119750;1670702575\
    1455 -51 43119749;152636654925177 -52 43119748;111881284586257 -51 43119684;354093776105 -49 4\
    0630412;13681300235043 -51 40630411;50198322804993 -51 40630409;4995547102233 -49 40630406;-13\
    399528908735 -51 40630404;-958271268457 -47 40630372;33236657356963 -51 40630308;131859204911\
    3 -50 40627311;-23809297419559 -51 40627308;10488812637571 -50 40627307;-12226062217817 -51 40\
    627305;7949568897329 -50 40627303;32250323947487 -51 40627302;6480484985585 -51 40627300;48138\
    77924311 -48 40627299;17242605026419 -51 40627235;2149729047303 -48 40627203;3357540686205 -4\
    8 40626319;3278614029235 -51 40626316;18506577532827 -51 40626315;2607301805349 -51 40626313;1\
    1998029486579 -51 40626311;34275186789557 -51 40626310;537873562335 -45 40626308;757755021830\
    5 -50 40626276;-1532165375191 -51 40626212;-10250737447959 -49 40625260;6925752574433 -50 4062\
    5259;217437481149 -47 40625257;-4768767352549 -48 40625254;30868176494151 -51 40625252;-516706\
    8774745 -50 40625251;18197948066237 -51 40625155;-47801429093539 -51 40499343;7162086896091 -5\
    1 40499339;26969646861603 -50 40499337;-5818027173705 -51 40499334;-6041574436095 -49 40499332;\
    11145549356613 -50 40499268;-2468832022771 -49 40499236;18442919056425 -51 40498255;-27759875\
    395223 -51 40498252;-1041427468989 -48 40498251;26456612626361 -51 40498249;-19477241858097 -5\
    1 40498246;-1543814605711 -48 40498244;-1674048443561 -50 40498243;-4011428681829 -51 40498242;\
    -12686249073 -44 40498178;-36505016546593 -51 40491151;-46652019958335 -51 40491148;281893342\
    42411 -51 40491147;-6864630327653 -48 40491145;-3595922503457 -50 40491142;-9357405523785 -51 \
    40491140;26272596557785 -51 40491076;7606659334685 -51 40491044;-2564741273223 -47 40490063;-8\
    797188607661 -49 40490060;-6855351093287 -51 40490059;-8874791930627 -50 40490057;344007097260\
    9 -49 40490054;12370704617767 -51 40490052;6459254479829 -49 40490050;21201690464049 -51 40489\
    986;-5584901460989 -47 7272587;-136184429083983 -51 7272585;-52286441300037 -51 7272583;526188\
    730477 -48 7272580;-49201276380887 -50 7272516;204452968405 -51 7272484;-3275726113593 -50 726\
    5324;-12301036105377 -51 7265323;-1346732943269 -48 7265321;25646305313209 -51 7265320;2323595\
    3814175 -51 7265319;-3097410622237 -51 7265316;-22101335645839 -51 7265314;27196236154081 -51 \
    7265313;28418810061905 -51 7265281;37567254972815 -50 7264396;6458168764445 -49 7264395;-87619\
    107407633 -51 7264393;2690269306767 -46 7264392;42503842514959 -51 7264391;27201792598173 -49 \
    7264388;40097940673831 -50 7264324;23674901016719 -50 7264292;-392114904065187 -51 7261227;-79\
    39222926921 -49 7261225;-17123486300407 -48 7261223;573579154151 -45 7261220;82073422516575 -5\
    1 7261217;6445692565043 -50 7261185;-30790304032327 -51 7074924;-12341082796633 -49 7074923;-4\
    233282206331 -50 7074921;-4238193342971 -50 7074919;-677054845775 -49 7074918;-3451882934149 -\
    51 7074916;6851038840925 -49 7074915;-3091322175135 -49 7074883;7554299260091 -50 7074819;7033\
    650043161 -50 7070828;-9087243527923 -49 7070827;-6703489678519 -50 7070825;-6003984287725 -5\
    0 7070823;29943444924093 -51 7070822;-557720360721 -48 7070820;28268187771873 -51 7070819;1158\
    2749604549 -50 7070723;-22954573692907 -50 7009388;21912597169297 -51 7009387;11735735216883 -\
    50 7009385;2156310527611 -47 7009383;1908983884145 -46 7009380;4664415121289 -47 7009379;45424\
    426705389 -51 7009347;6216324376871 -51 7009283;-8286732410803 -51 7007244;-4735218089147 -49 \
    7007243;-30155294934943 -51 7007241;127060426669 -45 7007239;-4175668497627 -50 7007236;-26047\
    44134451 -51 7007235;8824830429617 -49 7007233;-2109734039879 -50 7007232;-43356111738639 -50 \
    6993004;-15774540793369 -51 6993003;-47185867105887 -51 6993001;-15763074217403 -51 6992999;95\
    26519237753 -49 6992995;-5129450353851 -50 6992963;34523387574119 -51 6992899;15511756878363 -\
    50 6990860;17369207023183 -50 6990859;15698526164391 -51 6990857;-8875312572633 -50 6990855;47\
    562250263943 -50 6990851;43946840502041 -51 6990849;55488879208613 -51 6990848;18110647616215 \
    -51 3012715;-72344300325567 -50 3012713;-12260574600937 -47 3012712;-15968880275293 -51 301271\
    0;-13670269980337 -51 3012708;-30334774479761 -51 3012707;10371952473739 -51 3012675;164753246\
    18703 -51 3012643;-38174165995865 -51 3011659;11253872370899 -51 3011656;17171918252733 -50 30\
    11654;-19502429139013 -51 3011651;1748854845437 -49 3011650;-2246477935411 -49 3011586;1527337\
    7995355 -50 2996331;-2809766359363 -49 2996329;-15325358394225 -50 2996328;14110796028125 -51 \
    2996326;124309185973977 -51 2996323;3986646499465 -50 2996291;9876056106199 -49 2996259;-14009\
    1369603 -41 2995275;-14329503830699 -50 2995273;-7838323979129 -49 2995272;28289509911073 -50 \
    2995270;-16412929615867 -50 2995267;-56961962288713 -51 2995266;185763367589 -46 2995202;-1142\
    4776163427 -48 2487371;43421794024145 -51 2487368;87204626481555 -51 2487366;111881284586257 -\
    51 2487364;16707025751455 -51 2487363;152636654925177 -52 2487362;9093021618431 -49 2702310330\
    3385088;11174136769 -51 27023103303356416;-9755649326753 -49 27023103303352832;-4358402440562\
    3 -51 27023103303352384;-11037812952925 -49 27023103303352328;6480364748825 -51 27023103299190\
    784;-21921495353441 -50 27023103299162112;-14056180966067 -49 27023103299158528;-196711297507\
    5 -51 27023103299158080;3057015402167 -50 27023103299158024;1752722836911 -51 2702310329499648\
    0;-19667776715327 -51 27023103294967808;-3218996384875 -48 27023103294964224;-29632375081017 -\
    51 27023103294963776;-1203552580223 -50 27023103294963720;3786379717011 -50 27023103290802176;\
    1281370529493 -47 27023103290773504;-1157102341981 -48 27023103290769920;3078110384819 -50 270\
    23103290769472;3083058944073 -49 27023103290769416;2040151110893 -48 27023103288676352;1224662\
    5678189 -51 27023103288672768;59418025100895 -51 27023103288672320;15281992869121 -50 27023103\
    288672264;-11021140789611 -51 27023103154458624;3574847839363 -50 27023103154455040;3683486940\
    9607 -51 27023103154454592;7457051651495 -50 27023103154454536"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 9 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ)
    orbit (9 : Fin 302) 9 293 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block344.matrixQ orbit (9 : Fin 302)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (9 : Fin 302) 9 64 229 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (9 : Fin
      302) 73 64 165 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (9 : Fin
      302) 137 64 101 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (9 : Fin
      302) 201 64 37 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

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

end EN.Certificate.ReplayResidualRows.BlockSource344UpperRows009Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource344UpperRows010Count001



open ReplayOrbitCoefficients.Generated.UpperBlock344

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock344.termSlice 10 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "22898882187125 -51 2100;-33215486\
    63553 -51 2101;-13928605685459 -51 2102;-1673614786961 -51 2103;-9863023079879 -51 2104;-13594\
    205525145 -51 2105;16996069493891 -51 2106;-3252989122969 -50 2107;15088234317999 -51 2108;-49\
    57387914615 -50 2109;-18375842544563 -51 2110;-8343466029399 -51 2111;-3100615537405 -51 2112;\
    -1527452806759 -50 2113;211807815753 -50 2114;12663527898437 -51 2115;-20502204663753 -50 2116;\
    -370038007893 -50 2117;-8880912067229 -51 2118;-6715071339491 -49 2119;6439924545153 -51 2120;\
    -812787511641 -47 2121;1122073901475 -51 2122;-1449577084551 -49 2123;11589014901737 -51 2124;\
    463544597397 -49 2125;-246299228171 -48 2126;7402265529713 -51 2127;5482246829261 -51 2128;13\
    31197274439 -50 2129;16485763930383 -51 2130;-4016325597779 -49 2131;-4539399925523 -49 2132;3\
    941886203327 -50 2133;4841985072083 -51 2134;18693566497463 -51 2135;-2373341454605 -50 2136;-\
    1154430924463 -49 2137;10194071638553 -51 2138;-15121732296715 -51 2139;-1938307466523 -49 214\
    0;-7208389123695 -50 2141;2855819936569 -50 2142;25783023953527 -51 2143;5340305027003 -50 214\
    4;9813722364839 -51 2145;23582535405037 -51 2146;2560356788265 -50 2147;-339960547679 -47 2148;\
    14403843354379 -50 2149;13863894378765 -50 2150;1111628292111 -51 2151;3488377906101 -50 2152;\
    -14134469475989 -51 2153;-13847036979497 -51 2154;-13151504245589 -51 2155;927844218989 -47 2\
    156;-51770710353 -44 2157;873770771361 -51 2158;-6284902295381 -51 2159;-10141030656403 -51 21\
    60;-4880574229871 -49 2161;-5140885348423 -50 2162;-1775309708085 -50 2163"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (10 : Fin 302) 10 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (10 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (10 : Fin 302)) 4503599627370496 true 10 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-3985904647659 -50 2164;-69194587\
    33275 -51 2165;9309172481217 -50 2166;5527472224531 -51 2167;-15405565548447 -51 2168;-1133394\
    0783791 -50 2169;1117496359989 -48 2170;2036927981125 -48 2171;1212840996159 -50 2172;-1771498\
    1189335 -50 2173;1871838733139 -48 2174;-22423266408539 -51 2175;-2493632201045 -50 2176;24692\
    72132327 -49 2177;6387249342653 -51 2178;-7674879043059 -51 2179;7948237024769 -51 2180;136393\
    76003567 -51 2181;68199752057 -45 2182;840547461881 -49 2183;2012265466775 -49 2184;-609947765\
    9275 -51 2185;-123828106567 -50 2186;2605257469393 -50 2187;-5283633951119 -51 2188;-507465158\
    8609 -50 2189;9877245600077 -51 2190;1639841786369 -50 2191;-1180490631651 -51 2192;2318833623\
    651 -51 2193;96710362439 -50 2194;8729770113033 -49 2195;28656044005027 -51 2196;1062618243337\
    3 -51 2197;1163519255657 -48 2198;3412094698285 -49 2199;3693066567307 -51 2200;-504773254919 \
    -51 2201;-4373768203251 -49 2202;679693939835 -51 2203;10343500102185 -51 2204;16653132199643 \
    -51 2205;-6665328063815 -50 2206;2602014311101 -51 2207;10404820552119 -51 2208;-700176437878\
    1 -51 2209;-10371009475181 -51 2210;-1464069509485 -51 2211;1720271484661 -50 2212;-1145222513\
    011 -51 2213;-3999047245527 -51 2214;2805515031665 -49 2215;16472864728075 -51 2216;-173648932\
    7089 -49 2217;217082225805 -46 2218;-80367928141 -50 2219;11681922786395 -51 2220;262132173890\
    9 -48 2221;4626990812439 -50 2222;6827839461799 -51 2223;-8111726455689 -50 2224;126831991887\
    9 -51 2225;393615138339 -50 2226;320258874275 -51 2227"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (10 : Fin 302) 74 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (10 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (10 : Fin 302)) 4503599627370496 true 74 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "3445578567315 -51 2228;1074888763\
    5471 -51 2229;-2285146101347 -48 2230;10728724796799 -51 2231;94553805123 -46 2232;17624969695\
    43 -49 2233;-757310360625 -51 2234;-16303602825 -46 2235;80819402289 -51 2236;1271842766253 -5\
    0 2237;4020594206213 -51 2238;-10354528010207 -51 2239;-4088520964939 -51 2240;745648729715 -5\
    1 2241;14584955543691 -51 2242;-11276189141689 -51 2243;1438129664395 -51 2244;-7130645393969 \
    -50 2245;2197279191047 -50 2246;1835354568737 -51 2247;12608187521291 -51 2248;-1156182163379 \
    -47 2249;-2533525156647 -49 2250;-102696749059 -49 2251;185329064289 -51 2252;5489743620225 -5\
    0 2253;-675386557667 -51 2254;2891897757165 -51 2255;-974824472839 -51 2256;3067149423421 -51 \
    2257;9215945081607 -50 2258;5750631738487 -51 2259;11789193927931 -50 2260;-1312146841041 -50 \
    2261;5348986100993 -51 2262;-3086159731333 -51 2263;-53057045531 -46 2264;-423458652613 -49 22\
    65;-3308562843579 -48 2266;9478143820531 -51 2267;2732358185941 -50 2268;-14422330028089 -51 2\
    269;12582756503725 -51 2270;171420457859 -45 2271;-6039372360417 -51 2272;-3177155829625 -50 2\
    273;10250821807177 -51 2274;868721588635 -50 2275;-5698645851379 -51 2276;-1538062789903 -49 2\
    277;-13964579429467 -51 2278;-1088991941749 -51 2279;-15380894388061 -51 2280;-1000875984107 -\
    48 2281;-5412384145915 -50 2282;999642025091 -51 2283;-7755035394765 -51 2284;19817055129301 -\
    50 2285;-1791362811279 -50 2286;-2383852749585 -49 2287;-2052095362457 -50 2288;537698255073 -\
    51 2289;-580106544815 -50 2290;751631629717 -50 2291"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (10 : Fin 302) 138 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (10 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (10 : Fin 302)) 4503599627370496 true 138 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-2325733897349 -50 2292;-95845592\
    18185 -50 2293;188827959383 -48 2294;1599709560713 -48 2295;-9050422444837 -50 2296;-158239748\
    5961 -50 2297;6309259144909 -50 2298;2281325783129 -51 2299;-3284766905881 -49 2300;-470350153\
    6599 -50 2301;9769552702027 -51 2302;24940464061831 -51 2303;1291264078373 -49 2304;-881511029\
    4069 -51 2305;2201530826871 -51 2306;6666504667543 -50 2307;-510380761487 -46 2308;-3506144783\
    115 -50 2309;1199670161425 -48 2310;-675407391905 -47 2311;-2830799898037 -49 2312;-2898917841\
    097 -50 2313;12657512696007 -51 2314;3255341924759 -51 2315;-16601065108193 -50 2316;-73039145\
    7529 -49 2317;-2678022930223 -51 2318;-24051275779803 -51 2319;1693720037713 -51 2320;-4931727\
    123547 -49 2321;-9464558027373 -51 2322;-1779003559531 -51 2323;-2352313509145 -51 2324;-16374\
    1149185 -47 2325;69007024501 -47 2326;-22556169574323 -51 2327;-1495630473989 -48 2328;-720229\
    172317 -51 2329;-1376945198969 -50 2330;-11413399878711 -51 2331;-5279170047767 -51 2332;87885\
    1691737 -48 2333;13849549002167 -51 2334;2368355471935 -51 2335;10629503166483 -51 2336;-69665\
    18938357 -50 2337;4937567678995 -50 2338;17681172012565 -51 2339;6479605513795 -50 2340;-46255\
    6346199 -50 2341;4824360105605 -51 2342;3436843159607 -51 2343;2119521533541 -51 2344;-1335048\
    7457829 -51 2345;389710550887 -47 2346;77599745207 -51 2347;1695184046415 -51 2348;-8334215397\
    73 -51 2349;-11606030775849 -51 2350;-4913709904911 -50 2351;8088140579475 -51 2352;-149712102\
    73929 -51 2353;-10305588815797 -50 2354;10812359739609 -50 2355"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (10 : Fin 302) 202 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (10 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (10 : Fin 302)) 4503599627370496 true 202 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "8798961872397 -51 2356;-134519705\
    17799 -50 2357;-1840534513129 -51 2358;4845639524379 -51 2359;-8497748467389 -50 2360;13485732\
    69223 -50 2361;-498096756795 -48 2362;4702033216241 -51 2363;2365787236019 -51 2364;1326373792\
    121 -48 2365;1526276221825 -51 2366;-211936630415 -51 2367;1024455275831 -47 2368;-55727261252\
    7 -50 2369;-807267699521 -47 2370;4674818003975 -51 2371;-11652005190367 -51 2372;-89072195109\
    41 -51 2373;-166888325611 -51 2374;-1059564603661 -50 2375;-7113891463611 -51 2376;56223150543\
    77 -51 2377;847647127903 -49 2378;933462629305 -50 2379;2581002879281 -48 2380;8727134284229 -\
    50 2381;-1958215795655 -51 2382;-1540327563159 -48 2383;3076911655397 -49 2384;1217389464837 -\
    49 2385;1503417471959 -51 2386;6859589442679 -51 2387;-9392039944841 -51 2388;-916624403411 -5\
    1 2389;-1373879556957 -51 2390;-172071540875 -46 2391"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (10 : Fin 302) 266 36 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (10 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (10 : Fin 302)) 4503599627370496 true 266 36 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-9392039944841 -51 27036851902615552;1503\
    417471959 -51 27036851900514816;-1540327563159 -48 27036851894226944;1217389464837 -49 2703685\
    1833405952;-1958215795655 -51 27036851827118080;8727134284229 -50 27036851692900352;-172071540\
    875 -46 27036851625791488;-1373879556957 -51 27036851497861632;-916624403411 -51 2703685149157\
    3760;6859589442679 -51 27036851363643904;3076911655397 -49 27036851357356032;5622315054377 -5\
    1 27036847808970816;-8907219510941 -51 27036847806874112;-11652005190367 -51 27036847672656384;\
    -166888325611 -51 27036847339208768;2581002879281 -48 27036847337112064;1526276221825 -51 270\
    36847272132608;-1059564603661 -50 27036847272099904;-211936630415 -51 27036847270035456;847647\
    127903 -49 27036847270003200;1326373792121 -48 27036847265841152;-557272612527 -50 27036847263\
    715328;-807267699521 -47 27036847261646848;-498096756795 -48 27036847255355392;4702033216241 -\
    51 27036847253258240;4674818003975 -51 27036847204991040;933462629305 -50 27036847202894336;10\
    24455275831 -47 27036847196606464;1348573269223 -50 27036847186149376;-7113891463611 -51 27036\
    847068676608;2365787236019 -51 27036847051931648;4845639524379 -51 27036845055410177;108123597\
    39609 -50 27036845047021632;-1840534513129 -51 27036845042831360;-13451970517799 -50 270368450\
    42827328;-14971210273929 -51 27036845040762880;-8497748467389 -50 27036845040730176;8088140579\
    475 -51 27036845038665728;8798961872397 -51 27036845038632968;-10305588815797 -50 270368450365\
    35872;-4913709904911 -50 27034513427136576;2119521533541 -51 27034513422942720;-1335048745782\
    9 -51 27034513355833856;-833421539773 -51 27034513288724992;-11606030775849 -51 27034513091592\
    256;3436843159607 -51 27034513087398400;389710550887 -47 27034513020289536;-7551176345721 -51 \
    27034512953212928;77599745207 -51 27034512953180672;-2830799898037 -49 27034512951115776;-2898\
    917841097 -50 27034512949018624;22254873987407 -51 27034512942727168;6666504667543 -50 2703451\
    2940630016;-510380761487 -46 27034512938532864;1695184046415 -51 27034512823156800;48243601056\
    05 -51 27034512818962944;-4810758739359 -51 27034512804315136;-10354528010207 -51 270345065820\
    65152;745648729715 -51 27034506577870848;-4088520964939 -51 27034506575773696;1271842766253 -5\
    0 27034506573647872;-757310360625 -51 27034506565287936;80819402289 -51 27034506506539008;1762\
    496969543 -49 27034506498179072;4020594206213 -51 27034506372321280;-16303602825 -46 270345063\
    63961344;94553805123 -46 27034506296852480;-5279170047767 -51 27034504770093568;-2255616957432\
    3 -51 27034504765899264;69007024501 -47 27034504763802112;-1495630473989 -48 27034504430354944;\
    -1376945198969 -50 27034504428257792;-8815110294069 -51 27034504367472640;-4703501536599 -50 \
    27034504363278336;-720229172317 -51 27034504363246080;9769552702027 -51 27034504361181184;-114\
    13399878711 -51 27034504361148928;24940464061831 -51 27034504359084032;1291264078373 -49 27034\
    504354861056;6309259144909 -50 27034504350695424;2281325783129 -51 27034504348598272;-23523135\
    09145 -51 27034504229028352;-163741149185 -47 27034504226931200;-3284766905881 -49 27034504220\
    643328;-1582397485961 -50 27034504214380544;-1088991941749 -51 27034375451344896;-153806278990\
    3 -49 27034375447118336;-5698645851379 -51 27034375445021184;-13964579429467 -51 2703437544295\
    6288;868721588635 -50 27034375436664832;-6039372360417 -51 27034375434567680;10250821807177 -5\
    1 27034375432470528;-3177155829625 -50 27034375430373376;171420457859 -45 27034375363264512;-2\
    285146101347 -48 27034373706485760;10738806216135 -50 27034373700194304;1268319918879 -51 2703\
    4373698097152;-8111726455689 -50 27034373496770560;4626990812439 -50 27034373438078976;3265249\
    6697667 -51 27034373431787520;-80367928141 -50 27034373429690368;320258874275 -51 270343734296\
    61696;217082225805 -46 27034373423398912;16472864728075 -51 27034373421301760;4232808843993 -5\
    1 27034373295443968;8351763317 -42 27034373287084032;6827839461799 -51 27034373161226240;-3999\
    047245527 -51 27034373152866304;-1145222513011 -51 27034356258177088;1720271484661 -50 2703435\
    6253983232;-10371009475181 -51 27034356249792512;10404820552119 -51 27034356241432576;-7001764\
    378781 -51 27034356115574784;2602014311101 -51 27034356107214848;-1464069509485 -51 2703435598\
    5547776;-6665328063815 -50 27034355972997120;-462556346199 -50 27025923421241352;236835547193\
    5 -51 27025923419144256;17681172012565 -51 27025923352035392;6479605513795 -50 270259232199147\
    60;13849549002167 -51 27025923217817664;10629503166483 -51 27025923083599936;4937567678995 -5\
    0 27025922951479304;878851691737 -48 27025922949382208;-9317490831511 -49 27025922882306048;-6\
    966518938357 -50 27025922882273344;188827959383 -48 27025922880208896;4073104345503 -50 270259\
    22876014592;537698255073 -51 27025922871820288;-325115933185 -48 27025922867625984;-5801065448\
    15 -50 27025922865528832;10343500102185 -51 27025715048222720;16653132199643 -51 2702571504612\
    5568;3412094698285 -49 27025715044028416;3693066567307 -51 27025714909810688;1163519255657 -4\
    8 27025714842701824;9309172481217 -50 27025714779815936;5527472224531 -51 27025714777718784;-3\
    985904647659 -50 27025714775621632;-4373768203251 -49 27025714775592960;-6919458733275 -51 270\
    25714771427328;-1775309708085 -50 27025714769330176;-4880574229871 -49 27025714767233024;-5047\
    73254919 -51 27025714708484096;-10141030656403 -51 27025714700124160;679693939835 -51 27025714\
    641375232;-5140885348423 -50 27025714633015296;10626182433373 -51 27025714507157504;-628490229\
    5381 -51 27025714498797568;-24051275779803 -51 27025712766517312;-16601065108193 -50 270257127\
    64420160;-1779003559531 -51 27025712762323008;-2678022930223 -51 27025712758128704;-1000875984\
    107 -48 27025712695218176;-2383852749585 -49 27025712695214592;-15380894388061 -51 27025712691\
    023872;-7755035394765 -51 27025712691020288;1693720037713 -51 27025712691019840;-541238414591\
    5 -50 27025712688923136;-9464558027373 -51 27025712563093568;-4931727123547 -49 27025712556802\
    112;-1791362811279 -50 27025712554708992;19817055129301 -50 27025712554705408;-730391457529 -4\
    9 27025712489693248;999642025091 -51 27025712487596544;-14422330028089 -51 27025646194524224;-\
    53057045531 -46 27025646192427072;12582756503725 -51 27025646190329920;-423458652613 -49 27025\
    646186135616;2732358185941 -50 27025646051917888;-3308562843579 -48 27025645984809024;-3086159\
    731333 -51 27025645917700160;-1312146841041 -50 27025645791903744;5750631738487 -51 2702564578\
    9806592;5348986100993 -51 27025645787709440;11789193927931 -50 27025645783515136;947814382053\
    1 -51 27025645783482432;9215945081607 -50 27025645779320832;-974824472839 -51 2702564577722368\
    0;2891897757165 -51 27025645775126528;3067149423421 -51 27025645770932224;873770771361 -51 270\
    25642033775104;-14134469475989 -51 27025642029584384;-51770710353 -44 27025641899557376;348837\
    7906101 -50 27025641895366656;-123828106567 -50 27025641698263040;-13151504245589 -51 27025641\
    698230784;-6099477659275 -51 27025641696165888;-5283633951119 -51 27025641694068736;9278442189\
    89 -47 27025641694040064;2605257469393 -50 27025641689874432;2012265466775 -49 270256416856801\
    28;840547461881 -49 27025641683582976;-13847036979497 -51 27025641496904192;1111628292111 -51 \
    27025641492713472;13639376003567 -51 27025641484353536;68199752057 -45 27025641482256384;54897\
    43620225 -50 27025353734098944;-1156182163379 -47 27025353732001792;-7130645393969 -50 2702535\
    3727807488;-11276189141689 -51 27025353725710336;-675386557667 -51 27025353721516032;-10269674\
    9059 -49 27025353717317696;1835354568737 -51 27025353713127424;1639841786369 -50 2702365567641\
    2416;63575124457159 -51 27023655542194688;9877245600077 -51 27023655407976960;-987069906773 -5\
    1 27023655273759232;-339960547679 -47 27023655206682624;2318833623651 -51 27023655206650368;35\
    33467216643 -47 27023655202488320;2560356788265 -50 27023655198294016;34263145459043 -51 27023\
    655194099712;9813722364839 -51 27023655192002560;-5074651588609 -50 27023655139541504;25783023\
    953527 -51 27023655124893696;1331197274439 -50 27023653126307840;5482246829261 -51 27023653124\
    182016;7402265529713 -51 27023653122084864;463544597397 -49 27023653115822080;11589014901737 -\
    51 27023653113724928;-246299228171 -48 27023653054976000;-1449577084551 -49 27023653046616064;\
    1122073901475 -51 27023652912398336;-17714981189335 -50 27023234769617408;-22423266408539 -51 \
    27023234635399680;-15121732296715 -51 27023234568294400;2469272132327 -49 27023234568290816;39\
    41886203327 -50 27023234564100096;18693566497463 -51 27023234562002944;-11333940783791 -50 270\
    23234501181952;-4016325597779 -49 27023234494894080;7948237024769 -51 27023234434073088;285581\
    9936569 -50 27023234427785216;-7674879043059 -51 27023234366964224;-7208389123695 -50 27023234\
    360676352;2036927981125 -48 27023234232746496;-1154430924463 -49 27023234226458624;-8127875116\
    41 -47 27023103638900736;211807815753 -50 27023103634706432;-3100615537405 -51 270231035004887\
    04;-6715071339491 -49 27023103433379840;15088234317999 -51 27023103370493952;16996069493891 -5\
    1 27023103366299648;-8880912067229 -51 27023103366270976;-9863023079879 -51 27023103362105344;\
    -13928605685459 -51 27023103360008192;-3321548663553 -51 27023103357911040;-20502204663753 -5\
    0 27023103299162112;-18375842544563 -51 27023103164944384;-3252989122969 -50 22518472946753536;\
    6439924545153 -51 22518472946749952;-1938307466523 -49 22518472946749504;6387249342653 -51 22\
    518472946749448;185329064289 -51 22518472946749441;-370038007893 -50 22518472944652800;-135942\
    05525145 -51 22518472944649216;-2493632201045 -50 22518472944648768;10194071638553 -51 2251847\
    2944648712;-2533525156647 -49 22518472944648705;22898882187125 -51 22518472938364928;-15274528\
    06759 -50 22518472938361344;4841985072083 -51 22518472938360896;1212840996159 -50 225184729383\
    60840;2197279191047 -50 22518472938360833;12663527898437 -51 22518472877543936;-1673614786961 \
    -51 22518472877540352;1871838733139 -48 22518472877539904;-2373341454605 -50 22518472877539848;\
    12608187521291 -51 22518472877539841;-8343466029399 -51 22518472871252480;-4539399925523 -49 \
    22518472871252032;1117496359989 -48 22518472871251976;1438129664395 -51 22518472871251969;-495\
    7387914615 -50 22518472737034752;16485763930383 -51 22518472737034304;-15405565548447 -51 2251\
    8472737034248;14584955543691 -51 22518472737034241"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 10 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ)
    orbit (10 : Fin 302) 10 292 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block344.matrixQ orbit (10 : Fin 302)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (10 : Fin 302) 10 64 228 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (10 : Fin
      302) 74 64 164 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (10 : Fin
      302) 138 64 100 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (10 : Fin
      302) 202 64 36 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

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

end EN.Certificate.ReplayResidualRows.BlockSource344UpperRows010Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource344UpperRows011Count001



open ReplayOrbitCoefficients.Generated.UpperBlock344

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock344.termSlice 11 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "35934981336747 -51 2392;-17172208\
    616235 -51 2393;8007522402455 -50 2394;-223486985553 -46 2395;-1160036797887 -50 2396;-5065288\
    350469 -50 2397;5621061237627 -51 2398;-14375199084619 -50 2399;-1235802314075 -48 2400;-47710\
    144254499 -51 2401;-27035816937711 -51 2402;-51961064443099 -50 2403;5840737906807 -51 2404;21\
    484404716375 -51 2405;-57805460087691 -51 2406;-30808021024005 -51 2407;-15217683511661 -50 24\
    08;-42597159663657 -51 2409;-104574304793681 -51 2410;-9652531923393 -50 2411;-15190895788192\
    1 -51 2412;15305566628305 -50 2413;3252714240129 -50 2414;19279370700101 -50 2415;-96124826829\
    61 -51 2416;37059393453527 -51 2417;16162493570559 -51 2418;2852688241695 -49 2419;-1535551160\
    5777 -51 2420;13321797018891 -51 2421;7151426513899 -51 2422;-4554068903257 -51 2423;-29950211\
    82123 -49 2424;-566767949639 -50 2425;7408934936771 -50 2426;7046126633433 -51 2427;2652376741\
    6609 -51 2428;-31067228080309 -51 2429;27605909139513 -51 2430;330308509341 -50 2431;-63243445\
    5427 -45 2432;15148344318947 -51 2433;519604145119 -46 2434;4047040996699 -49 2435;49997459075\
    1 -48 2436;24636056475681 -51 2437;27466132046619 -51 2438;3826910286519 -49 2439;-73593202987\
    827 -51 2440;-7445569668125 -48 2441;7582619111879 -51 2442;-2758306761615 -51 2443;2832894931\
    3591 -51 2444;3299841450213 -49 2445;25669638730223 -51 2446;-39501542093 -46 2447;57952863587\
    75 -51 2448;-5700015717559 -51 2449;3728707270045 -49 2450;-10130277716651 -51 2451;4285673489\
    91 -49 2452;-20074152475283 -51 2453;-10550965226727 -51 2454;-1303269405753 -50 2455"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (11 : Fin 302) 11 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (11 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (11 : Fin 302)) 4503599627370496 true 11 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-87777260409 -51 2456;-1543313354\
    7631 -51 2457;-8830154460697 -51 2458;19896410036995 -51 2459;33632053595115 -51 2460;87928275\
    13939 -51 2461;49183237103249 -51 2462;-2742077500589 -51 2463;59241344334953 -51 2464;-487615\
    5648433 -51 2465;21538250425767 -51 2466;-4440154864169 -51 2467;-3817470066775 -50 2468;15250\
    21399169 -51 2469;-6675723546071 -49 2470;13947576532559 -51 2471;3830559539703 -49 2472;-1777\
    381060041 -50 2473;296182856507 -45 2474;1037096256391 -50 2475;-23718726905749 -51 2476;81229\
    7967171 -47 2477;-17124519962251 -51 2478;-4873748419855 -51 2479;-22921259225 -44 2480;102717\
    73886249 -49 2481;13041281509811 -49 2482;18906518538475 -50 2483;6187710498845 -49 2484;94539\
    82353465 -49 2485;-42308991641315 -50 2486;-49240961433209 -51 2487;147855538645 -51 2488;1166\
    1772768973 -51 2489;-4549457179143 -50 2490;-726028373449 -51 2491;1866012762653 -51 2492;1140\
    938184533 -50 2493;18638107991133 -51 2494;18024868773251 -51 2495;-24076413979749 -51 2496;15\
    749099173891 -50 2497;3068367683223 -48 2498;788298232841 -49 2499;10285854051177 -50 2500;-74\
    89340435037 -51 2501;-14293171590341 -51 2502;493827928933 -48 2503;3425176362611 -51 2504;-27\
    38025730247 -51 2505;-21235795778097 -51 2506;15527212923245 -51 2507;-3398887187063 -49 2508;\
    -33501934659059 -51 2509;-9941399923141 -51 2510;4695434977313 -50 2511;-18460442459603 -51 25\
    12;-18460161689369 -51 2513;-9819325430323 -51 2514;-8038302034095 -51 2515;-7563657308809 -5\
    1 2516;-9241573892583 -50 2517;9884173137961 -51 2518;6615045685213 -50 2519"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (11 : Fin 302) 75 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (11 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (11 : Fin 302)) 4503599627370496 true 75 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-2612107559687 -51 2520;-60560513\
    46917 -50 2521;-2633001791169 -49 2522;-5630332864391 -50 2523;881674974211 -50 2524;-29498100\
    2063 -47 2525;2001272079057 -50 2526;674509676113 -47 2527;3576000574095 -50 2528;197375129633\
    47 -51 2529;1690555485699 -50 2530;-14984373121449 -51 2531;1041392416195 -48 2532;-1524405257\
    0515 -50 2533;-1451184925981 -51 2534;2680670869903 -51 2535;-9781993251657 -51 2536;-18755928\
    97181 -48 2537;-435286795109 -50 2538;3871467859573 -49 2539;1893566655735 -50 2540;2063143385\
    013 -51 2541;-18866318836957 -51 2542;8068444200469 -51 2543;-340596573267 -46 2544;-475183915\
    28717 -51 2545;6251389269451 -49 2546;12662228993739 -51 2547;1859491160381 -50 2548;814210285\
    6417 -51 2549;3403124442067 -50 2550;-2016145470921 -51 2551;-14337934205645 -50 2552;22319500\
    407445 -51 2553;10069262924437 -51 2554;9786120058663 -51 2555;-15191500250481 -51 2556;984989\
    0598179 -51 2557;-3243146443289 -51 2558;-12589656349483 -51 2559;-43971297658561 -51 2560;311\
    01619685 -51 2561;5974616944489 -51 2562;-9296767379101 -51 2563;38058285111181 -51 2564;-1596\
    974732489 -49 2565;-10862978943239 -51 2566;-4899222617841 -51 2567;-6661105044933 -51 2568;19\
    550144110231 -51 2569;1150239785115 -50 2570;6370341826871 -51 2571;38991978552733 -50 2572;15\
    850060004933 -49 2573;3605372324187 -49 2574;38405057290751 -51 2575;-36952665416583 -51 2576;\
    50841653460099 -51 2577;41708376937057 -50 2578;-3188884998319 -50 2579;-46411146597413 -51 25\
    80;-6895979562123 -50 2581;-11286685079745 -50 2582;-1072055587949 -49 2583"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (11 : Fin 302) 139 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (11 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (11 : Fin 302)) 4503599627370496 true 139 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-5616905869975 -50 2584;-14843088\
    242493 -49 2585;-3141171589739 -47 2586;-12926313392091 -51 2587;6396266229205 -49 2588;474934\
    6571701 -48 2589;54953070718781 -51 2590;7998161708489 -50 2591;6118319221665 -51 2592;-414973\
    7599357 -51 2593;801212941491 -50 2594;1066938625575 -51 2595;5335629217331 -49 2596;-94790639\
    7101 -48 2597;-100827084857 -49 2598;-13331786768459 -51 2599;-996340884533 -50 2600;614700999\
    8501 -49 2601;5744986943619 -50 2602;1426594135577 -50 2603;8934820379307 -50 2604;88228221192\
    71 -50 2605;-3007316411989 -49 2606;-15533636991085 -51 2607;-54596643082299 -51 2608;25654710\
    451163 -51 2609;505032597277 -51 2610;5821874310409 -50 2611;-35860616283805 -50 2612;18207400\
    626695 -51 2613;-3422329324759 -48 2614;443271718561 -49 2615;4269971314417 -50 2616;137911084\
    1035 -49 2617;62180006003 -47 2618;-114546517691 -51 2619;17146186684377 -51 2620;-11792949132\
    47 -50 2621;6294472462225 -51 2622;11372738649061 -51 2623;-5167940748223 -49 2624;-2243389076\
    469 -51 2625;-14048075961295 -51 2626;16050366108585 -51 2627;-3627147027109 -51 2628;80731815\
    44421 -51 2629;-5722947871763 -48 2630;-3370584931543 -51 2631;-7993039061729 -51 2632;5395770\
    802391 -51 2633;-3198879467177 -51 2634;4168991125679 -51 2635;-2423393688689 -50 2636;-122201\
    3924169 -50 2637;-3584160632853 -51 2638;2160737863333 -51 2639;18085877985961 -51 2640;-18429\
    94425561 -50 2641;9482313004663 -51 2642;5772888844259 -51 2643;-8685696898263 -51 2644;-18910\
    334742021 -51 2645;-890563962581 -50 2646;1685632553943 -50 2647"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (11 : Fin 302) 203 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (11 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (11 : Fin 302)) 4503599627370496 true 203 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-12249722643451 -51 2648;42718681\
    7119 -48 2649;10076269221073 -51 2650;15357837860205 -50 2651;-735587504765 -49 2652;571738335\
    7479 -50 2653;-1258387590187 -49 2654;-7130297789931 -50 2655;6942512155889 -50 2656;-62529869\
    52911 -51 2657;2980492441711 -51 2658;576336518545 -47 2659;-1886610971019 -49 2660;5046945208\
    487 -50 2661;-3852124514381 -51 2662;9138621301221 -51 2663;3003033332371 -49 2664;-3431768847\
    641 -51 2665;4882274469381 -51 2666;-4648688507511 -50 2667;-545372261525 -48 2668;38035240314\
    81 -50 2669;8607666446739 -51 2670;-3971234411081 -50 2671;-2699824573201 -51 2672;79615982947\
    01 -50 2673;203027856113 -48 2674;5795985100161 -50 2675;5760042744575 -49 2676;-153204587068\
    3 -48 2677;15794861046291 -51 2678;7824130770359 -50 2679;5661253474591 -51 2680;-31327451749 \
    -47 2681;-13203201796339 -51 2682"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (11 : Fin 302) 267 35 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (11 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (11 : Fin 302)) 4503599627370496 true 267 35 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "7824130770359 -50 46005551;-153204587068\
    3 -48 46005549;5760042744575 -49 46005547;203027856113 -48 46005545;7961598294701 -50 46005513;\
    -2699824573201 -51 46005449;-13203201796339 -51 46005385;-31327451749 -47 46005353;5661253474\
    591 -51 46005321;15794861046291 -51 46005289;5795985100161 -50 46005257;-545372261525 -48 4600\
    4527;4882274469381 -51 46004525;-3431768847641 -51 46004523;3003033332371 -49 46004521;9138621\
    301221 -51 46004489;-3852124514381 -51 46004425;-3971234411081 -50 46004361;8607666446739 -51 \
    46004329;3803524031481 -50 46004297;-4648688507511 -50 46004265;-6252986952911 -51 46003311;29\
    80492441711 -51 46003309;6942512155889 -50 46003307;-1886610971019 -49 46003305;5046945208487 \
    -50 46003304;5717383357479 -50 46003300;-1258387590187 -49 46003299;576336518545 -47 46003273;\
    -735587504765 -49 46003267;-7130297789931 -50 46003203;1685632553943 -50 46002287;-12249722643\
    451 -51 46002285;-890563962581 -50 46002283;10076269221073 -51 46002281;15357837860205 -50 460\
    02280;-8685696898263 -51 46002276;-18910334742021 -51 46002275;427186817119 -48 46002249;57728\
    88844259 -51 46002243;18085877985961 -51 46001295;-3584160632853 -51 46001293;-1222013924169 -\
    50 46001291;9482313004663 -51 46001289;4168991125679 -51 46001284;-1842994425561 -50 46001257;\
    -3198879467177 -51 46001252;2160737863333 -51 46001193;5395770802391 -51 46001188;-24233936886\
    89 -50 46001156;-5722947871763 -48 46000271;-3627147027109 -51 46000269;16050366108585 -51 460\
    00267;-7993039061729 -51 46000265;-14048075961295 -51 46000260;-3370584931543 -51 46000233;-22\
    43389076469 -51 46000228;8073181544421 -51 46000169;-5167940748223 -49 46000164;-117929491324\
    7 -50 45935759;17146186684377 -51 45935757;-114546517691 -51 45935755;11372738649061 -51 45935\
    753;6294472462225 -51 45935752;1379110841035 -49 45935748;4269971314417 -50 45935716;443271718\
    561 -49 45935652;62180006003 -47 45935620;-35860616283805 -50 45934735;5821874310409 -50 45934\
    733;505032597277 -51 45934731;-3422329324759 -48 45934729;18207400626695 -51 45934728;25654710\
    451163 -51 45934724;-54596643082299 -51 45934692;-15533636991085 -51 45934628;5744986943619 -5\
    0 45610095;8934820379307 -50 45610093;6147009998501 -49 45610091;-3007316411989 -49 45610088;1\
    426594135577 -50 45610087;8822822119271 -50 45610086;-100827084857 -49 45610084;-1333178676845\
    9 -51 45610083;-947906397101 -48 45610051;-996340884533 -50 45609987;6118319221665 -51 4560907\
    1;801212941491 -50 45609069;7998161708489 -50 45609067;5335629217331 -49 45609064;-41497375993\
    57 -51 45609063;1066938625575 -51 45609062;4749346571701 -48 45609060;54953070718781 -51 45609\
    059;6396266229205 -49 45609027;1690555485699 -50 45608079;3576000574095 -50 45608077;674509676\
    113 -47 45608075;1041392416195 -48 45608072;-14984373121449 -51 45608071;19737512963347 -51 45\
    608070;-294981002063 -47 45608068;881674974211 -50 45608036;-5630332864391 -50 45607972;200127\
    2079057 -50 45607940;-2612107559687 -51 45607055;9884173137961 -51 45607053;-9241573892583 -5\
    0 45607051;-2633001791169 -49 45607048;-6056051346917 -50 45607047;6615045685213 -50 45607046;\
    -7563657308809 -51 45607044;-8038302034095 -51 45607012;-9819325430323 -51 45606948;-489922261\
    7841 -51 45544559;19550144110231 -51 45544557;-10862978943239 -51 45544555;1150239785115 -50 4\
    5544552;-6661105044933 -51 45544551;-9296767379101 -51 45544548;38058285111181 -51 45544547;59\
    74616944489 -51 45544515;-1596974732489 -49 45544451;-3243146443289 -51 45543535;-439712976585\
    61 -51 45543533;9849890598179 -51 45543531;31101619685 -51 45543528;-12589656349483 -51 455435\
    27;9786120058663 -51 45543524;-15191500250481 -51 45543523;10069262924437 -51 45543491;4695434\
    977313 -50 45542543;-9941399923141 -51 45542541;-33501934659059 -51 45542539;-18460161689369 -\
    51 45542536;-18460442459603 -51 45542535;15527212923245 -51 45542532;-21235795778097 -51 45542\
    500;-2738025730247 -51 45542436;-3398887187063 -49 45542404;-14293171590341 -51 45541519;-7489\
    340435037 -51 45541517;10285854051177 -50 45541515;3425176362611 -51 45541512;493827928933 -4\
    8 45541511;788298232841 -49 45541508;3068367683223 -48 45541476;15749099173891 -50 45541412;-5\
    616905869975 -50 45479023;-14843088242493 -49 45479021;-1072055587949 -49 45479019;-1292631339\
    2091 -51 45479016;-3141171589739 -47 45479014;-46411146597413 -51 45479012;-6895979562123 -50 \
    45479011;-3188884998319 -50 45478979;-11286685079745 -50 45478915;38405057290751 -51 45477967;\
    41708376937057 -50 45477963;-36952665416583 -51 45477962;3605372324187 -49 45477960;5084165346\
    0099 -51 45477958;38991978552733 -50 45477957;6370341826871 -51 45477955;15850060004933 -49 45\
    477954;18024868773251 -51 45472943;-24076413979749 -51 45472939;1140938184533 -50 45472938;186\
    6012762653 -51 45472936;18638107991133 -51 45472934;-4549457179143 -50 45472933;1166177276897\
    3 -51 45472837;-726028373449 -51 45472805;147855538645 -51 45472773;-42308991641315 -50 454708\
    95;-49240961433209 -51 45470891;6187710498845 -49 45470890;13041281509811 -49 45470885;1890651\
    8538475 -50 45470858;9453982353465 -49 45470794;10271773886249 -49 45470789;-22921259225 -44 4\
    5470725;-2016145470921 -51 45413487;-14337934205645 -50 45413485;3403124442067 -50 45413483;22\
    319500407445 -51 45413480;12662228993739 -51 45413476;1859491160381 -50 45413475;625138926945\
    1 -49 45413443;8142102856417 -51 45413379;-18866318836957 -51 45412431;-47518391528717 -51 454\
    12427;-340596573267 -46 45412426;1893566655735 -50 45412424;-9781993251657 -51 45412421;-14511\
    84925981 -51 45412419;-435286795109 -50 45412418;-17124519962251 -51 45407407;-4873748419855 -\
    51 45407403;812297967171 -47 45407402;-23718726905749 -51 45407400;296182856507 -45 45407397;-\
    1777381060041 -50 45407301;1037096256391 -50 45407269;3830559539703 -49 45407237;-667572354607\
    1 -49 45405359;13947576532559 -51 45405355;-3817470066775 -50 45405354;21538250425767 -51 4540\
    5352;59241344334953 -51 45405349;49183237103249 -51 45405253;33632053595115 -51 45405189;-1543\
    3133547631 -51 45345935;-1303269405753 -50 45345933;-10550965226727 -51 45345931;-883015446069\
    7 -51 45345927;-87777260409 -51 45345926;428567348991 -49 45345924;-10130277716651 -51 4534589\
    2;3728707270045 -49 45345797;-20074152475283 -51 45345796;5795286358775 -51 45343917;-57000157\
    17559 -51 45343915;25669638730223 -51 45343914;2983829113469 -49 45343910;28328949313591 -51 4\
    5343909;-2758306761615 -51 45343845;7582619111879 -51 45343749;7824130770359 -50 45083791;-153\
    2045870683 -48 45083789;5760042744575 -49 45083787;-13203201796339 -51 45083785;-31327451749 -\
    47 45083784;5661253474591 -51 45083783;15794861046291 -51 45083782;203027856113 -48 45083780;7\
    961598294701 -50 45083748;-2699824573201 -51 45083684;5795985100161 -50 45083652;-54537226152\
    5 -48 45082767;4882274469381 -51 45082765;-3431768847641 -51 45082763;-3971234411081 -50 45082\
    761;8607666446739 -51 45082760;3803524031481 -50 45082759;-4648688507511 -50 45082758;30030333\
    32371 -49 45082756;9138621301221 -51 45082724;-3852124514381 -51 45082660;-6252986952911 -51 4\
    4954735;2980492441711 -51 44954733;6942512155889 -50 44954731;-1886610971019 -49 44954729;5046\
    945208487 -50 44954728;576336518545 -47 44954726;5717383357479 -50 44954724;-1258387590187 -4\
    9 44954723;-735587504765 -49 44954691;-7130297789931 -50 44954627;1685632553943 -50 44953679;1\
    0076269221073 -51 44953677;15357837860205 -50 44953675;-12249722643451 -51 44953673;-890563962\
    581 -50 44953672;427186817119 -48 44953670;-8685696898263 -51 44953668;5772888844259 -51 44953\
    667;-18910334742021 -51 44953666;18085877985961 -51 44948623;9482313004663 -51 44948621;-18429\
    94425561 -50 44948619;-3584160632853 -51 44948617;-1222013924169 -50 44948616;2160737863333 -5\
    1 44948614;4168991125679 -51 44948612;-3198879467177 -51 44948548;-2423393688689 -50 44948516;\
    5395770802391 -51 44948484;-5722947871763 -48 44946575;-7993039061729 -51 44946573;-3370584931\
    543 -51 44946571;-3627147027109 -51 44946569;16050366108585 -51 44946568;8073181544421 -51 449\
    46566;-14048075961295 -51 44946564;-2243389076469 -51 44946500;-5167940748223 -49 44946436;113\
    72738649061 -51 44874831;-114546517691 -51 44874829;17146186684377 -51 44874827;-117929491324\
    7 -50 44874825;6294472462225 -51 44874824;62180006003 -47 44874819;1379110841035 -49 44874818;\
    443271718561 -49 44874755;4269971314417 -50 44874754;505032597277 -51 44866607;-3422329324759 \
    -48 44866605;5821874310409 -50 44866603;18207400626695 -51 44866601;-35860616283805 -50 448666\
    00;-15533636991085 -51 44866594;25654710451163 -51 44866593;-54596643082299 -51 44866561;38269\
    10286519 -49 43251823;-73593202987827 -51 43251818;27466132046619 -51 43251815;-7445569668125 \
    -48 43251814;4047040996699 -49 43251813;499974590751 -48 43251811;519604145119 -46 43251748;24\
    636056475681 -51 43251747;-15355511605777 -51 43248815;16162493570559 -51 43248810;37059393453\
    527 -51 43248807;2852688241695 -49 43248806;19279370700101 -50 43248805;3252714240129 -50 4324\
    8741;-9612482682961 -51 43248677;15305566628305 -50 43248645;27605909139513 -51 43247757;-6324\
    34455427 -45 43247754;15148344318947 -51 43247751;26523767416609 -51 43247750;-2995021182123 -\
    49 43247749;7408934936771 -50 43247748;7151426513899 -51 43247652;-151908957881921 -51 4324676\
    5;-42597159663657 -51 43246762;21484404716375 -51 43246757;-67691162908843 -50 43246698;-51961\
    064443099 -50 43246693;-47710144254499 -51 43246597;-14375199084619 -50 43119789;-506528835046\
    9 -50 43119786;-223486985553 -46 43119782;35934981336747 -51 43119781;-17172208616235 -51 4311\
    9685;-269645880359 -50 40630380;1426594135577 -50 40630379;8934820379307 -50 40630377;21116842\
    116273 -50 40630374;-100827084857 -49 40630372;-13331786768459 -51 40630371;-4787966472937 -5\
    0 40630307;1690555485699 -50 40627343;1041392416195 -48 40627340;-14984373121449 -51 40627339;\
    3576000574095 -50 40627337;674509676113 -47 40627335;19737512963347 -51 40627334;-29498100206\
    3 -47 40627332;881674974211 -50 40627300;2001272079057 -50 40627236;-5630332864391 -50 4062720\
    4;5335629217331 -49 40626287;6118319221665 -51 40626284;-4149737599357 -51 40626283;8012129414\
    91 -50 40626281;1066938625575 -51 40626279;7998161708489 -50 40626278;4749346571701 -48 406262\
    76;54953070718781 -51 40626275;6396266229205 -49 40626211;-13144114724363 -51 40625292;-605605\
    1346917 -50 40625291;9884173137961 -51 40625289;-1313264103685 -49 40625286;-7563657308809 -5\
    1 40625284;-8038302034095 -51 40625252;-9819325430323 -51 40625156;1150239785115 -50 40499279;\
    -6661105044933 -51 40499276;-4899222617841 -51 40499275;19550144110231 -51 40499273;-108629789\
    43239 -51 40499270;-9296767379101 -51 40499268;-1596974732489 -49 40499267;38058285111181 -51 \
    40499266;5974616944489 -51 40499234;-18460161689369 -51 40498319;-9069572504977 -51 40498315;-\
    9941399923141 -51 40498313;-33501934659059 -51 40498310;15527212923245 -51 40498308;-348313445\
    26349 -51 40498244;-2738025730247 -51 40498180;31101619685 -51 40491087;-12589656349483 -51 40\
    491084;-3243146443289 -51 40491083;-43971297658561 -51 40491081;9849890598179 -51 40491078;978\
    6120058663 -51 40491076;-15191500250481 -51 40491074;10069262924437 -51 40491042;342517636261\
    1 -51 40490127;493827928933 -48 40490124;-14293171590341 -51 40490123;-7489340435037 -51 40490\
    121;10285854051177 -50 40490118;788298232841 -49 40490116;3068367683223 -48 40490052;157490991\
    73891 -50 40489988;-24160125132041 -51 7272491;-14843088242493 -49 7272489;-13636741946905 -4\
    9 7272487;-46411146597413 -51 7272484;-904723129879 -46 7272482;-6895979562123 -50 7272481;180\
    24868773251 -51 7265420;-24076413979749 -51 7265419;1140938184533 -50 7265417;1866012762653 -5\
    1 7265416;18638107991133 -51 7265415;-4549457179143 -50 7265412;-726028373449 -51 7265348;1166\
    1772768973 -51 7265316;147855538645 -51 7265284;41708376937057 -50 7264300;38405057290751 -51 \
    7264299;-36952665416583 -51 7264297;50841653460099 -51 7264296;3605372324187 -49 7264295;38991\
    978552733 -50 7264292;6370341826871 -51 7264290;15850060004933 -49 7264289;-133858944715839 -5\
    1 7261323;6187710498845 -49 7261321;37814483245405 -50 7261319;13041281509811 -49 7261316;1027\
    1773886249 -49 7261220;-22921259225 -44 7261188;-15433133547631 -51 7074956;-8830154460697 -5\
    1 7074955;-1303269405753 -50 7074953;-87777260409 -51 7074951;-10550965226727 -51 7074950;4285\
    67348991 -49 7074948;-10130277716651 -51 7074916;-20074152475283 -51 7074884;3728707270045 -4\
    9 7074820;5795286358775 -51 7070860;-5700015717559 -51 7070859;25669638730223 -51 7070857;-395\
    01542093 -46 7070855;3299841450213 -49 7070854;28328949313591 -51 7070852;-2758306761615 -51 7\
    070820;7582619111879 -51 7070724;-14337934205645 -50 7009292;3403124442067 -50 7009291;2231950\
    0407445 -51 7009289;-2016145470921 -51 7009287;8142102856417 -51 7009284;12662228993739 -51 70\
    09283;6251389269451 -49 7009282;1859491160381 -50 7009280;812297967171 -47 7007340;-2371872690\
    5749 -51 7007339;-4873748419855 -51 7007337;-17124519962251 -51 7007335;1037096256391 -50 7007\
    332;296182856507 -45 7007331;3830559539703 -49 7007236;-1777381060041 -50 7007235;-34059657326\
    7 -46 6992908;1893566655735 -50 6992907;-47518391528717 -51 6992905;-18866318836957 -51 699290\
    3;-9781993251657 -51 6992899;-1451184925981 -51 6992898;-435286795109 -50 6992896;-38174700667\
    75 -50 6990956;21538250425767 -51 6990955;13947576532559 -51 6990953;-6675723546071 -49 699095\
    1;59241344334953 -51 6990947;33632053595115 -51 6990883;49183237103249 -51 6990851;38269102865\
    19 -49 3012683;-133157760332827 -51 3012680;27466132046619 -51 3012678;40824220462477 -51 3012\
    675;499974590751 -48 3012674;519604145119 -46 3012642;-15355511605777 -51 3011691;285268824169\
    5 -49 3011689;16162493570559 -51 3011688;37059393453527 -51 3011686;-9612482682961 -51 3011684;\
    19279370700101 -50 3011683;3252714240129 -50 3011651;15305566628305 -50 3011587;2760590913951\
    3 -51 2996299;15148344318947 -51 2996297;-632434455427 -45 2996296;26523767416609 -51 2996294;\
    -2995021182123 -49 2996291;7408934936771 -50 2996290;7151426513899 -51 2996258;-15190895788192\
    1 -51 2995307;-104574304793681 -51 2995305;-42597159663657 -51 2995304;21484404716375 -51 2995\
    299;-30808021024005 -51 2995272;-51961064443099 -50 2995267;-47710144254499 -51 2995203;-14375\
    199084619 -50 2487403;-5065288350469 -50 2487400;-223486985553 -46 2487398;-17172208616235 -5\
    1 2487396;35934981336747 -51 2487395;5621061237627 -51 27023103370493952;-9652531923393 -50 27\
    023103370465280;330308509341 -50 27023103370461696;1525021399169 -51 27023103370461248;8068444\
    200469 -51 27023103370461192;-1160036797887 -50 27023103366299648;-15217683511661 -50 27023103\
    366270976;-31067228080309 -51 27023103366267392;-4440154864169 -51 27023103366266944;206314338\
    5013 -51 27023103366266888;8007522402455 -50 27023103362105344;-57805460087691 -51 27023103362\
    076672;7046126633433 -51 27023103362073088;-4876155648433 -51 27023103362072640;3871467859573 \
    -49 27023103362072584;5840737906807 -51 27023103357882368;-566767949639 -50 27023103357878784;\
    -2742077500589 -51 27023103357878336;-1875592897181 -48 27023103357878280;-27035816937711 -51 \
    27023103290773504;-4554068903257 -51 27023103290769920;8792827513939 -51 27023103290769472;268\
    0670869903 -51 27023103290769416;-1235802314075 -48 27023103156555776;13321797018891 -51 27023\
    103156552192;19896410036995 -51 27023103156551744;-15244052570515 -50 27023103156551688"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 11 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ)
    orbit (11 : Fin 302) 11 291 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block344.matrixQ orbit (11 : Fin 302)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (11 : Fin 302) 11 64 227 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (11 : Fin
      302) 75 64 163 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (11 : Fin
      302) 139 64 99 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (11 : Fin
      302) 203 64 35 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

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

end EN.Certificate.ReplayResidualRows.BlockSource344UpperRows011Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource344UpperRows012Count001



open ReplayOrbitCoefficients.Generated.UpperBlock344

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock344.termSlice 12 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "127340551079939 -51 2683;64932784\
    19653 -50 2684;18618048903639 -48 2685;13015665311931 -51 2686;46500431517855 -51 2687;1734155\
    789995 -47 2688;51603374678999 -51 2689;-11686542371839 -51 2690;-15911191704003 -51 2691;-182\
    495021419 -49 2692;-43619996093753 -50 2693;17003288223983 -51 2694;-49868884928257 -51 2695;-\
    30147509049189 -51 2696;55767977923209 -51 2697;-818168988405 -46 2698;-10497448328229 -49 269\
    9;-18791590729017 -50 2700;-30060375109493 -51 2701;-295045571371 -50 2702;-17506952936949 -5\
    0 2703;3368603970357 -48 2704;-47758725457229 -51 2705;310254802839 -45 2706;15192816994979 -5\
    1 2707;-264341732103 -50 2708;-465917006643 -51 2709;24221448565929 -51 2710;-10221139856983 -\
    51 2711;36539977089711 -51 2712;7582084215649 -50 2713;18571152401873 -51 2714;2322278622297 -\
    51 2715;-12713758044443 -50 2716;-61747356628627 -51 2717;-40817961859395 -51 2718;-1427289647\
    327 -48 2719;-12621494554433 -51 2720;-29168620790101 -51 2721;5649648964017 -51 2722;88457258\
    2525 -51 2723;2083331834179 -50 2724;-66667259435869 -51 2725;7535656337107 -49 2726;-44046458\
    297747 -51 2727;-55107092042587 -50 2728;14437239368649 -50 2729;-62639341231661 -50 2730;-372\
    15457210951 -50 2731;35796822492633 -51 2732;2656165578065 -47 2733;-17303053758017 -51 2734;2\
    0551864887937 -51 2735;-2353389082975 -50 2736;-8087478065129 -50 2737;19476056207961 -51 2738;\
    -2300515509435 -47 2739;390887187779 -47 2740;795219067969 -47 2741;62726765593203 -51 2742;1\
    1930390547769 -50 2743;8877765278203 -50 2744;-14445516811429 -50 2745;-1303055326129 -49 2746"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (12 : Fin 302) 12 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (12 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (12 : Fin 302)) 4503599627370496 true 12 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-6244883244611 -49 2747;-70993708\
    76751 -50 2748;438569795887 -50 2749;69379130521951 -51 2750;4246393779739 -51 2751;2011762747\
    7217 -50 2752;-2852649454801 -50 2753;60234491061825 -50 2754;-1784797397511 -49 2755;-4489300\
    274491 -50 2756;10714727949467 -51 2757;10551819416801 -50 2758;-14026970980153 -51 2759;79187\
    26700957 -51 2760;-1860144665271 -48 2761;4674564110689 -50 2762;-279430137213 -45 2763;-35425\
    873659499 -51 2764;-28402807679781 -51 2765;-42608855011077 -51 2766;-17779120985717 -51 2767;\
    -12747643197277 -51 2768;-5057484655035 -51 2769;-245568785385 -48 2770;8463792146749 -49 2771;\
    3977895744149 -50 2772;-35065171552023 -50 2773;-42901176003493 -51 2774;-36159168057097 -51 \
    2775;-102359004073811 -51 2776;-96470769625163 -51 2777;637535823137 -46 2778;10623988331081 -\
    51 2779;-4335662581209 -48 2780;-13205143503751 -50 2781;18577387731227 -50 2782;-770646633053\
    5 -50 2783;4019065694345 -51 2784;-16365084419183 -51 2785;404985107379 -50 2786;-279334129045\
    11 -51 2787;6424923355621 -51 2788;4023480770265 -49 2789;2580729764603 -49 2790;334918117095\
    9 -49 2791;6201857152111 -49 2792;-788597734673 -48 2793;-35237229660047 -51 2794;-11805087696\
    429 -51 2795;-13819339595827 -51 2796;-43689444342577 -51 2797;-231768666569 -49 2798;16732869\
    88979 -50 2799;845033450937 -47 2800;1047870727189 -51 2801;-19626930252141 -50 2802;-24876813\
    59851 -51 2803;5526366301161 -51 2804;-11005412177491 -51 2805;36965840082333 -51 2806;-260070\
    483161 -48 2807;-15545911520089 -51 2808;-614879066649 -45 2809;-28953743010519 -51 2810"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (12 : Fin 302) 76 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (12 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (12 : Fin 302)) 4503599627370496 true 76 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "46152113155047 -51 2811;-51211149\
    026091 -51 2812;3694912542475 -49 2813;21449016355283 -50 2814;11803452794239 -51 2815;2127869\
    8454263 -51 2816;13775651531221 -51 2817;19015274991613 -51 2818;3872098138593 -49 2819;152970\
    53385951 -51 2820;1980694068231 -47 2821;13646564279701 -51 2822;8674467753619 -51 2823;205104\
    987305 -46 2824;-30626793503873 -51 2825;-2868749162939 -51 2826;17222148019653 -50 2827;58944\
    97985663 -50 2828;-10232763033607 -51 2829;-21038183873819 -50 2830;-975673872901 -51 2831;-45\
    500149523287 -51 2832;-1560544420639 -51 2833;-1321706952245 -50 2834;-10848252285089 -50 2835;\
    4246268848247 -48 2836;3100119939287 -47 2837;15605604150879 -51 2838;80392182639923 -51 2839;\
    9379064356743 -50 2840;8506140857103 -50 2841;11610000985539 -51 2842;9387035934245 -49 2843;\
    -648386565963 -50 2844;-21634343053859 -50 2845;11037076964053 -51 2846;12886335939575 -50 284\
    7;5131803828421 -48 2848;-33056267402965 -50 2849;-393162896231 -49 2850;-34753732658247 -51 2\
    851;-50437290622463 -51 2852;29465055355161 -51 2853;-21848119477091 -51 2854;4008549086255 -4\
    8 2855;-14330526990783 -51 2856;29883260214099 -51 2857;506433706173 -45 2858;11467174120557 -\
    50 2859;-7458038557965 -49 2860;5222575174627 -47 2861;2789185312767 -51 2862;64682574052481 -\
    51 2863;13571482054223 -50 2864;5712106563407 -51 2865;4123890581311 -48 2866;1401328783367 -4\
    5 2867;167343721073287 -51 2868;-42958295049307 -51 2869;42551722472891 -51 2870;911183254067 \
    -51 2871;-58779296470993 -51 2872;14615222045063 -50 2873;6567145602043 -50 2874"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (12 : Fin 302) 140 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (12 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (12 : Fin 302)) 4503599627370496 true 140 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-10703046991265 -48 2875;-1270893\
    4957269 -51 2876;5287539416783 -51 2877;-10252365198001 -50 2878;-13004238576923 -50 2879;-182\
    16027792049 -51 2880;10208717283975 -49 2881;3855973485243 -51 2882;-834666125617 -49 2883;451\
    09712140753 -51 2884;2191151360455 -51 2885;1554350780145 -48 2886;13374880576251 -51 2887;-19\
    048248650893 -51 2888;2446121491549 -50 2889;16743873984413 -51 2890;-13559044855079 -51 2891;\
    -5366988320435 -50 2892;2211696846699 -51 2893;2145196393871 -51 2894;-53177589768733 -51 2895;\
    -6604710679205 -49 2896;58570767710493 -51 2897;831116485809 -47 2898;-9827051854487 -50 2899;\
    4804238840275 -48 2900;-11626804607637 -48 2901;-89820182892253 -51 2902;-44241942777779 -51 \
    2903;-71071126835727 -50 2904;-28225348700781 -51 2905;2071530398541 -48 2906;-1295957234527 -\
    48 2907;19475873950971 -51 2908;-31981349703535 -51 2909;-35917044788295 -51 2910;-97174283299\
    71 -49 2911;-23579084275841 -51 2912;-93382968610293 -51 2913;4755476897607 -50 2914;-18398248\
    778417 -51 2915;78740836909541 -51 2916;-60576082400615 -51 2917;36435489341519 -51 2918;12349\
    61185011 -51 2919;3603912024001 -51 2920;-27473475778151 -51 2921;20916012801285 -51 2922;-155\
    277354617 -44 2923;1480110148875 -46 2924;1818380420931 -48 2925;36166108510539 -51 2926;-3720\
    028715785 -48 2927;6375148588299 -51 2928;4394347001141 -51 2929;7027994283515 -50 2930;-20655\
    057247291 -50 2931;-4677602949581 -48 2932;-3041587504959 -49 2933;17323768053329 -51 2934;-16\
    5896036965 -46 2935;1828963426733 -51 2936;-7960773639587 -49 2937;12485106487879 -49 2938"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (12 : Fin 302) 204 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (12 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (12 : Fin 302)) 4503599627370496 true 204 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "13252658419141 -51 2939;-34377171\
    44347 -51 2940;-72868153683 -48 2941;2080265226493 -51 2942;13192400135789 -51 2943;-419496278\
    0391 -48 2944;-11883752800965 -51 2945;-8428533159963 -50 2946;-169358442309 -51 2947;41341386\
    06091 -48 2948;-139341665881 -49 2949;-9328625757859 -51 2950;12397083497859 -50 2951;39790124\
    08823 -49 2952;3876639794123 -51 2953;1308191082231 -49 2954;1935126394177 -50 2955;-783003043\
    2613 -51 2956;23141812222741 -51 2957;15889443242211 -50 2958;1650092227045 -49 2959;418151632\
    72227 -51 2960;-12648586920323 -51 2961;-11993909789667 -50 2962;15432905008007 -50 2963;-1894\
    7386097391 -50 2964;3968078425267 -48 2965;-12374299062415 -50 2966;-14013166166979 -51 2967;4\
    275293005651 -51 2968;-35725702846965 -51 2969;28125670677973 -51 2970;47599654995421 -51 2971;\
    -2858114925001 -50 2972"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (12 : Fin 302) 268 34 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (12 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (12 : Fin 302)) 4503599627370496 true 268 34 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-35725702846965 -51 46005583;-14013166166\
    979 -51 46005581;-12374299062415 -50 46005579;-18947386097391 -50 46005546;15432905008007 -50 \
    46005514;-11993909789667 -50 46005450;-2858114925001 -50 46005386;47599654995421 -51 46005354;\
    28125670677973 -51 46005322;4275293005651 -51 46005290;3968078425267 -48 46005258;158894432422\
    11 -50 46004559;-7830030432613 -51 46004557;1935126394177 -50 46004555;1308191082231 -49 46004\
    522;3876639794123 -51 46004490;3979012408823 -49 46004426;-12648586920323 -51 46004362;4181516\
    3272227 -51 46004330;1650092227045 -49 46004298;23141812222741 -51 46004266;-169358442309 -51 \
    46003375;4134138606091 -48 46003373;-8428533159963 -50 46003371;12397083497859 -50 46003338;13\
    192400135789 -51 46003333;-9328625757859 -51 46003306;-4194962780391 -48 46003301;-13934166588\
    1 -49 46003274;2080265226493 -51 46003269;-11883752800965 -51 46003205;-7960773639587 -49 4600\
    2351;12485106487879 -49 46002349;1828963426733 -51 46002347;-72868153683 -48 46002314;17323768\
    053329 -51 46002309;-3437717144347 -51 46002282;-165896036965 -46 46002277;13252658419141 -51 \
    46002250;-3041587504959 -49 46002245;7027994283515 -50 46001327;6375148588299 -51 46001325;-37\
    20028715785 -48 46001323;-4677602949581 -48 46001290;1818380420931 -48 46001285;-2065505724729\
    1 -50 46001258;1480110148875 -46 46001253;4394347001141 -51 46001194;-155277354617 -44 4600118\
    9;36166108510539 -51 46001157;3603912024001 -51 46000303;36435489341519 -51 46000301;-60576082\
    400615 -51 46000299;20916012801285 -51 46000266;78740836909541 -51 46000261;-27473475778151 -5\
    1 46000234;-18398248778417 -51 46000229;1234961185011 -51 46000170;4755476897607 -50 46000165;\
    -9717428329971 -49 45935791;-35917044788295 -51 45935789;-31981349703535 -51 45935787;-9338296\
    8610293 -51 45935785;-23579084275841 -51 45935784;-1295957234527 -48 45935749;2071530398541 -4\
    8 45935717;-28225348700781 -51 45935653;19475873950971 -51 45935621;-89820182892253 -51 459347\
    67;-11626804607637 -48 45934765;4804238840275 -48 45934763;-71071126835727 -50 45934761;-44241\
    942777779 -51 45934760;-9827051854487 -50 45934725;831116485809 -47 45934693;58570767710493 -5\
    1 45934629;-5366988320435 -50 45610159;2145196393871 -51 45610157;-13559044855079 -51 45610155;\
    -6604710679205 -49 45610152;2211696846699 -51 45610151;-53177589768733 -51 45610150;-19048248\
    650893 -51 45610117;2446121491549 -50 45610085;13374880576251 -51 45610053;16743873984413 -51 \
    45609989;3855973485243 -51 45609135;45109712140753 -51 45609133;10208717283975 -49 45609131;15\
    54350780145 -48 45609128;-834666125617 -49 45609127;2191151360455 -51 45609126;-1300423857692\
    3 -50 45609093;-18216027792049 -51 45609061;-10252365198001 -50 45609029;15297053385951 -51 45\
    608111;19015274991613 -51 45608109;13775651531221 -51 45608107;13646564279701 -51 45608104;198\
    0694068231 -47 45608103;3872098138593 -49 45608102;11803452794239 -51 45608069;21449016355283 \
    -50 45608037;3694912542475 -49 45607973;21278698454263 -51 45607941;-28953743010519 -51 456070\
    87;-15545911520089 -51 45607085;-260070483161 -48 45607083;-51211149026091 -51 45607080;461521\
    13155047 -51 45607079;-614879066649 -45 45607078;36965840082333 -51 45607045;-11005412177491 -\
    51 45607013;5526366301161 -51 45606949;29883260214099 -51 45544623;11467174120557 -50 45544621;\
    -14330526990783 -51 45544619;-7458038557965 -49 45544616;506433706173 -45 45544615;2946505535\
    5161 -51 45544581;-21848119477091 -51 45544549;-50437290622463 -51 45544517;4008549086255 -48 \
    45544453;5131803828421 -48 45543599;-393162896231 -49 45543597;12886335939575 -50 45543595;-34\
    753732658247 -51 45543592;-33056267402965 -50 45543591;-21634343053859 -50 45543557;1103707696\
    4053 -51 45543525;-648386565963 -50 45543493;1047870727189 -51 45542575;845033450937 -47 45542\
    573;1673286988979 -50 45542571;-2487681359851 -51 45542568;-19626930252141 -50 45542567;-43689\
    444342577 -51 45542533;-13819339595827 -51 45542501;-11805087696429 -51 45542437;-23176866656\
    9 -49 45542405;6201857152111 -49 45541551;3349181170959 -49 45541549;2580729764603 -49 4554154\
    7;-35237229660047 -51 45541544;-788597734673 -48 45541543;4023480770265 -49 45541509;642492335\
    5621 -51 45541477;-27933412904511 -51 45541413;6567145602043 -50 45479087;-10703046991265 -48 \
    45479085;14615222045063 -50 45479083;5287539416783 -51 45479080;-12708934957269 -51 45479078;4\
    2551722472891 -51 45479045;911183254067 -51 45479013;-42958295049307 -51 45478981;-58779296470\
    993 -51 45478917;5712106563407 -51 45478031;167343721073287 -51 45478027;4123890581311 -48 454\
    78026;13571482054223 -50 45478024;1401328783367 -45 45478022;2789185312767 -51 45478021;522257\
    5174627 -47 45477957;64682574052481 -51 45477956;-16365084419183 -51 45472911;404985107379 -5\
    0 45472907;-7706466330535 -50 45472906;18577387731227 -50 45472904;4019065694345 -51 45472902;\
    -4335662581209 -48 45472901;10623988331081 -51 45472836;-13205143503751 -50 45472804;637535823\
    137 -46 45472772;-102359004073811 -51 45470863;-96470769625163 -51 45470859;-42901176003493 -5\
    1 45470858;-35065171552023 -50 45470856;3977895744149 -50 45470853;-36159168057097 -51 4547079\
    2;8463792146749 -49 45470788;-245568785385 -48 45470724;8506140857103 -50 45413551;11610000985\
    539 -51 45413549;9379064356743 -50 45413547;9387035934245 -49 45413544;3100119939287 -47 45413\
    509;15605604150879 -51 45413477;4246268848247 -48 45413445;80392182639923 -51 45413381;-455001\
    49523287 -51 45412495;-10848252285089 -50 45412491;-1321706952245 -50 45412490;-2103818387381\
    9 -50 45412488;-2868749162939 -51 45412485;205104987305 -46 45412421;5894497985663 -50 4541242\
    0;-12747643197277 -51 45407375;-5057484655035 -51 45407371;-17779120985717 -51 45407370;-42608\
    855011077 -51 45407368;-35425873659499 -51 45407365;-279430137213 -45 45407300;-2840280767978\
    1 -51 45407268;4674564110689 -50 45407236;7918726700957 -51 45405327;-1860144665271 -48 454053\
    23;10551819416801 -50 45405322;-4489300274491 -50 45405320;60234491061825 -50 45405317;2011762\
    7477217 -50 45405252;69379130521951 -51 45405188;-6244883244611 -49 45345935;-7099370876751 -5\
    0 45345931;-14445516811429 -50 45345930;8877765278203 -50 45345927;-1303055326129 -49 45345926;\
    62726765593203 -51 45345925;795219067969 -47 45345892;11930390547769 -50 45345797;39088718777\
    9 -47 45345796;19476056207961 -51 45343853;-2300515509435 -47 45343851;-2353389082975 -50 4534\
    3850;-8087478065129 -50 45343847;20551864887937 -51 45343846;-17303053758017 -51 45343845;2656\
    165578065 -47 45343844;35796822492633 -51 45343747;-35725702846965 -51 45083823;-1401316616697\
    9 -51 45083821;-12374299062415 -50 45083819;-2858114925001 -50 45083817;47599654995421 -51 450\
    83816;28125670677973 -51 45083815;4275293005651 -51 45083814;-18947386097391 -50 45083781;1543\
    2905008007 -50 45083749;-11993909789667 -50 45083685;3968078425267 -48 45083653;1588944324221\
    1 -50 45082799;-7830030432613 -51 45082797;1935126394177 -50 45082795;-12648586920323 -51 4508\
    2793;41815163272227 -51 45082792;1650092227045 -49 45082791;23141812222741 -51 45082790;130819\
    1082231 -49 45082757;3876639794123 -51 45082725;3979012408823 -49 45082661;-169358442309 -51 4\
    4954799;4134138606091 -48 44954797;-8428533159963 -50 44954795;-9328625757859 -51 44954793;123\
    97083497859 -50 44954792;-139341665881 -49 44954790;13192400135789 -51 44954757;-419496278039\
    1 -48 44954725;2080265226493 -51 44954693;-11883752800965 -51 44954629;-7960773639587 -49 4495\
    3775;46502708807169 -51 44953769;1246018197269 -51 44953768;13252658419141 -51 44953766;173237\
    68053329 -51 44953733;-4368755800679 -49 44953669;7027994283515 -50 44948655;-4677602949581 -4\
    8 44948653;-20655057247291 -50 44948651;6375148588299 -51 44948649;-3720028715785 -48 44948648;\
    4394347001141 -51 44948646;1818380420931 -48 44948613;1480110148875 -46 44948549;361661085105\
    39 -51 44948517;-155277354617 -44 44948485;3603912024001 -51 44946607;20916012801285 -51 44946\
    605;-27473475778151 -51 44946603;36435489341519 -51 44946601;-60576082400615 -51 44946600;1234\
    961185011 -51 44946598;78740836909541 -51 44946565;-18398248778417 -51 44946501;4755476897607 \
    -50 44946437;-93382968610293 -51 44874927;-70851063023419 -51 44874921;-7437016133017 -48 4487\
    4920;9108216074755 -51 44874821;-11653105512453 -51 44874757;-51854171474627 -50 44866733;-116\
    26804607637 -48 44866731;-8378882854377 -47 44866728;38916664001519 -51 44866597;831116485809 \
    -47 44866565;14437239368649 -50 43251821;-62639341231661 -50 43251818;-37215457210951 -50 4325\
    1815;-55107092042587 -50 43251814;-66667259435869 -51 43251813;7535656337107 -49 43251812;-440\
    46458297747 -51 43251748;2083331834179 -50 43251747;24221448565929 -51 43248783;-264341732103 \
    -50 43248778;15192816994979 -51 43248775;-465917006643 -51 43248774;-47758725457229 -51 432487\
    73;3368603970357 -48 43248740;310254802839 -45 43248676;-17506952936949 -50 43248644;-12621494\
    554433 -51 43247725;5649648964017 -51 43247722;884572582525 -51 43247719;-40817961859395 -51 4\
    3247718;18571152401873 -51 43247717;-12713758044443 -50 43247716;36539977089711 -51 43247651;-\
    295045571371 -50 43246701;-10497448328229 -49 43246698;-18791590729017 -50 43246695;5576797792\
    3209 -51 43246694;-49868884928257 -51 43246693;-43619996093753 -50 43246692;-15911191704003 -5\
    1 43246595;51603374678999 -51 43119693;46500431517855 -51 43119690;18618048903639 -48 43119686;\
    127340551079939 -51 43119683;-18576409678845 -50 40630444;2211696846699 -51 40630443;21451963\
    93871 -51 40630441;-16684158655953 -49 40630438;-19048248650893 -51 40630405;2446121491549 -5\
    0 40630373;3764844320083 -48 40630309;15297053385951 -51 40627375;13646564279701 -51 40627372;\
    1980694068231 -47 40627371;19015274991613 -51 40627369;13775651531221 -51 40627367;38720981385\
    93 -49 40627366;11803452794239 -51 40627333;21449016355283 -50 40627301;21278698454263 -51 406\
    27237;3694912542475 -49 40627205;1554350780145 -48 40626351;3855973485243 -51 40626348;-834666\
    125617 -49 40626347;45109712140753 -51 40626345;2191151360455 -51 40626343;10208717283975 -49 \
    40626342;-13004238576923 -50 40626309;-18216027792049 -51 40626277;-10252365198001 -50 4062621\
    3;-40082446018305 -50 40625324;46152113155047 -51 40625323;-15545911520089 -51 40625321;-51791\
    03016353 -48 40625318;36965840082333 -51 40625285;-11005412177491 -51 40625253;5526366301161 -\
    51 40625157;-7458038557965 -49 40499375;62295017409171 -51 40499371;11467174120557 -50 4049936\
    9;-14330526990783 -51 40499366;29465055355161 -51 40499333;10220273212949 -51 40499269;-504372\
    90622463 -51 40499237;-2487681359851 -51 40498351;-38205989777093 -51 40498347;845033450937 -4\
    7 40498345;1673286988979 -50 40498342;-43689444342577 -51 40498309;-14746414262103 -51 4049824\
    5;-11805087696429 -51 40498181;-34753732658247 -51 40491183;-33056267402965 -50 40491180;51318\
    03828421 -48 40491179;-393162896231 -49 40491177;12886335939575 -50 40491174;-21634343053859 -\
    50 40491141;11037076964053 -51 40491077;-648386565963 -50 40491045;-35237229660047 -51 4049015\
    9;-788597734673 -48 40490156;6201857152111 -49 40490155;3349181170959 -49 40490153;25807297646\
    03 -49 40490150;4023480770265 -49 40490117;6424923355621 -51 40490053;-27933412904511 -51 4048\
    9989;18421830620869 -51 7272619;-10703046991265 -48 7272617;16521509132857 -51 7272615;4255172\
    2472891 -51 7272581;-25434397880075 -49 7272517;911183254067 -51 7272485;-16365084419183 -51 7\
    265452;404985107379 -50 7265451;-7706466330535 -50 7265449;18577387731227 -50 7265448;40190656\
    94345 -51 7265447;-4335662581209 -48 7265413;-13205143503751 -50 7265349;10623988331081 -51 72\
    65317;637535823137 -46 7265285;167343721073287 -51 7264428;5712106563407 -51 7264427;412389058\
    1311 -48 7264425;1401328783367 -45 7264424;13571482054223 -50 7264423;2789185312767 -51 726438\
    9;5222575174627 -47 7264325;64682574052481 -51 7264293;-99414886849487 -50 7261355;-4290117600\
    3493 -51 7261353;-106289511161143 -51 7261351;3977895744149 -50 7261317;8463792146749 -49 7261\
    221;-245568785385 -48 7261189;-6244883244611 -49 7074988;-7099370876751 -50 7074987;-144455168\
    11429 -50 7074985;-1303055326129 -49 7074983;8877765278203 -50 7074982;62726765593203 -51 7074\
    949;795219067969 -47 7074917;11930390547769 -50 7074885;390887187779 -47 7074821;1947605620796\
    1 -51 7070892;-2300515509435 -47 7070891;-2353389082975 -50 7070889;-8087478065129 -50 7070887;\
    20551864887937 -51 7070886;-17303053758017 -51 7070853;2656165578065 -47 7070821;357968224926\
    33 -51 7070725;11610000985539 -51 7009452;9379064356743 -50 7009451;9387035934245 -49 7009449;\
    8506140857103 -50 7009447;80392182639923 -51 7009413;3100119939287 -47 7009381;4246268848247 -\
    48 7009349;15605604150879 -51 7009285;-1427287852547 -47 7007401;-27678249104177 -50 7007399;-\
    3989292583705 -47 7007333;-4267200280127 -50 7007237;-1321706952245 -50 6993068;-2103818387381\
    9 -50 6993067;-10848252285089 -50 6993065;-45500149523287 -51 6993063;-2868749162939 -51 69929\
    97;205104987305 -46 6992965;5894497985663 -50 6992901;10551819416801 -50 6991020;-448930027449\
    1 -50 6991019;-1860144665271 -48 6991017;7918726700957 -51 6991015;60234491061825 -50 6990949;\
    69379130521951 -51 6990885;20117627477217 -50 6990853;14437239368649 -50 3012779;-249636996106\
    53 -48 3012776;-55107092042587 -50 3012774;-6919607358351 -47 3012709;7535656337107 -49 301267\
    7;2083331834179 -50 3012645;24221448565929 -51 3011755;-994600470849 -51 3011752;1519281699497\
    9 -51 3011750;-27902418075533 -51 3011685;3368603970357 -48 3011653;-17506952936949 -50 301158\
    9;-12621494554433 -51 2996395;884572582525 -51 2996393;5649648964017 -51 2996392;-408179618593\
    95 -51 2996390;18571152401873 -51 2996325;-12713758044443 -50 2996293;36539977089711 -51 29962\
    61;-295045571371 -50 2995371;-18791590729017 -50 2995369;-10497448328229 -49 2995305;-49868884\
    928257 -51 2995301;55767977923209 -51 2995273;-43619996093753 -50 2995269;-15911191704003 -51 \
    2995205;51603374678999 -51 2487435;46500431517855 -51 2487432;18618048903639 -48 2487430;12734\
    0551079939 -51 2487429;1734155789995 -47 27023103437602816;-30060375109493 -51 270231034375741\
    44;-29168620790101 -51 27023103437570560;-14026970980153 -51 27023103437570112;-1560544420639 \
    -51 27023103437570056;13015665311931 -51 27023103433408512;-818168988405 -46 27023103433379840;\
    -1427289647327 -48 27023103433376256;10714727949467 -51 27023103433375808;-975673872901 -51 2\
    7023103433375752;6493278419653 -50 27023103429214208;-30147509049189 -51 27023103429185536;-61\
    747356628627 -51 27023103429181952;-1784797397511 -49 27023103429181504;-10232763033607 -51 27\
    023103429181448;17003288223983 -51 27023103359979520;2322278622297 -51 27023103359975936;-2852\
    649454801 -50 27023103359975488;17222148019653 -50 27023103359975432;-182495021419 -49 2702310\
    3292870656;7582084215649 -50 27023103292867072;4246393779739 -51 27023103292866624;-3062679350\
    3873 -51 27023103292866568;-11686542371839 -51 27023103158652928;-10221139856983 -51 270231031\
    58649344;438569795887 -50 27023103158648896;8674467753619 -51 27023103158648840"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 12 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ)
    orbit (12 : Fin 302) 12 290 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block344.matrixQ orbit (12 : Fin 302)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (12 : Fin 302) 12 64 226 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (12 : Fin
      302) 76 64 162 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (12 : Fin
      302) 140 64 98 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (12 : Fin
      302) 204 64 34 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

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

end EN.Certificate.ReplayResidualRows.BlockSource344UpperRows012Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource344UpperRows013Count001



open ReplayOrbitCoefficients.Generated.UpperBlock344

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock344.termSlice 13 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "1322414224371 -47 2973;1276524048\
    5589 -51 2974;506303048099 -51 2975;1058749501485 -49 2976;5013141942657 -50 2977;337448759578\
    75 -51 2978;13000101796607 -51 2979;-49331093088925 -51 2980;-462681860319 -48 2981;-809704222\
    957 -45 2982;254216846489 -51 2983;-14911413816521 -51 2984;-12411286558773 -51 2985;-17567275\
    208423 -50 2986;-5424835073889 -51 2987;-2881083082291 -50 2988;-62746315205893 -51 2989;-8891\
    82312909 -49 2990;-12124722058911 -51 2991;3069389521319 -51 2992;-1473242952053 -49 2993;-139\
    7731405349 -50 2994;-883836963547 -49 2995;15642090546969 -51 2996;2164537049517 -50 2997;5415\
    55501821 -47 2998;-5369914220567 -51 2999;8002794213641 -50 3000;-6941636408155 -50 3001;80244\
    6210409 -47 3002;-8403244213539 -51 3003;-3589143180517 -50 3004;2105998760253 -51 3005;-25875\
    11349471 -50 3006;-3899204629583 -49 3007;-5555205251351 -51 3008;-23738264522983 -51 3009;143\
    9896331661 -49 3010;-16990342801693 -51 3011;-9969515673639 -51 3012;-2212336882315 -51 3013;2\
    354534118947 -49 3014;12550529023835 -51 3015;23041280841051 -51 3016;-138782061345 -46 3017;-\
    2596306606869 -51 3018;18723246207641 -50 3019;34387851670387 -51 3020;-1449586299779 -51 3021;\
    -1632176325297 -50 3022;-729421915893 -47 3023;3305799838529 -50 3024;1306910891417 -48 3025;\
    273612928767 -50 3026;636462173199 -49 3027;670239218595 -51 3028;-10117592401595 -51 3029;-17\
    95852605507 -50 3030;19943306708163 -51 3031;867927797623 -51 3032;-6910118315077 -51 3033;128\
    63814670571 -51 3034;-1931722430579 -49 3035;395345440335 -51 3036"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (13 : Fin 302) 13 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (13 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (13 : Fin 302)) 4503599627370496 true 13 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-4560808511101 -51 3037;128597682\
    3117 -48 3038;589022108789 -49 3039;2060889528091 -49 3040;22226418220335 -51 3041;82197834584\
    43 -50 3042;-4639242987437 -50 3043;-7680656315225 -51 3044;-776468341073 -50 3045;76166953944\
    43 -51 3046;1090635052889 -47 3047;-3644317290339 -50 3048;-10800672244773 -50 3049;-140388454\
    87735 -51 3050;-4542831513315 -51 3051;-1831360482629 -49 3052;-4803721867875 -51 3053;3585601\
    238619 -51 3054;-125782995697 -46 3055;-1780390368435 -51 3056;-4243823908455 -49 3057;3437807\
    507919 -50 3058;-171893429715 -51 3059;33460000588589 -51 3060;4088189075031 -51 3061;55662621\
    10057 -49 3062;-3257833858835 -50 3063;17187426600085 -51 3064;5273412485081 -48 3065;26418870\
    217037 -51 3066;-2351561465333 -50 3067;-9627722014939 -51 3068;102429216633 -47 3069;-1278456\
    1208097 -51 3070;-3312528335421 -50 3071;-6449384392607 -51 3072;-3969117124311 -51 3073;18280\
    826920971 -51 3074;848589125135 -48 3075;-6027404705469 -51 3076;-5777354056783 -51 3077;69995\
    95058481 -51 3078;1888240690821 -51 3079;1494210701839 -49 3080;8816598433801 -51 3081;1207980\
    797191 -51 3082;1107775447413 -51 3083;1278579997371 -51 3084;4443580538111 -50 3085;731565812\
    287 -51 3086;-3410676628993 -51 3087;8276764504019 -51 3088;-217704967647 -51 3089;18689322637\
    93 -51 3090;-3301413815399 -49 3091;-11348621273909 -51 3092;-3281037798909 -50 3093;-30006226\
    7921 -51 3094;-6785689181471 -51 3095;-7114944116933 -51 3096;1037479532987 -48 3097;303155116\
    4161 -50 3098;1570432944495 -50 3099;8902500741817 -51 3100"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (13 : Fin 302) 77 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (13 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (13 : Fin 302)) 4503599627370496 true 77 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "8295673929541 -51 3101;-283757218\
    6833 -51 3102;4527664496513 -51 3103;-728086143903 -50 3104;2878384724311 -51 3105;43455543379\
    85 -50 3106;-4014066101339 -51 3107;-1672244045593 -50 3108;132223418423 -51 3109;-88374958089\
    55 -51 3110;11194880190491 -51 3111;-1147462143217 -49 3112;-3456441644629 -50 3113;-813483928\
    411 -51 3114;-649744561913 -47 3115;79727435535 -51 3116;17355847803303 -51 3117;406021323211\
    9 -49 3118;-6532485037563 -51 3119;-541540839405 -49 3120;1066604732295 -49 3121;869149604180\
    7 -51 3122;15888370373891 -51 3123;24897427903907 -51 3124;1177486950473 -49 3125;-17571082509\
    89 -51 3126;6842752204173 -51 3127;1151775535741 -48 3128;703098849969 -48 3129;-151200973876\
    9 -51 3130;2455238246919 -50 3131;10455039360031 -51 3132;-11376290612099 -50 3133;-1360937104\
    4761 -51 3134;5810006022443 -51 3135;3626537809429 -51 3136;1005023728843 -48 3137;-7645940435\
    587 -50 3138;3554410731931 -51 3139;5042189055315 -50 3140;-22231705222273 -51 3141;9348153930\
    649 -51 3142;3593242829673 -49 3143;-8328510145125 -51 3144;-1288906142807 -49 3145;1230434177\
    619 -50 3146;-302267188989 -49 3147;-6422262278555 -51 3148;3258141621809 -51 3149;-2491622295\
    6729 -51 3150;3416683474755 -50 3151;10326436339875 -50 3152;-2909236603549 -51 3153;208417189\
    33 -51 3154;3188631020691 -48 3155;8764819673997 -50 3156;7340994780671 -48 3157;-415767841202\
    7 -51 3158;-4615827029279 -51 3159;11170146944737 -51 3160;2707883094515 -51 3161;319002398236\
    9 -50 3162;-6786865680431 -50 3163;-11332871464911 -51 3164"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (13 : Fin 302) 141 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (13 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (13 : Fin 302)) 4503599627370496 true 141 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-23758846498023 -51 3165;-4497217\
    67095 -51 3166;632197433955 -49 3167;-908604306739 -47 3168;4115606501565 -49 3169;-6251213791\
    1 -45 3170;6137561176987 -51 3171;-6823117412507 -50 3172;6425962530755 -50 3173;-60720635999\
    7 -48 3174;3983868075963 -51 3175;8227777813147 -51 3176;10870118126663 -51 3177;-34575327397\
    5 -51 3178;-8792448716813 -50 3179;5219835076997 -51 3180;178428187045 -47 3181;5122389144361 \
    -51 3182;-77267887973 -47 3183;-232589252503 -46 3184;-6725225891071 -51 3185;-6560758692191 -\
    50 3186;-960734823637 -46 3187;-18129867560879 -51 3188;-15318391336759 -50 3189;-969655152590\
    1 -50 3190;1892971052705 -50 3191;-34093453688527 -51 3192;-3874353959143 -48 3193;-9248206340\
    91 -48 3194;-2955933369349 -51 3195;-3035948895019 -49 3196;7846054320355 -51 3197;-1071831749\
    8705 -50 3198;-2469047819153 -51 3199;-11888770730639 -51 3200;-2697404348541 -51 3201;-214116\
    5058709 -49 3202;8905049710947 -50 3203;-8502830777991 -51 3204;-3042243175789 -51 3205;472583\
    3670965 -51 3206;1162812506723 -48 3207;25630991215255 -51 3208;25983615533739 -51 3209;486646\
    4478569 -51 3210;-15735855134891 -51 3211;-17287020280613 -51 3212;1293427427779 -51 3213;3613\
    859035097 -50 3214;-2036714213797 -49 3215;7692613129327 -50 3216;-7513907308307 -51 3217;-147\
    6824513427 -50 3218;-2269792403709 -51 3219;-560579127501 -48 3220;-1248116039587 -51 3221;383\
    7991274801 -50 3222;-17889226207 -43 3223;-3375325229085 -50 3224;1868880106585 -51 3225;-5101\
    6974161 -51 3226;206459713885 -47 3227;1081821683117 -50 3228"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (13 : Fin 302) 205 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (13 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (13 : Fin 302)) 4503599627370496 true 205 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "11896424806435 -51 3229;336244379\
    2325 -50 3230;4257527672441 -51 3231;3232728893563 -50 3232;-15818203929483 -51 3233;-58521301\
    27509 -51 3234;2336501275507 -50 3235;-130805297265 -48 3236;697220121825 -47 3237;17484142419\
    93 -49 3238;-8117530722781 -51 3239;-17882325131 -51 3240;-577820939511 -48 3241;-49155443189\
    1 -50 3242;4923803053291 -51 3243;3246918569773 -51 3244;9338970709319 -51 3245;2044350559691 \
    -50 3246;-2555785073087 -49 3247;151521786245 -46 3248;6879958238351 -50 3249;-2673870227065 -\
    51 3250;-1479305716449 -48 3251;7170243679287 -51 3252;-17336179154799 -51 3253;899529542397 -\
    51 3254;391697203033 -46 3255;-77630702391 -50 3256;-6668485742163 -50 3257;23128215926705 -5\
    1 3258;2048143942955 -51 3259;-2983944102835 -50 3260;2663278599137 -50 3261"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (13 : Fin 302) 269 33 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (13 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (13 : Fin 302)) 4503599627370496 true 269 33 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "23128215926705 -51 27036851835503104;-173\
    36179154799 -51 27036851833405952;7170243679287 -51 27036851829211648;-77630702391 -50 2703685\
    1827114496;391697203033 -46 27036851825017344;-1479305716449 -48 27036851690799616;26632785991\
    37 -50 27036851623690752;2048143942955 -51 27036851493670912;-2983944102835 -50 27036851489473\
    024;899529542397 -51 27036851359453184;-6668485742163 -50 27036851355255296;697220121825 -47 2\
    7036847672688640;-130805297265 -48 27036847672659968;2336501275507 -50 27036847668465664;49238\
    03053291 -51 27036847339208768;-2555785073087 -49 27036847337111616;3232728893563 -50 27036847\
    332950016;-17882325131 -51 27036847332921344;-491554431891 -50 27036847332917312;-267387022706\
    5 -51 27036847328723008;3246918569773 -51 27036847322431552;-15818203929483 -51 27036847265841\
    152;-8117530722781 -51 27036847265812480;151521786245 -46 27036847261614592;9338970709319 -51 \
    27036847255322688;4257527672441 -51 27036847198732288;1748414241993 -49 27036847198703616;6879\
    958238351 -50 27036847194505728;-577820939511 -48 27036847188213824;-5852130127509 -51 2703684\
    7064485888;2044350559691 -50 27036847053996096;3362443792325 -50 27036845181239360;-1788922620\
    7 -43 27036845181239297;1868880106585 -51 27036845174947848;-3375325229085 -50 270368450470216\
    32;11896424806435 -51 27036845047021569;1081821683117 -50 27036845040734208;206459713885 -47 2\
    7036845040730624;3837991274801 -50 27036845040730176;-51016974161 -51 27036845040730120;-67252\
    25891071 -51 27034513091624960;178428187045 -47 27034513087430656;5122389144361 -51 2703451308\
    5333504;-77267887973 -47 27034513083236352;-232589252503 -46 27034513079042048;5219835076997 -\
    51 27034513076944896;3613859035097 -50 27034513020289536;-1248116039587 -51 27034513020289088;\
    -2036714213797 -49 27034513018191936;-2269792403709 -51 27034513016094784;10870118126663 -51 2\
    7034513009836032;1293427427779 -51 27034513009803776;-560579127501 -48 27034513009803328;76926\
    13129327 -50 27034513007706176;-345753273975 -51 27034512942727168;-7513907308307 -51 27034512\
    940597312;-8792448716813 -50 27034512810606592;8227777813147 -51 27034512808509440;-1728702028\
    0613 -51 27034512806380032;-1476824513427 -50 27034512806379584;132223418423 -51 2703450651492\
    7616;-8837495808955 -51 27034506510733312;11194880190491 -51 27034506508636160;-728086143903 -\
    50 27034506506539008;4527664496513 -51 27034506502344704;-4014066101339 -51 27034506498150400;\
    4345554337985 -50 27034506496053248;2878384724311 -51 27034506368155648;-1672244045593 -50 270\
    34506361835520;-2837572186833 -51 27034506294726656;-2141165058709 -49 27034504434549248;-3035\
    948895019 -49 27034504430354944;7846054320355 -51 27034504428257792;-11888770730639 -51 270345\
    04426160640;-10718317498705 -50 27034504417772032;-2697404348541 -51 27034504359051776;-246904\
    7819153 -51 27034504350663168;3983868075963 -51 27034504233226240;-6823117412507 -50 270345042\
    29031936;6137561176987 -51 27034504226934784;-908604306739 -47 27034504224837632;-295593336934\
    9 -51 27034504224834048;4115606501565 -49 27034504220643328;632197433955 -49 27034504218546176;\
    6425962530755 -50 27034504216449024;-924820634091 -48 27034504216445440;-607206359997 -48 270\
    34504214351872;-62512137911 -45 27034504210157568;3258141621809 -51 27034375585530368;-6422262\
    278555 -51 27034375577141760;9348153930649 -51 27034375570850304;-1288906142807 -49 2703437556\
    8753152;6044461173567 -51 27034375436664832;625899799641 -50 27034375434535424;-2223170522227\
    3 -51 27034375367426560;-11348621273909 -51 27034373505187840;-11336722997803 -51 270343734988\
    96384;-217704967647 -51 27034373496799232;8276764504019 -51 27034373490507776;731565812287 -5\
    1 27034373423398912;8902500741817 -51 27034373303832576;8295673929541 -51 27034373299638272;15\
    70432944495 -50 27034373297541120;-6785689181471 -51 27034373295443968;5476484447229 -51 27034\
    373289181184;-300062267921 -51 27034373289152512;1037479532987 -48 27034373287055360;303155116\
    4161 -50 27034373284958208;-7114944116933 -51 27034373282861056;1278579997371 -51 270343731549\
    63456;-3281037798909 -50 27034373148643328;6999595058481 -51 27034356115574784;1107775447413 -\
    51 27034356115571200;-5777354056783 -51 27034356109279296;1494210701839 -49 27034356107186176;\
    1207980797191 -51 27034356107182592;1888240690821 -51 27034356102988288;-6027404705469 -51 270\
    34355968774144;8816598433801 -51 27034355968770560;-449721767095 -51 27025923219947520;-678686\
    5680431 -50 27025923217850368;-11332871464911 -51 27025923215753216;-23758846498023 -51 270259\
    23213656064;3190023982369 -50 27025923211558912;-3042243175789 -51 27025923083599936;-15735855\
    134891 -51 27025923083599880;25983615533739 -51 27025923081502728;-4615827029279 -51 270259230\
    77341184;-8502830777991 -51 27025923077308480;4866464478569 -51 27025923077308424;472583367096\
    5 -51 27025923073114120;2707883094515 -51 27025922945220608;-4157678412027 -51 270259229431234\
    56;8905049710947 -50 27025922938896448;25630991215255 -51 27025922938896392;11170146944737 -5\
    1 27025922876014592;1162812506723 -48 27025922871787528;395345440335 -51 27025714846924800;-45\
    60808511101 -51 27025714844827648;12863814670571 -51 27025714842730496;-1931722430579 -49 2702\
    5714838536192;-6910118315077 -51 27025714836439040;19943306708163 -51 27025714769330176;182808\
    26920971 -51 27025714712678400;848589125135 -48 27025714710581248;102429216633 -47 27025714708\
    484096;-12784561208097 -51 27025714704289792;-1795852605507 -50 27025714702221312;-96277220149\
    39 -51 27025714702192640;-6449384392607 -51 27025714700095488;-3312528335421 -50 2702571469799\
    8336;867927797623 -51 27025714635112448;-3969117124311 -51 27025714630889472;-10117592401595 -\
    51 27025714500894720;-2351561465333 -50 27025714496671744;-3874353959143 -48 27025712900735040;\
    -15318391336759 -50 27025712896540736;-18129867560879 -51 27025712766517312;-6560758692191 -5\
    0 27025712762323008;-9696551525901 -50 27025712695214144;1892971052705 -50 27025712565190720;-\
    34093453688527 -51 27025712560996416;3416683474755 -50 27025712493891584;7340994780671 -48 270\
    25712493888000;-960734823637 -46 27025712493887552;-24916222956729 -51 27025712489697280;20841\
    718933 -51 27025712489693696;10326436339875 -50 27025712487596544;8764819673997 -50 2702571248\
    3405824;3188631020691 -48 27025712483402240;-2909236603549 -51 27025712481305088;245523824691\
    9 -50 27025646395883520;703098849969 -48 27025646393786368;10455039360031 -51 2702564632667750\
    4;-1512009738769 -51 27025646192459776;1151775535741 -48 27025646058242048;3554410731931 -51 2\
    7025645993197632;-1757108250989 -51 27025645991133184;-13609371044761 -51 27025645991100480;50\
    42189055315 -50 27025645989003328;5810006022443 -51 27025645984809024;-7645940435587 -50 27025\
    645980614720;3626537809429 -51 27025645978517568;1177486950473 -49 27025645924024320;-11376290\
    612099 -50 27025645911408704;6842752204173 -51 27025645789806592;1005023728843 -48 27025645777\
    190976;3437807507919 -50 27025641899589632;-4243823908455 -49 27025641897492480;-178039036843\
    5 -51 27025641895395328;-125782995697 -46 27025641891201024;-4803721867875 -51 270256416961658\
    88;3585601238619 -51 27025641689874432;-729421915893 -47 27025641496904192;-1831360482629 -49 \
    27025641494839296;-1632176325297 -50 27025641494807040;670239218595 -51 27025641492709888;-454\
    2831513315 -51 27025641488547840;636462173199 -49 27025641488515584;273612928767 -50 270256414\
    84321280;1306910891417 -48 27025641482224128;-1449586299779 -51 27025641478029824;330579983852\
    9 -50 27025641475932672;15888370373891 -51 27025354203856960;-649744561913 -47 270253542017598\
    08;-6532485037563 -51 27025354197565504;-3456441644629 -50 27025354130456640;24897427903907 -5\
    1 27025353996238912;17355847803303 -51 27025353732001792;1066604732295 -49 27025353727803456;-\
    2596306606869 -51 27023655408009216;71834344085669 -51 27023655403814912;-138782061345 -46 270\
    23655399620608;4088189075031 -51 27023655273759232;26418870217037 -51 27023655271662080;527341\
    2485081 -48 27023655269564928;32459417316839 -51 27023655265402880;33460000588589 -51 27023655\
    265370624;17187426600085 -51 27023655263273472;5566262110057 -49 27023655261176320;12550529023\
    835 -51 27023655198294016;-3257833858835 -50 27023655194067456;-2212336882315 -51 270236551311\
    85152;-171893429715 -51 27023655126958592;-5369914220567 -51 27023653059170304;-3165405332443 \
    -50 27023653054976000;-1473242952053 -49 27023653050781696;6496981064085 -50 27023653046587392;\
    15642090546969 -51 27023653044490240;3069389521319 -51 27023652910272512;-4639242987437 -50 2\
    7023234635399680;-776468341073 -50 27023234631205376;1090635052889 -47 27023234564096512;58902\
    2108789 -49 27023234496987648;-14038845487735 -51 27023234429878784;-10800672244773 -50 270232\
    34362769920;-23738264522983 -51 27023234232750080;-8403244213539 -51 27023234228555776;2222641\
    8220335 -51 27023234228552192;2105998760253 -51 27023234226458624;-6941636408155 -50 270232342\
    24361472;-9969515673639 -51 27023234222264320;-16990342801693 -51 27023234220167168;-389920462\
    9583 -49 27023234215972864;33744875957875 -51 27023103504711680;1058749501485 -49 270231035005\
    17376;12765240485589 -51 27023103496323072;-12124722058911 -51 27023103303356416;-149114138165\
    21 -51 27023103299162112;-809704222957 -45 27023103294967808;-62746315205893 -51 2702310329287\
    0656;-2881083082291 -50 27023103290773504;-17567275208423 -50 27023103288676352;-4933109308892\
    5 -51 27023103154458624;-889182312909 -49 22518472879641088;5013141942657 -50 2251847287963750\
    4;-3644317290339 -50 22518472879637056;1439896331661 -49 22518472879637000;8691496041807 -51 2\
    2518472879636993;254216846489 -51 22518472877543936;8219783458443 -50 22518472877539904;-35891\
    43180517 -50 22518472877539848;79727435535 -51 22518472877539841;-462681860319 -48 22518472873\
    349632;2060889528091 -49 22518472873345600;802446210409 -47 22518472873345544;-813483928411 -5\
    1 22518472873345537;-5424835073889 -51 22518472871252480;506303048099 -51 22518472871248896;76\
    16695394443 -51 22518472871248448;-5555205251351 -51 22518472871248392;-541540839405 -49 22518\
    472871248385;-12411286558773 -51 22518472869155328;1322414224371 -47 22518472869151744;-768065\
    6315225 -51 22518472869151296;-2587511349471 -50 22518472869151240;4060213232119 -49 225184728\
    69151233;13000101796607 -51 22518472734937600;1285976823117 -48 22518472734933568;800279421364\
    1 -50 22518472734933512;-1147462143217 -49 22518472734933505"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 13 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ)
    orbit (13 : Fin 302) 13 289 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block344.matrixQ orbit (13 : Fin 302)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (13 : Fin 302) 13 64 225 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (13 : Fin
      302) 77 64 161 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (13 : Fin
      302) 141 64 97 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (13 : Fin
      302) 205 64 33 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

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

end EN.Certificate.ReplayResidualRows.BlockSource344UpperRows013Count001
end
end

/- ENReplay.Coefficients.BlockSource344UpperRows014Count001 -/
section
section
namespace EN.Certificate.ReplayResidualRows.BlockSource344UpperRows014Count001



open ReplayOrbitCoefficients.Generated.UpperBlock344

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock344.termSlice 14 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "147276309039461 -51 3262;59283519\
    6609 -46 3263;15031061873027 -51 3264;26705330881007 -50 3265;124499798226449 -51 3266;9791970\
    8813 -44 3267;-83876661532017 -51 3268;-8384653699931 -51 3269;-2788483828259 -46 3270;-463175\
    799515 -46 3271;-80020902596985 -51 3272;-10634483714387 -51 3273;-19213063983947 -49 3274;-97\
    05469046041 -50 3275;-15446204089077 -51 3276;-181545600293573 -51 3277;-12602375537313 -50 32\
    78;-112933126883327 -51 3279;-4447950397267 -49 3280;23029827625669 -51 3281;-79374847589013 -\
    51 3282;15530371407867 -51 3283;-3254969111423 -48 3284;38350965244393 -51 3285;2674846597445\
    9 -51 3286;-4833564201565 -50 3287;136016090825 -48 3288;-919440795339 -50 3289;-700931625817 \
    -48 3290;-21039613497189 -51 3291;2301691408527 -51 3292;-10164316210855 -50 3293;169376233406\
    19 -51 3294;-47395067545317 -51 3295;-31240728025431 -50 3296;-43318935844319 -50 3297;1427128\
    5397495 -50 3298;3527494886675 -48 3299;-9758155542453 -49 3300;-904337168507 -46 3301;-753378\
    1750683 -48 3302;48941853134847 -51 3303;-13884185305943 -49 3304;-29142665043941 -50 3305;302\
    88984223479 -51 3306;-2799949202093 -49 3307;-13842966496199 -51 3308;50354345206913 -51 3309;\
    29624016880721 -50 3310;-14167077396601 -51 3311;7861420357511 -50 3312;-1989667181033 -50 331\
    3;145882246029 -51 3314;58792400149773 -51 3315;6983465256461 -50 3316;-12440438723933 -51 331\
    7;10497106954363 -51 3318;13751270943613 -51 3319;7471480435989 -49 3320;-27535840600215 -51 3\
    321;-24411000453461 -51 3322;-29991460778199 -51 3323;-15688658770655 -51 3324;7923593254677 -\
    49 3325"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (14 : Fin 302) 14 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (14 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (14 : Fin 302)) 4503599627370496 true 14 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "27589015664305 -51 3326;-25056859\
    0525 -47 3327;27296522319949 -50 3328;53755082392737 -51 3329;-7660151321685 -50 3330;-2494213\
    6788935 -51 3331;-7611878601061 -50 3332;534295520501 -45 3333;925421893129 -47 3334;131997353\
    2003 -49 3335;-312400841281 -47 3336;33447856173217 -50 3337;2219696999593 -47 3338;3015137202\
    3801 -51 3339;-17955920730863 -50 3340;-43365744095343 -51 3341;-13846843005467 -51 3342;-5934\
    4668017311 -51 3343;-54577583046851 -51 3344;-4420993877135 -51 3345;12247044250525 -50 3346;-\
    727447477235 -48 3347;42806892353691 -50 3348;40814524046271 -50 3349;-1620039930719 -50 3350;\
    -28732745592665 -51 3351;-274674119443 -48 3352;-17467829883379 -49 3353;-9319877441593 -50 33\
    54;5948299423799 -49 3355;12204748411525 -51 3356;-5479378199431 -51 3357;-18294002459745 -51 \
    3358;6143999542305 -50 3359;-21122663872371 -50 3360;6128649016165 -51 3361;-6675726588391 -5\
    0 3362;760138408361 -46 3363;698208116067 -49 3364;-879863566415 -49 3365;-3786233193313 -49 3\
    366;-6510891735385 -51 3367;-6438212340993 -51 3368;1860346446667 -48 3369;-1728063133923 -50 \
    3370;-7457494299353 -50 3371;15562515587699 -51 3372;13211078166507 -50 3373;-76675210501485 -\
    51 3374;9750743551079 -50 3375;8240987614211 -51 3376;-15206431713931 -51 3377;36981282978695 \
    -51 3378;-12354767375697 -50 3379;-1057742414015 -48 3380;1556655853869 -48 3381;424701971833\
    3 -48 3382;-16343077038753 -51 3383;-2868465089939 -48 3384;-20905620358529 -51 3385;-30183286\
    69987 -49 3386;-10307113047567 -51 3387;36898390076199 -51 3388;1043142523397 -49 3389"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (14 : Fin 302) 78 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (14 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (14 : Fin 302)) 4503599627370496 true 78 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "16211545254373 -50 3390;418740613\
    49873 -51 3391;15448297621253 -51 3392;2474292155561 -49 3393;-4679404830053 -49 3394;94166129\
    26097 -51 3395;1539860216009 -51 3396;11947701386865 -51 3397;1972625514257 -51 3398;180737044\
    7875 -49 3399;4133995012405 -51 3400;13875959833101 -51 3401;-9466497715233 -51 3402;583674880\
    3413 -50 3403;19386030624061 -51 3404;5138732788419 -49 3405;-26447768312737 -51 3406;-2919879\
    74301 -50 3407;-970133335111 -47 3408;-12277068905261 -51 3409;-3089649269641 -49 3410;1876571\
    5394691 -51 3411;2379980040477 -51 3412;18803418462557 -50 3413;35079095690487 -51 3414;-15150\
    27630289 -50 3415;10042266950407 -48 3416;30925895609169 -51 3417;12445086334963 -50 3418;5922\
    51533397 -49 3419;43524291909357 -51 3420;-5519485525751 -49 3421;-29470238892881 -51 3422;316\
    03610496715 -51 3423;-4386588798327 -51 3424;12466420797305 -50 3425;-5193131557489 -47 3426;-\
    3779810673973 -51 3427;-26047395650985 -51 3428;-75636400637637 -51 3429;2703620203735 -47 343\
    0;-529997064659 -50 3431;-32033071291061 -51 3432;16689651202643 -51 3433;-526036965849 -51 34\
    34;78500183885 -45 3435;22095785142001 -50 3436;-18445078857205 -49 3437;45294266120201 -51 34\
    38;5693510327317 -48 3439;43280105023421 -51 3440;1034040279527 -45 3441;48359863000395 -51 34\
    42;18959108103329 -49 3443;142674289516435 -51 3444;215812867941903 -51 3445;-1048841667207 -4\
    7 3446;1161970275555 -51 3447;-42882378000901 -51 3448;-29339379486135 -51 3449;-2023541879781\
    9 -51 3450;17273755974309 -51 3451;-136993922218183 -51 3452;-507702010493 -44 3453"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (14 : Fin 302) 142 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (14 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (14 : Fin 302)) 4503599627370496 true 142 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-23841346322791 -50 3454;-1085714\
    7464467 -51 3455;55084561917335 -51 3456;-11021761698039 -51 3457;26081298730379 -50 3458;6093\
    1210201 -48 3459;21572476533733 -51 3460;54713875597145 -51 3461;-236331815701 -47 3462;542584\
    81649445 -51 3463;-10702140330909 -50 3464;-26104190796843 -51 3465;-12179146785105 -51 3466;2\
    740494841419 -48 3467;-4583956418925 -50 3468;13984403777515 -51 3469;573258963591 -45 3470;-4\
    801358286803 -50 3471;-26131902689287 -51 3472;-19977460506037 -51 3473;19222633210117 -51 347\
    4;-80726429100117 -51 3475;-14285200741139 -49 3476;-2957854143285 -49 3477;-53964012481255 -5\
    1 3478;-97984474628811 -51 3479;-82681008104671 -51 3480;-18820786636007 -47 3481;-24372213058\
    343 -50 3482;-826871813099 -49 3483;4122410092739 -50 3484;5992682688641 -51 3485;-12525752970\
    003 -49 3486;-13343561964599 -50 3487;-11231339969235 -49 3488;-9293799053683 -49 3489;-198466\
    14080657 -50 3490;1368602849339 -51 3491;2874793085955 -50 3492;20698535305279 -51 3493;336018\
    3104477 -50 3494;5839163583667 -50 3495;-7124284376583 -51 3496;32484959163123 -50 3497;149778\
    13377423 -51 3498;-54569337852295 -51 3499;-12582483447105 -51 3500;12819677115531 -50 3501;30\
    69004477213 -50 3502;-38128132651 -45 3503;-5628402022401 -49 3504;-5508946970769 -50 3505;850\
    1841626415 -50 3506;16223335095461 -50 3507;-9349574387139 -50 3508;-449130761821 -45 3509;343\
    3625314779 -49 3510;17474524705515 -51 3511;-6650394352079 -51 3512;-26731995823643 -51 3513;-\
    576421108507 -46 3514;29243266710639 -51 3515;-5132855970285 -50 3516;46309014270043 -51 3517"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (14 : Fin 302) 206 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (14 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (14 : Fin 302)) 4503599627370496 true 206 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-32125211294997 -51 3518;91478992\
    40987 -51 3519;-28518111628605 -51 3520;-10162820419807 -49 3521;-9622999110675 -51 3522;-1071\
    5788414199 -51 3523;-3666970190101 -51 3524;25231633177521 -51 3525;13124445204827 -50 3526;-1\
    645952154341 -51 3527;-7439870660915 -50 3528;6993931878245 -49 3529;-3743952697477 -49 3530;4\
    108619794443 -51 3531;664747334999 -50 3532;-1049310733781 -50 3533;4948813194897 -50 3534;394\
    16785167829 -51 3535;-550149391779 -50 3536;25897734311755 -51 3537;-51952667089495 -51 3538;-\
    4710620424461 -51 3539;2262428333953 -49 3540;-68863613241599 -51 3541;2990511649083 -50 3542;\
    -8028401409409 -49 3543;-10001415483267 -50 3544;772548904375 -51 3545;-70642371029 -43 3546;1\
    9816968074675 -51 3547;43831699981087 -51 3548;-1306256147401 -48 3549"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (14 : Fin 302) 270 32 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (14 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (14 : Fin 302)) 4503599627370496 true 270 32 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-70642371029 -43 46005615;-1000141548326\
    7 -50 46005613;-8028401409409 -49 46005611;-68863613241599 -51 46005547;2262428333953 -49 4600\
    5515;-4710620424461 -51 46005451;-1306256147401 -48 46005387;43831699981087 -51 46005355;19816\
    968074675 -51 46005323;772548904375 -51 46005291;2990511649083 -50 46005259;39416785167829 -5\
    1 46004591;-1049310733781 -50 46004589;664747334999 -50 46004587;4108619794443 -51 46004523;-3\
    743952697477 -49 46004491;6993931878245 -49 46004427;-51952667089495 -51 46004363;258977343117\
    55 -51 46004331;-550149391779 -50 46004299;4948813194897 -50 46004267;5391165746855 -49 460035\
    65;-10715788414199 -51 46003563;-43397852950435 -51 46003339;-42297233833569 -51 46003307;3539\
    6789650641 -51 46003275;-9622999110675 -51 46003211;10797791238415 -51 46002541;-2673199582364\
    3 -51 46002539;-7325343294741 -50 46002315;9914654979491 -49 46002283;1734394659273 -50 460022\
    51;16223335095461 -50 46001519;-5508946970769 -50 46001517;-5628402022401 -49 46001515;-113031\
    79901059 -50 46001291;433762841049 -47 46001259;4421199805725 -51 46001195;-38128132651 -45 46\
    001163;32484959163123 -50 46000495;5839163583667 -50 46000493;3360183104477 -50 46000491;-4233\
    850318377 -48 46000267;20727399549333 -51 46000235;-1438920381811 -49 46000171;-1123133996923\
    5 -49 45935983;-13343561964599 -50 45935981;-12525752970003 -49 45935979;-19846614080657 -50 4\
    5935915;-9293799053683 -49 45935883;4122410092739 -50 45935755;-826871813099 -49 45935723;-243\
    72213058343 -50 45935659;5992682688641 -51 45935627;-97984474628811 -51 45934959;-539640124812\
    55 -51 45934957;-2957854143285 -49 45934955;-18820786636007 -47 45934891;-82681008104671 -51 4\
    5934859;-14285200741139 -49 45934731;-80726429100117 -51 45934699;19222633210117 -51 45934635;\
    13984403777515 -51 45610351;-4801358286803 -50 45610349;-4583956418925 -50 45610347;-199774605\
    06037 -51 45610251;573258963591 -45 45610219;-26131902689287 -51 45610187;-26104190796843 -51 \
    45610123;-12179146785105 -51 45610091;-10702140330909 -50 45610059;2740494841419 -48 45609995;\
    60931210201 -48 45609327;54713875597145 -51 45609325;26081298730379 -50 45609323;5425848164944\
    5 -51 45609227;21572476533733 -51 45609195;-236331815701 -47 45609163;55084561917335 -51 45609\
    099;-11021761698039 -51 45609067;-10857147464467 -51 45609035;11947701386865 -51 45608303;9416\
    612926097 -51 45608301;-4679404830053 -49 45608299;1807370447875 -49 45608203;1972625514257 -5\
    1 45608171;1539860216009 -51 45608139;15448297621253 -51 45608075;41874061349873 -51 45608043;\
    16211545254373 -50 45607979;2474292155561 -49 45607947;-10307113047567 -51 45607279;-209056203\
    58529 -51 45607277;-2868465089939 -48 45607275;1043142523397 -49 45607179;36898390076199 -51 4\
    5607147;-3018328669987 -49 45607115;-16343077038753 -51 45607051;4247019718333 -48 45607019;15\
    56655853869 -48 45606955;-526036965849 -51 45544815;22095785142001 -50 45544813;1668965120264\
    3 -51 45544811;-18445078857205 -49 45544715;78500183885 -45 45544683;2703620203735 -47 4554458\
    7;-529997064659 -50 45544555;-75636400637637 -51 45544523;-32033071291061 -51 45544459;1246642\
    0797305 -50 45543791;-3779810673973 -51 45543789;-4386588798327 -51 45543787;-26047395650985 -\
    51 45543691;-5193131557489 -47 45543659;-29470238892881 -51 45543563;31603610496715 -51 455435\
    31;-5519485525751 -49 45543499;36981282978695 -51 45542767;-15206431713931 -51 45542765;824098\
    7614211 -51 45542763;-1057742414015 -48 45542667;-12354767375697 -50 45542635;-76675210501485 \
    -51 45542539;13211078166507 -50 45542507;15562515587699 -51 45542443;9750743551079 -50 4554241\
    1;1860346446667 -48 45541743;-6438212340993 -51 45541741;-6510891735385 -51 45541739;-74574942\
    99353 -50 45541643;-1728063133923 -50 45541611;-3786233193313 -49 45541515;-879863566415 -49 4\
    5541483;698208116067 -49 45541419;17273755974309 -51 45479279;-136993922218183 -51 45479277;-2\
    0235418797819 -51 45479275;-23841346322791 -50 45479179;-507702010493 -44 45479115;11619702755\
    55 -51 45479051;-42882378000901 -51 45479019;-1048841667207 -47 45478987;-29339379486135 -51 4\
    5478923;48359863000395 -51 45478159;215812867941903 -51 45478155;18959108103329 -49 45478154;1\
    034040279527 -45 45478152;142674289516435 -51 45478088;5693510327317 -48 45478027;452942661202\
    01 -51 45477963;43280105023421 -51 45477960;-6675726588391 -50 45473039;760138408361 -46 45473\
    035;-21122663872371 -50 45473034;6143999542305 -50 45473032;6128649016165 -51 45472968;-547937\
    8199431 -51 45472936;12204748411525 -51 45472840;-18294002459745 -51 45472808;5948299423799 -4\
    9 45472776;-17467829883379 -49 45470861;-9319877441593 -50 45470859;40814524046271 -50 4547085\
    8;-28732745592665 -51 45470853;-1620039930719 -50 45470852;42806892353691 -50 45470792;-274674\
    119443 -48 45470788;-727447477235 -48 45470724;12445086334963 -50 45413743;592251533397 -49 45\
    413741;30925895609169 -51 45413739;43524291909357 -51 45413643;35079095690487 -51 45413515;-15\
    15027630289 -50 45413483;18803418462557 -50 45413451;10042266950407 -48 45413387;-122770689052\
    61 -51 45412623;2379980040477 -51 45412619;18765715394691 -51 45412618;-291987974301 -50 45412\
    616;5836748803413 -50 45412491;13875959833101 -51 45412427;5138732788419 -49 45412424;-4420993\
    877135 -51 45407503;12247044250525 -50 45407499;-54577583046851 -51 45407498;-59344668017311 -\
    51 45407496;-43365744095343 -51 45407400;-17955920730863 -50 45407304;-13846843005467 -51 4540\
    7272;30151372023801 -51 45407240;33447856173217 -50 45405455;2219696999593 -47 45405451;131997\
    3532003 -49 45405450;534295520501 -45 45405448;-24942136788935 -51 45405352;53755082392737 -5\
    1 45405256;-250568590525 -47 45405192;-15688658770655 -51 45346031;7923593254677 -49 45346027;\
    -24411000453461 -51 45346026;-27535840600215 -51 45346023;-29991460778199 -51 45345991;1375127\
    0943613 -51 45345931;10497106954363 -51 45345895;7471480435989 -49 45345803;-12440438723933 -5\
    1 45345799;58792400149773 -51 45343949;6983465256461 -50 45343947;-1989667181033 -50 45343946;\
    145882246029 -51 45343943;7861420357511 -50 45343942;-14167077396601 -51 45343910;296240168807\
    21 -50 45343847;50354345206913 -51 45343750;-70642371029 -43 45084015;-10001415483267 -50 4508\
    4013;-8028401409409 -49 45084011;-1306256147401 -48 45083947;43831699981087 -51 45083915;19816\
    968074675 -51 45083883;772548904375 -51 45083851;-68863613241599 -51 45083787;2262428333953 -4\
    9 45083755;-4710620424461 -51 45083691;2990511649083 -50 45083659;39416785167829 -51 45082991;\
    -1049310733781 -50 45082989;664747334999 -50 45082987;-51952667089495 -51 45082923;25897734311\
    755 -51 45082891;-550149391779 -50 45082859;4948813194897 -50 45082827;4108619794443 -51 45082\
    763;-3743952697477 -49 45082731;6993931878245 -49 45082667;-3666970190101 -51 44954991;2523163\
    3177521 -51 44954989;-10715788414199 -51 44954987;-1645952154341 -51 44954923;-7439870660915 -\
    50 44954891;13124445204827 -50 44954827;-28518111628605 -51 44954763;-10162820419807 -49 44954\
    731;9147899240987 -51 44954699;-9622999110675 -51 44954635;-576421108507 -46 44953871;46309014\
    270043 -51 44953869;-32125211294997 -51 44953867;29243266710639 -51 44953865;-26731995823643 -\
    51 44953864;-5132855970285 -50 44953800;17474524705515 -51 44953736;3433625314779 -49 44953675;\
    -6650394352079 -51 44953672;16223335095461 -50 44948751;-449130761821 -45 44948749;-934957438\
    7139 -50 44948747;-5508946970769 -50 44948745;-5628402022401 -49 44948744;8501841626415 -50 44\
    948680;3069004477213 -50 44948616;12819677115531 -50 44948552;-38128132651 -45 44948520;-12582\
    483447105 -51 44948488;32484959163123 -50 44946703;-54569337852295 -51 44946701;1497781337742\
    3 -51 44946699;5839163583667 -50 44946697;3360183104477 -50 44946696;-7124284376583 -51 449466\
    32;20698535305279 -51 44946568;2874793085955 -50 44946504;1368602849339 -51 44946440;-19846614\
    080657 -50 44875055;-11231339969235 -49 44875053;-12525752970003 -49 44875049;-9293799053683 -\
    49 44875021;-13343561964599 -50 44875017;4122410092739 -50 44874829;5992682688641 -51 44874825;\
    -826871813099 -49 44874765;-24372213058343 -50 44874761;-18820786636007 -47 44866991;-2957854\
    143285 -49 44866989;-53964012481255 -51 44866925;-97984474628811 -51 44866831;-82681008104671 \
    -51 44866829;-14285200741139 -49 44866607;19222633210117 -51 44866605;-80726429100117 -51 4486\
    6573;30288984223479 -51 43251917;-2799949202093 -49 43251914;-13842966496199 -51 43251911;-291\
    42665043941 -50 43251910;-7533781750683 -48 43251878;48941853134847 -51 43251815;-138841853059\
    43 -49 43251751;-904337168507 -46 43251750;-4833564201565 -50 43248879;38350965244393 -51 4324\
    8874;-3254969111423 -48 43248871;26748465974459 -51 43248839;-79374847589013 -51 43248807;2302\
    9827625669 -51 43248743;15530371407867 -51 43248679;-4447950397267 -49 43248647;-4331893584431\
    9 -50 43247821;3527494886675 -48 43247818;-9758155542453 -49 43247815;-47395067545317 -51 4324\
    7814;-21039613497189 -51 43247782;-10164316210855 -50 43247750;-919440795339 -50 43247654;-112\
    933126883327 -51 43246703;-80020902596985 -51 43246698;-2788483828259 -46 43246695;-1544620408\
    9077 -51 43246693;-181545600293573 -51 43246692;-19213063983947 -49 43246691;-83876661532017 -\
    51 43246595;124499798226449 -51 43119821;15031061873027 -51 43119818;147276309039461 -51 43119\
    814;-19977460506037 -51 40630479;13984403777515 -51 40630476;573258963591 -45 40630475;-480135\
    8286803 -50 40630473;-26131902689287 -51 40630471;-4583956418925 -50 40630470;-26104190796843 \
    -51 40630406;-12179146785105 -51 40630374;2740494841419 -48 40630311;-10702140330909 -50 40630\
    310;11947701386865 -51 40627439;1807370447875 -49 40627436;1972625514257 -51 40627435;94166129\
    26097 -51 40627433;-4679404830053 -49 40627431;1539860216009 -51 40627399;15448297621253 -51 4\
    0627335;41874061349873 -51 40627303;2474292155561 -49 40627239;16211545254373 -50 40627207;542\
    58481649445 -51 40626383;60931210201 -48 40626380;21572476533733 -51 40626379;54713875597145 -\
    51 40626377;-236331815701 -47 40626375;26081298730379 -50 40626374;55084561917335 -51 40626310;\
    -11021761698039 -51 40626278;-10857147464467 -51 40626214;1043142523397 -49 40625359;-1030711\
    3047567 -51 40625356;36898390076199 -51 40625355;-20905620358529 -51 40625353;-3018328669987 -\
    49 40625351;-2868465089939 -48 40625350;-16343077038753 -51 40625286;4247019718333 -48 4062525\
    4;1556655853869 -48 40625158;-18445078857205 -49 40499407;4497974802791 -51 40499403;220957851\
    42001 -50 40499401;16689651202643 -51 40499398;2703620203735 -47 40499334;-33093065420379 -51 \
    40499270;-75636400637637 -51 40499238;-1057742414015 -48 40498383;12271748227301 -51 40498379;\
    -15206431713931 -51 40498377;8240987614211 -51 40498374;-76675210501485 -51 40498310;114809108\
    58793 -49 40498246;15562515587699 -51 40498182;-26047395650985 -51 40491215;-5193131557489 -4\
    7 40491212;12466420797305 -50 40491211;-3779810673973 -51 40491209;-4386588798327 -51 40491206;\
    -29470238892881 -51 40491142;31603610496715 -51 40491078;-5519485525751 -49 40491046;-7457494\
    299353 -50 40490191;-1728063133923 -50 40490188;1860346446667 -48 40490187;-6438212340993 -51 \
    40490185;-6510891735385 -51 40490182;-3786233193313 -49 40490118;-879863566415 -49 40490054;69\
    8208116067 -49 40489990;-23841346322791 -50 7272684;17273755974309 -51 7272683;-13699392221818\
    3 -51 7272681;-507702010493 -44 7272680;-20235418797819 -51 7272679;1161970275555 -51 7272583;\
    -29339379486135 -51 7272520;-1048841667207 -47 7272519;-42882378000901 -51 7272487;-6675726588\
    391 -50 7265548;760138408361 -46 7265547;-21122663872371 -50 7265545;6143999542305 -50 7265544;\
    6128649016165 -51 7265512;-5479378199431 -51 7265416;-18294002459745 -51 7265352;122047484115\
    25 -51 7265320;5948299423799 -49 7265288;215812867941903 -51 7264492;48359863000395 -51 726449\
    1;18959108103329 -49 7264489;142674289516435 -51 7264488;1034040279527 -45 7264487;56935103273\
    17 -48 7264391;45294266120201 -51 7264327;43280105023421 -51 7264295;-9319877441593 -50 726142\
    0;-17467829883379 -49 7261419;-28732745592665 -51 7261417;-274674119443 -48 7261416;-162003993\
    0719 -50 7261415;40814524046271 -50 7261319;42806892353691 -50 7261223;-727447477235 -48 72611\
    91;-15688658770655 -51 7075020;7923593254677 -49 7075019;-24411000453461 -51 7075017;-29991460\
    778199 -51 7075015;-27535840600215 -51 7075014;13751270943613 -51 7074950;10497106954363 -51 7\
    074918;7471480435989 -49 7074886;-12440438723933 -51 7074822;58792400149773 -51 7070924;698346\
    5256461 -50 7070923;-1989667181033 -50 7070921;145882246029 -51 7070919;7861420357511 -50 7070\
    918;-14167077396601 -51 7070854;29624016880721 -50 7070822;50354345206913 -51 7070726;59225153\
    3397 -49 7009644;30925895609169 -51 7009643;43524291909357 -51 7009579;12445086334963 -50 7009\
    515;10042266950407 -48 7009419;35079095690487 -51 7009387;18803418462557 -50 7009355;-15150276\
    30289 -50 7009291;12247044250525 -50 7007468;-4420993877135 -51 7007467;-54577583046851 -51 70\
    07465;-59344668017311 -51 7007463;-43365744095343 -51 7007339;-13846843005467 -51 7007335;-179\
    55920730863 -50 7007243;30151372023801 -51 7007239;18765715394691 -51 6993260;-291987974301 -5\
    0 6993259;2379980040477 -51 6993195;-12277068905261 -51 6993131;5836748803413 -50 6993003;1387\
    5959833101 -51 6992971;5138732788419 -49 6992907;1319973532003 -49 6991212;534295520501 -45 69\
    91211;2219696999593 -47 6991147;33447856173217 -50 6991083;-24942136788935 -51 6990955;-250568\
    590525 -47 6990891;53755082392737 -51 6990859;30288984223479 -51 3012811;-25042763304571 -51 3\
    012808;-29142665043941 -50 3012806;-28951748807309 -49 3012710;48941853134847 -51 3012678;-904\
    337168507 -46 3012646;-4833564201565 -50 3011787;16274857804713 -49 3011784;-3254969111423 -4\
    8 3011782;-31922238090573 -50 3011686;23029827625669 -51 3011654;-4447950397267 -49 3011590;-4\
    3318935844319 -50 2996427;-9758155542453 -49 2996425;3527494886675 -48 2996424;-4739506754531\
    7 -51 2996422;-21039613497189 -51 2996326;-10164316210855 -50 2996294;-919440795339 -50 299626\
    2;-112933126883327 -51 2995275;-80020902596985 -51 2995272;-2788483828259 -46 2995270;-1815456\
    00293573 -51 2995269;-15446204089077 -51 2995267;-19213063983947 -49 2995266;-83876661532017 -\
    51 2995202;124499798226449 -51 2487499;15031061873027 -51 2487496;147276309039461 -51 2487494;\
    26705330881007 -50 27023103504711680;-12602375537313 -50 27023103504683008;14271285397495 -50 \
    27023103504679424;-312400841281 -47 27023103504678976;-3089649269641 -49 27023103504678920;592\
    835196609 -46 27023103500517376;-9705469046041 -50 27023103500488704;-31240728025431 -50 27023\
    103500485120;925421893129 -47 27023103500484672;-970133335111 -47 27023103500484616;-106344837\
    14387 -51 27023103496294400;16937623340619 -51 27023103496290816;-7611878601061 -50 2702310349\
    6290368;-26447768312737 -51 27023103496290312;-463175799515 -46 27023103362076672;230169140852\
    7 -51 27023103362073088;-7660151321685 -50 27023103362072640;19386030624061 -51 27023103362072\
    584;-8384653699931 -51 27023103294967808;-700931625817 -48 27023103294964224;27296522319949 -5\
    0 27023103294963776;-9466497715233 -51 27023103294963720;97919708813 -44 27023103160750080;136\
    016090825 -48 27023103160746496;27589015664305 -51 27023103160746048;4133995012405 -51 2702310\
    3160745992"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 14 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ)
    orbit (14 : Fin 302) 14 288 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block344.matrixQ orbit (14 : Fin 302)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (14 : Fin 302) 14 64 224 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (14 : Fin
      302) 78 64 160 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (14 : Fin
      302) 142 64 96 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (14 : Fin
      302) 206 64 32 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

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

end EN.Certificate.ReplayResidualRows.BlockSource344UpperRows014Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource344UpperRows015Count001



open ReplayOrbitCoefficients.Generated.UpperBlock344

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock344.termSlice 15 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "44348724187535 -52 3550;181865706\
    41189 -51 3551;1253563597283 -51 3552;10512875932697 -51 3553;-2759292926495 -50 3554;-1005987\
    8786381 -51 3555;2636437764871 -49 3556;-7122928001347 -49 3557;-590115154853 -50 3558;-114991\
    78231557 -51 3559;-6215271198315 -50 3560;1345169371527 -49 3561;7636809500893 -51 3562;262619\
    71114911 -51 3563;-9623756832137 -50 3564;-11139322793869 -51 3565;-25294531503473 -51 3566;12\
    6699116883 -47 3567;6036846205087 -51 3568;-12100161999777 -51 3569;9793459965739 -51 3570;-46\
    76525407477 -50 3571;6145189474545 -51 3572;-3419059003223 -51 3573;-11424524492567 -51 3574;-\
    29330096433395 -51 3575;3654032073299 -48 3576;-1210042128319 -48 3577;-18411235714709 -51 357\
    8;22386955689737 -51 3579;181747416781 -50 3580;2418389470445 -50 3581;-5106892137969 -50 3582;\
    2304402644235 -50 3583;23195372401171 -51 3584;6373958850733 -51 3585;-3366611453199 -48 3586;\
    -10122854475047 -50 3587;-828959371113 -48 3588;15136928058891 -51 3589;-5484501716463 -50 35\
    90;-30311264055 -46 3591;6487496445721 -50 3592;-3559396214679 -49 3593;31016954736251 -51 359\
    4;-2827414652245 -51 3595;-15361416763395 -51 3596;4543289350429 -51 3597;-2899197866277 -49 3\
    598;679426744851 -48 3599;-2854315371287 -50 3600;-1962837278443 -51 3601;13911001492875 -51 3\
    602;-6148944519825 -50 3603;-442603612349 -51 3604;1526428959999 -49 3605;931672670249 -47 360\
    6;-5798035982243 -51 3607;4175974822159 -51 3608;1113016088327 -51 3609;-2201341595451 -50 361\
    0;-3428316315931 -50 3611;16394330887425 -51 3612;-431593906323 -50 3613"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (15 : Fin 302) 15 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (15 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (15 : Fin 302)) 4503599627370496 true 15 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "3863148041433 -51 3614;-950442754\
    6453 -51 3615;40175012521 -46 3616;923731868727 -49 3617;4047615623527 -51 3618;64807264555 -4\
    5 3619;5203873150431 -48 3620;965354035085 -47 3621;2956282729333 -49 3622;-1089154285339 -48 \
    3623;-1874654582477 -48 3624;1054871055275 -50 3625;-9004983567341 -51 3626;-1990316940291 -4\
    9 3627;-17483597701263 -51 3628;-7983032498369 -51 3629;15721731606321 -51 3630;1201445418981 \
    -49 3631;9454126283649 -51 3632;6169185711767 -50 3633;27203237682835 -51 3634;39599166037733 \
    -51 3635;-3852208906975 -51 3636;1748841312131 -50 3637;-3191314048649 -51 3638;5160680222185\
    7 -51 3639;-8801894095103 -51 3640;6366439374059 -51 3641;-8083007685617 -51 3642;-83093396613\
    9 -49 3643;-3387498965769 -51 3644;-12050187190547 -51 3645;-6786357286959 -50 3646;1036458686\
    9231 -50 3647;-2121470751367 -50 3648;-16974659048461 -51 3649;-16298587692845 -51 3650;162897\
    069285 -47 3651;348417952309 -47 3652;-11124171451359 -51 3653;19071882580951 -51 3654;7517435\
    304523 -51 3655;3531638043225 -50 3656;-561666813493 -48 3657;-5619544636677 -51 3658;11101661\
    289859 -51 3659;-2630090234603 -49 3660;-13558836673809 -51 3661;7373127536517 -51 3662;-10672\
    464723799 -51 3663;-3914192961991 -51 3664;-4543472454787 -51 3665;2655300863113 -51 3666;6163\
    442846409 -51 3667;-3573007303405 -49 3668;-17242429168753 -51 3669;4616965489493 -51 3670;-81\
    24935974337 -51 3671;-14333537124099 -51 3672;8416503853515 -51 3673;3083949991295 -51 3674;40\
    42792549355 -50 3675;-33440091433 -43 3676;-1982669699415 -49 3677"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (15 : Fin 302) 79 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (15 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (15 : Fin 302)) 4503599627370496 true 79 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "931571139935 -51 3678;76361959296\
    7 -48 3679;344046598205 -51 3680;-3080138785847 -50 3681;-3128375086635 -51 3682;-406239077326\
    9 -51 3683;1689408629495 -51 3684;2114179152789 -49 3685;-5238552408691 -51 3686;1949291753153\
    3 -51 3687;4207304181151 -51 3688;-434101001945 -48 3689;-3266801269295 -51 3690;-751368705753\
    7 -51 3691;94662882191 -50 3692;4968975026905 -50 3693;219138716233 -45 3694;2287187986301 -5\
    0 3695;5430665645429 -51 3696;-1874628052289 -49 3697;180648671439 -48 3698;1424807983943 -50 \
    3699;-15974037919 -51 3700;1578838673233 -49 3701;-422110974527 -47 3702;-353599984363 -46 370\
    3;-713570521619 -49 3704;-369750717121 -48 3705;1693428042343 -51 3706;-5983499595985 -51 3707;\
    -7702494075679 -51 3708;-751178146609 -49 3709;2228832477285 -49 3710;-2678437296161 -50 3711;\
    -1458662335495 -48 3712;-12722262879705 -51 3713;-2084538758817 -50 3714;3101410730917 -51 37\
    15;-3752714035691 -51 3716;-1522226784105 -50 3717;-3784349644357 -51 3718;641411912983 -51 37\
    19;5559915812497 -50 3720;453613905639 -48 3721;4843119339147 -50 3722;12426251812475 -51 3723;\
    -80328400829 -46 3724;-13182402248513 -50 3725;474703182711 -51 3726;10207492875121 -51 3727;\
    -4435146451813 -51 3728;10101742269155 -50 3729;-3818591995785 -49 3730;11475631552669 -50 373\
    1;38702960397949 -51 3732;1916396944143 -47 3733;-1030665608213 -49 3734;8265057931383 -50 373\
    5;10787284291717 -50 3736;-824758238023 -51 3737;12369963787121 -51 3738;12399239013745 -51 37\
    39;-551610994187 -49 3740;13416182225313 -51 3741"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (15 : Fin 302) 143 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (15 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (15 : Fin 302)) 4503599627370496 true 143 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "7602593667183 -50 3742;-560277441\
    7431 -50 3743;-14288071141 -49 3744;5469806246267 -51 3745;-7867824192977 -51 3746;-3991414532\
    101 -51 3747;8011155718833 -50 3748;-1439570836175 -50 3749;-81329315417 -51 3750;988698039003\
    1 -51 3751;-2650273975823 -49 3752;-5830526474821 -51 3753;522838540595 -46 3754;259406667864\
    7 -51 3755;10145878393451 -51 3756;-1311306927537 -51 3757;1571918455365 -51 3758;-94665614075\
    77 -51 3759;-12723313466989 -51 3760;5867114760831 -51 3761;-45834625390999 -51 3762;-22680678\
    99061 -49 3763;2280893278467 -51 3764;13637433521721 -51 3765;4525957562887 -50 3766;-48967263\
    078969 -51 3767;-33732668611263 -51 3768;-9214936199137 -51 3769;-2362837718205 -49 3770;19995\
    774146545 -51 3771;543676006013 -51 3772;-2390259191505 -51 3773;3371786202527 -51 3774;-89675\
    73056679 -50 3775;-4784967855767 -51 3776;-2478973749949 -51 3777;7312890384719 -51 3778;30664\
    58254749 -51 3779;-2267516376053 -48 3780;4493736532659 -50 3781;2222464786629 -49 3782;170665\
    6129211 -50 3783;4077519808213 -49 3784;1321801259285 -50 3785;-10947923638157 -50 3786;-42662\
    8442541 -48 3787;-4713415300871 -49 3788;7800467409667 -51 3789;3908421121971 -50 3790;1405038\
    78051 -46 3791;697498671519 -47 3792;-127785656637 -49 3793;4256720444507 -51 3794;20065961531\
    793 -51 3795;-4080431735263 -50 3796;12984059416503 -51 3797;12102939989057 -51 3798;822771415\
    7929 -51 3799;-9543301285341 -51 3800;-16144022381393 -51 3801;5031767538351 -49 3802;44640549\
    86105 -50 3803;11178109713709 -51 3804;-5755317427157 -50 3805"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (15 : Fin 302) 207 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (15 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (15 : Fin 302)) 4503599627370496 true 207 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "7980645131085 -51 3806;1664594527\
    4261 -51 3807;5980172515891 -51 3808;2550689852343 -50 3809;-24443946955 -43 3810;133276380103\
    3 -49 3811;8593535340091 -51 3812;-6465542028245 -51 3813;2171755557151 -51 3814;1313318794007\
    9 -50 3815;-18409506723255 -51 3816;372245042791 -47 3817;154518290983 -50 3818;-358462593923\
    1 -49 3819;-7246077893947 -51 3820;1160134797161 -48 3821;-592845783371 -48 3822;-158426435476\
    07 -51 3823;1873626474063 -51 3824;-4896277757027 -51 3825;-2680302717955 -51 3826;-1886925793\
    1 -43 3827;3211896412575 -50 3828;739769795123 -49 3829;-2154514717935 -49 3830;-856380155950\
    3 -50 3831;3791388579537 -49 3832;-2278139215689 -49 3833;-4785458400755 -50 3834;870440355252\
    1 -51 3835;-2566027187465 -51 3836"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (15 : Fin 302) 271 31 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (15 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (15 : Fin 302)) 4503599627370496 true 271 31 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-2278139215689 -49 27036851902611968;3211\
    896412575 -50 27036851900514816;-8563801559503 -50 27036851894223360;-18869257931 -43 27036851\
    833409536;-2154514717935 -49 27036851827114496;-2680302717955 -51 27036851692896768;-256602718\
    7465 -51 27036851625787904;-4785458400755 -50 27036851497865216;8704403552521 -51 270368514915\
    70176;739769795123 -49 27036851363647488;3791388579537 -49 27036851357352448;8593535340091 -5\
    1 27036847808974848;1332763801033 -49 27036847806877696;-24443946955 -43 27036847672659968;166\
    45945274261 -51 27036847339241472;13133187940079 -50 27036847337115648;5980172515891 -51 27036\
    847272132608;154518290983 -50 27036847272099904;2171755557151 -51 27036847270006784;-592845783\
    371 -48 27036847270002752;372245042791 -47 27036847265808448;-15842643547607 -51 2703684726371\
    1296;-4896277757027 -51 27036847261614144;-3584625939231 -49 27036847255322688;-7246077893947 \
    -51 27036847253225536;7980645131085 -51 27036847205023744;-6465542028245 -51 27036847202897920;\
    1873626474063 -51 27036847196602880;-18409506723255 -51 27036847186116672;2550689852343 -50 2\
    7036847068680192;1160134797161 -48 27036847051898944;4464054986105 -50 27036845055410184;12102\
    939989057 -51 27036845047021576;31305179867113 -51 27036845042827265;-21053936139655 -51 27036\
    845040730120;662867924201 -46 27036845038632968;-16144022381393 -51 27036845036535816;-1272331\
    3466989 -51 27034513427169280;10145878393451 -51 27034513422974976;-1311306927537 -51 27034513\
    355866112;1571918455365 -51 27034513288757248;-9466561407577 -51 27034513091624960;25940666786\
    47 -51 27034513087430656;-2650273975823 -49 27034513020321792;-5830526474821 -51 2703451295321\
    2928;7800467409667 -51 27034512953180672;-4080431735263 -50 27034512953180224;3908421121971 -5\
    0 27034512951083072;4256720444507 -51 27034512948985920;-4713415300871 -49 27034512942694912;2\
    0065961531793 -51 27034512942694464;140503878051 -46 27034512940597312;697498671519 -47 270345\
    12938500160;522838540595 -46 27034512823189504;9886980390031 -51 27034512818995200;-4266284425\
    41 -48 27034512804282880;-127785656637 -49 27034512804282432;1689408629495 -51 270345065820364\
    80;2114179152789 -49 27034506577842176;-5238552408691 -51 27034506575745024;763619592967 -48 2\
    7034506573647872;-3128375086635 -51 27034506565259264;931571139935 -51 27034506506567680;-3080\
    138785847 -50 27034506498150400;344046598205 -51 27034506372349952;-4062390773269 -51 27034506\
    363932672;-1982669699415 -49 27034506296823808;-81329315417 -51 27034504770097152;-39914145321\
    01 -51 27034504765902848;-7867824192977 -51 27034504763805696;-5602774417431 -50 2703450443038\
    7200;8011155718833 -50 27034504428261376;-2478973749949 -51 27034504367440384;-14288071141 -4\
    9 27034504363278336;19995774146545 -51 27034504363246080;-1439570836175 -50 27034504361152512;\
    543676006013 -51 27034504361148928;-8967573056679 -50 27034504359051776;-4784967855767 -51 270\
    34504354857472;-2390259191505 -51 27034504350663168;3371786202527 -51 27034504348566016;760259\
    3667183 -50 27034504229060608;5469806246267 -51 27034504226934784;-2362837718205 -49 270345042\
    20639744;-9214936199137 -51 27034504214348288;-80328400829 -46 27034375451312640;641411912983 \
    -51 27034375447118336;-3784349644357 -51 27034375445021184;12426251812475 -51 2703437544292403\
    2;-1522226784105 -50 27034375436632576;5559915812497 -50 27034375434535424;4843119339147 -50 2\
    7034375432438272;453613905639 -48 27034375430341120;-3752714035691 -51 27034375363232256;61634\
    42846409 -51 27034373706514432;-944085795837 -50 27034373700222976;-3914192961991 -51 27034373\
    698125824;-10672464723799 -51 27034373496799232;4042792549355 -50 27034373438050304;-547671341\
    5553 -51 27034373431758848;-13558836673809 -51 27034373429690368;4616965489493 -51 27034373429\
    661696;-17242429168753 -51 27034373423370240;-14333537124099 -51 27034373421273088;-3147233401\
    895 -51 27034373295472640;145783939589 -50 27034373287055360;11101661289859 -51 27034373161254\
    912;-3573007303405 -49 27034373152837632;-561666813493 -48 27034356258177536;-5619544636677 -5\
    1 27034356253982784;-11124171451359 -51 27034356249792512;7517435304523 -51 27034356241403904;\
    348417952309 -47 27034356115603456;19071882580951 -51 27034356107186176;3531638043225 -50 2703\
    4355985547328;162897069285 -47 27034355972968448;13416182225313 -51 27025923421274112;12369963\
    787121 -51 27025923419176960;12399239013745 -51 27025923352068096;-551610994187 -49 2702592321\
    9947520;-824758238023 -51 27025923217850368;-1030665608213 -49 27025923083632640;1078728429171\
    7 -50 27025922951512064;1916396944143 -47 27025922949414912;8265057931383 -50 2702592288230604\
    8;-2267516376053 -48 27025922882273344;-10947923638157 -50 27025922882273288;4077519808213 -4\
    9 27025922880176136;3066458254749 -51 27025922875981888;1321801259285 -50 27025922875981832;44\
    93736532659 -50 27025922871787528;7312890384719 -51 27025922867593280;1706656129211 -50 270259\
    22867593224;2222464786629 -49 27025922865496072;-3428316315931 -50 27025715048251392;163943308\
    87425 -51 27025715046154240;1113016088327 -51 27025715044057088;-2201341595451 -50 27025714909\
    839360;4175974822159 -51 27025714842730496;-16974659048461 -51 27025714779787264;-162985876928\
    45 -51 27025714777690112;931672670249 -47 27025714775621632;-3387498965769 -51 270257147755929\
    60;-12050187190547 -51 27025714771398656;-830933966139 -49 27025714769301504;10364586869231 -5\
    0 27025714767204352;1526428959999 -49 27025714708512768;-6786357286959 -50 27025714700095488;-\
    5798035982243 -51 27025714641403904;-2121470751367 -50 27025714632986624;-442603612349 -51 270\
    25714507186176;-8083007685617 -51 27025714498768896;474703182711 -51 27025712766517760;-131824\
    02248513 -50 27025712764420608;38702960397949 -51 27025712762323456;10101742269155 -50 2702571\
    2758129152;-7862943833199 -49 27025712695214144;10207492875121 -51 27025712691020288;-32051568\
    35413 -51 27025712691019840;13637433521721 -51 27025712688922688;11475631552669 -50 2702571256\
    3097600;-3818591995785 -49 27025712556802560;-39915347953195 -51 27025712554704960;-4435146451\
    813 -51 27025712489693696;-45834625390999 -51 27025712487596096;1693428042343 -51 270256461945\
    56928;-713570521619 -49 27025646192459776;-5983499595985 -51 27025646190362624;-369750717121 -\
    48 27025646186168320;-353599984363 -46 27025646051950592;1578838673233 -49 27025645984841728;-\
    15974037919 -51 27025645917732864;-2084538758817 -50 27025645791871040;-751178146609 -49 27025\
    645789773888;3101410730917 -51 27025645787676736;-422110974527 -47 27025645783515136;222883247\
    7285 -49 27025645783482432;-12722262879705 -51 27025645779288128;-2678437296161 -50 2702564577\
    7190976;-7702494075679 -51 27025645775093824;-1458662335495 -48 27025645770899520;616918571176\
    7 -50 27025642033807360;1201445418981 -49 27025642029613056;9454126283649 -51 2702564189958963\
    2;15721731606321 -51 27025641895395328;-17483597701263 -51 27025641698263040;-2899197866277 -4\
    9 27025641698230784;4543289350429 -51 27025641696133632;-7983032498369 -51 27025641694068736;-\
    6148944519825 -50 27025641694036480;13911001492875 -51 27025641689842176;-1962837278443 -51 27\
    025641685647872;-2854315371287 -50 27025641683550720;-1990316940291 -49 27025641496936448;-900\
    4983567341 -51 27025641492742144;-15361416763395 -51 27025641484324864;679426744851 -48 270256\
    41482224128;180648671439 -48 27025353734094912;-3266801269295 -51 27025353731997760;2191387162\
    33 -45 27025353727803456;4207304181151 -51 27025353725706304;1424807983943 -50 270253537215120\
    00;94662882191 -50 27025353717317696;5430665645429 -51 27025353713123392;-3559396214679 -49 27\
    023655676444672;14094770042003 -50 27023655542226944;6487496445721 -50 27023655408009216;14166\
    967609131 -51 27023655273791488;-5484501716463 -50 27023655206682624;-3852208906975 -51 270236\
    55206650368;-608863680261 -49 27023655202456064;39599166037733 -51 27023655198261760;551044848\
    46119 -51 27023655194067456;-3191314048649 -51 27023655191970304;-828959371113 -48 27023655139\
    573760;27203237682835 -51 27023655124861440;-11424524492567 -51 27023653126279168;979345996573\
    9 -51 27023653124182016;-12100161999777 -51 27023653122084864;-3419059003223 -51 2702365311579\
    3408;6145189474545 -51 27023653113696256;6036846205087 -51 27023653055004672;-4676525407477 -5\
    0 27023653046587392;126699116883 -47 27023652912369664;23195372401171 -51 27023234769620992;-1\
    8411235714709 -51 27023234635403264;181747416781 -50 27023234568294400;4047615623527 -51 27023\
    234568290816;5203873150431 -48 27023234564096512;2956282729333 -49 27023234561999360;365403207\
    3299 -48 27023234501185536;3863148041433 -51 27023234494890496;-10122854475047 -50 27023234434\
    076672;1054871055275 -50 27023234427781632;-3366611453199 -48 27023234366967808;-187465458247\
    7 -48 27023234360672768;-5106892137969 -50 27023234232750080;40175012521 -46 27023234226455040;\
    10512875932697 -51 27023103638929408;18186570641189 -51 27023103634735104;-25294531503473 -5\
    1 27023103370465280;-11499178231557 -51 27023103366270976;-7122928001347 -49 27023103362076672;\
    -9623756832137 -50 27023103359979520;26261971114911 -51 27023103357882368;1345169371527 -49 2\
    7023103290773504;-10059878786381 -51 27023103156555776;-11139322793869 -51 22518472946749952;1\
    253563597283 -51 22518472946746368;-1089154285339 -48 22518472946745920;6373958850733 -51 2251\
    8472946745864;-1874628052289 -49 22518472946745857;-590115154853 -50 22518472944652800;9237318\
    68727 -49 22518472944648768;22386955689737 -51 22518472944648712;-7513687057537 -51 2251847294\
    4648705;7636809500893 -51 22518472938361344;44348724187535 -52 22518472938357760;965354035085 \
    -47 22518472938357312;2304402644235 -50 22518472938357256;2287187986301 -50 22518472938357249;\
    2636437764871 -49 22518472877543936;-1210042128319 -48 22518472877543488;-9504427546453 -51 22\
    518472877543432;-434101001945 -48 22518472877543425;-6215271198315 -50 22518472871252480;64807\
    264555 -45 22518472871248448;2418389470445 -50 22518472871248392;4968975026905 -50 22518472871\
    248385;-2759292926495 -50 22518472737034752;-431593906323 -50 22518472737030720;-2933009643339\
    5 -51 22518472737030664;19492917531533 -51 22518472737030657"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 15 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ)
    orbit (15 : Fin 302) 15 287 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block344.matrixQ orbit (15 : Fin 302)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (15 : Fin 302) 15 64 223 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (15 : Fin
      302) 79 64 159 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (15 : Fin
      302) 143 64 95 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (15 : Fin
      302) 207 64 31 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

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

end EN.Certificate.ReplayResidualRows.BlockSource344UpperRows015Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource344UpperRows016Count001



open ReplayOrbitCoefficients.Generated.UpperBlock344

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock344.termSlice 16 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "9613592161921 -49 3837;2552572663\
    6351 -51 3838;-32117368395561 -51 3839;-6223988137209 -51 3840;-7540997416023 -50 3841;-281942\
    477347 -48 3842;-24963078783719 -50 3843;-188021389769 -47 3844;-412955552657 -46 3845;-221214\
    1427087 -50 3846;-2980952138469 -50 3847;-454558176197 -46 3848;9431907720829 -50 3849;-202626\
    72085915 -51 3850;668067151023 -50 3851;-16258094601121 -50 3852;-216888502103 -46 3853;482828\
    6795925 -49 3854;-32160264206157 -51 3855;23784090330221 -51 3856;7180939614385 -50 3857;-1040\
    1979418213 -51 3858;899424940529 -49 3859;-6934322892247 -49 3860;-4443977630297 -50 3861;1439\
    9586509477 -51 3862;-801287571883 -47 3863;25718304169571 -50 3864;-186474750053 -48 3865;9044\
    153369277 -50 3866;-4534503772915 -50 3867;2448749600535 -50 3868;917530100901 -47 3869;115344\
    4613359 -47 3870;-8658781390965 -49 3871;-45404087428999 -51 3872;-19418474940725 -51 3873;158\
    05855249623 -51 3874;-832311704373 -51 3875;14975833811519 -50 3876;2069758278521 -49 3877;-31\
    101388700811 -51 3878;-21853806705393 -51 3879;-453251071105 -48 3880;3174272754987 -50 3881;-\
    9365210508847 -51 3882;20351618925359 -51 3883;-27868040494113 -51 3884;3745534494823 -50 3885;\
    -30442428541151 -51 3886;1089489460139 -47 3887;1058117919323 -51 3888;-13970997935283 -50 38\
    89;7045894089369 -51 3890;-488465343599 -51 3891;21151847872335 -51 3892;-5681987451943 -51 38\
    93;6316660089791 -50 3894;-6233183288753 -51 3895;-7536635280471 -51 3896;-4157180758799 -51 3\
    897;-2629068972613 -50 3898;-8507007762841 -51 3899;18745251444403 -51 3900"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (16 : Fin 302) 16 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (16 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (16 : Fin 302)) 4503599627370496 true 16 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "8100680438033 -51 3901;2637937852\
    767 -49 3902;15197037199633 -51 3903;5704393646015 -49 3904;-936676621921 -50 3905;10124200440\
    879 -51 3906;1194870734765 -48 3907;3331693411645 -51 3908;-643946604737 -50 3909;-35714037849\
    337 -51 3910;7564940272427 -50 3911;14475171517915 -51 3912;-7039507301559 -50 3913;-169423122\
    5391 -48 3914;-1353827565341 -51 3915;247599077921 -49 3916;22562907162021 -51 3917;6110195063\
    679 -51 3918;6245995655047 -51 3919;33957105307977 -51 3920;43083677329491 -51 3921;-129706897\
    66133 -51 3922;-4603803268009 -48 3923;-34172917585399 -51 3924;4170159947315 -50 3925;-621987\
    3403845 -49 3926;-274781523189 -44 3927;2607395181413 -50 3928;2292487864711 -51 3929;50686788\
    1945 -50 3930;1468226709785 -49 3931;3274398909161 -49 3932;-8007891713115 -51 3933;3367401576\
    79 -49 3934;-4226702211785 -49 3935;1503611815189 -49 3936;-3483264570445 -50 3937;12530050503\
    525 -51 3938;10193870993055 -51 3939;-5015071378235 -51 3940;514649246733 -46 3941;90855400120\
    07 -51 3942;288825465213 -48 3943;-3985735886233 -51 3944;-17515567561937 -51 3945;-2804442826\
    813 -50 3946;-13971381953433 -51 3947;-4010518472727 -50 3948;-5971973305137 -50 3949;96964194\
    18357 -50 3950;-12141293287355 -51 3951;2405676169733 -50 3952;20727502901439 -51 3953;-895043\
    234455 -47 3954;-7225179339335 -50 3955;4132670193127 -50 3956;1605842401465 -50 3957;-2744030\
    560309 -49 3958;-20682724566041 -51 3959;3729897953213 -50 3960;-1595209842515 -49 3961;-20801\
    820862039 -51 3962;-2177267802349 -51 3963;-238343959953 -49 3964"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (16 : Fin 302) 80 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (16 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (16 : Fin 302)) 4503599627370496 true 80 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "6713836989575 -51 3965;4195409260\
    025 -51 3966;-494923491653 -48 3967;-1744040695635 -50 3968;11728671611811 -51 3969;2843761230\
    165 -49 3970;10418738498783 -51 3971;-1525467659081 -49 3972;23570669487321 -50 3973;290394414\
    403 -50 3974;-1012257376295 -49 3975;14123621687549 -51 3976;343953325761 -49 3977;12857966645\
    887 -51 3978;7295760131829 -50 3979;-9819460749431 -51 3980;52113520579 -50 3981;-195909173734\
    37 -51 3982;-5344470849203 -49 3983;-3136933225159 -48 3984;-5081878411653 -49 3985;9218293348\
    59 -48 3986;1083573627031 -47 3987;-1998849430087 -50 3988;19052160195589 -51 3989;15277744576\
    687 -51 3990;27858579330421 -51 3991;-10242746977061 -51 3992;4690654578871 -51 3993;-77255264\
    84489 -51 3994;-4917739855561 -51 3995;598195452413 -46 3996;-4798379975879 -49 3997;169880585\
    5997 -48 3998;-2334953792973 -50 3999;-10468306915739 -50 4000;9781965143 -50 4001;-9921571390\
    125 -51 4002;-8281012535823 -51 4003;-197355783369 -46 4004;18845443680079 -51 4005;-902679232\
    7253 -51 4006;3354818752169 -49 4007;20143702941681 -51 4008;1369055936009 -48 4009;-301336371\
    541 -45 4010;-516785061845 -50 4011;-7132941836651 -50 4012;10889336607869 -51 4013;4369641516\
    251 -49 4014;1221582381863 -50 4015;-5612160208907 -51 4016;29666530652963 -51 4017;4213184871\
    1555 -51 4018;3386024847751 -51 4019;4961848881603 -50 4020;2369185804067 -50 4021;-1380078544\
    4323 -51 4022;3016211106529 -51 4023;-6636743090653 -49 4024;-2539749407745 -48 4025;207445401\
    12185 -51 4026;-681904134353 -49 4027;-5839705434273 -50 4028"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (16 : Fin 302) 144 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (16 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (16 : Fin 302)) 4503599627370496 true 144 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-4571611229803 -50 4029;100641654\
    4611 -51 4030;5887767593053 -51 4031;-2492093722279 -49 4032;6018510483863 -50 4033;1525796152\
    5695 -50 4034;7448609531879 -50 4035;5217732190405 -51 4036;-994456133211 -51 4037;13795739488\
    19 -50 4038;-4562306725393 -49 4039;4426838055613 -49 4040;956875769271 -50 4041;1417395001552\
    7 -51 4042;-74781774487 -44 4043;6980027865565 -50 4044;-10139672411061 -51 4045;-351934431619\
    1 -50 4046;-24274941103623 -51 4047;1003345401119 -51 4048;-19566089890811 -50 4049;-259214783\
    0259 -49 4050;1930873329105 -50 4051;-33598175557929 -51 4052;-5936386496449 -49 4053;-1325684\
    4621875 -51 4054;-10277587204099 -50 4055;838124929711 -49 4056;7941584040007 -51 4057;-407991\
    9754163 -49 4058;-2822799541745 -49 4059;3379312181905 -50 4060;-26555437412985 -51 4061;-6454\
    962865059 -50 4062;-2892515841421 -49 4063;2439886050875 -51 4064;3549350610625 -48 4065;32119\
    56731415 -49 4066;-6299958454821 -50 4067;15433700266465 -51 4068;10920315338337 -51 4069;4185\
    065574379 -50 4070;19851215604503 -51 4071;-11089414262013 -50 4072;1058152650643 -49 4073;-60\
    20409789985 -51 4074;8177560793239 -51 4075;14014614487565 -51 4076;3499599436871 -51 4077;819\
    8678639485 -51 4078;-6704376222719 -51 4079;373891876035 -46 4080;13293889709713 -51 4081;-139\
    33543632877 -51 4082;14159088359735 -51 4083;-17838200598173 -51 4084;12107168818287 -51 4085;\
    15733768382509 -51 4086;-66972897387 -45 4087;10650912335605 -51 4088;12446024023407 -51 4089;\
    7244067533109 -51 4090;-12408613425735 -50 4091;1410608339617 -49 4092"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (16 : Fin 302) 208 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (16 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (16 : Fin 302)) 4503599627370496 true 208 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "709022692041 -47 4093;62843657313\
    11 -51 4094;4960567021865 -51 4095;-563127746575 -51 4096;-5877830177881 -51 4097;754821956591\
    7 -51 4098;1102287534935 -48 4099;12048205439 -45 4100;-733087696467 -50 4101;118995307399 -4\
    9 4102;-1544415868299 -49 4103;-18563539528717 -51 4104;-8328320942087 -51 4105;-725686011461\
    9 -51 4106;-7494610894947 -51 4107;-1210487436409 -50 4108;-2318497275679 -50 4109;26861901032\
    375 -51 4110;6785563054813 -50 4111;-11538173109377 -51 4112;1904552588715 -51 4113;-119793505\
    20071 -51 4114;30365382818453 -51 4115;604682650959 -51 4116;-7045380522313 -50 4117;122928080\
    7307 -48 4118;-6317785445213 -50 4119;10956247393261 -51 4120;18599233040001 -51 4121;-3656644\
    361379 -50 4122"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (16 : Fin 302) 272 30 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (16 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (16 : Fin 302)) 4503599627370496 true 272 30 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-6317785445213 -50 46005679;-704538052231\
    3 -50 46005677;604682650959 -51 46005613;-11979350520071 -51 46005549;1904552588715 -51 460055\
    17;-11538173109377 -51 46005453;-3656644361379 -50 46005389;18599233040001 -51 46005357;109562\
    47393261 -51 46005325;1229280807307 -48 46005293;30365382818453 -51 46005261;-1210487436409 -5\
    0 46004655;-7256860114619 -51 46004653;-8328320942087 -51 46004589;-18563539528717 -51 4600452\
    5;-1544415868299 -49 46004493;118995307399 -49 46004429;6785563054813 -50 46004365;26861901032\
    375 -51 46004333;-2318497275679 -50 46004301;-7494610894947 -51 46004269;7548219565917 -51 460\
    03631;-5877830177881 -51 46003629;-563127746575 -51 46003565;709022692041 -47 46003343;-733087\
    696467 -50 46003341;6284365731311 -51 46003311;12048205439 -45 46003309;1410608339617 -49 4600\
    3279;1102287534935 -48 46003277;4960567021865 -51 46003213;10650912335605 -51 46002607;-669728\
    97387 -45 46002605;15733768382509 -51 46002541;-17838200598173 -51 46002319;-12408613425735 -5\
    0 46002317;12107168818287 -51 46002287;7244067533109 -51 46002285;14159088359735 -51 46002255;\
    12446024023407 -51 46002253;373891876035 -46 46001583;8198678639485 -51 46001581;349959943687\
    1 -51 46001517;-2877991419819 -50 46001293;454592494983 -47 46001261;-2471765620147 -51 460011\
    97;14014614487565 -51 46001165;4185065574379 -50 46000559;15433700266465 -51 46000557;-6299958\
    454821 -50 46000493;-4665500799183 -50 46000269;48246020489503 -51 46000237;3340050347303 -49 \
    46000173;-26555437412985 -51 45936047;3379312181905 -50 45936045;-2822799541745 -49 45935981;-\
    2892515841421 -49 45935917;-6454962865059 -50 45935885;7941584040007 -51 45935757;83812492971\
    1 -49 45935725;-10277587204099 -50 45935661;-4079919754163 -49 45935629;-33598175557929 -51 45\
    935023;1930873329105 -50 45935021;-2592147830259 -49 45934957;-13256844621875 -51 45934893;-59\
    36386496449 -49 45934861;-19566089890811 -50 45934733;1003345401119 -51 45934701;-242749411036\
    23 -51 45934637;14173950015527 -51 45610479;6980027865565 -50 45610415;956875769271 -50 456103\
    51;-3519344316191 -50 45610255;-74781774487 -44 45610223;-10139672411061 -51 45610191;13795739\
    48819 -50 45610127;-4562306725393 -49 45610095;-994456133211 -51 45610063;4426838055613 -49 45\
    609999;-2492093722279 -49 45609455;15257961525695 -50 45609391;5887767593053 -51 45609327;5217\
    732190405 -51 45609231;6018510483863 -50 45609199;7448609531879 -50 45609167;-4571611229803 -5\
    0 45609103;1006416544611 -51 45609071;-5839705434273 -50 45609039;2843761230165 -49 45608367;-\
    1744040695635 -50 45608365;-494923491653 -48 45608301;-1525467659081 -49 45608205;104187384987\
    83 -51 45608173;11728671611811 -51 45608141;6713836989575 -51 45608077;-238343959953 -49 45608\
    045;-2177267802349 -51 45607981;4195409260025 -51 45607949;3729897953213 -50 45607343;-2744030\
    560309 -49 45607341;1605842401465 -50 45607277;-20801820862039 -51 45607181;-1595209842515 -4\
    9 45607149;-20682724566041 -51 45607117;4132670193127 -50 45607053;-7225179339335 -50 45607021;\
    -895043234455 -47 45606957;3354818752169 -49 45544943;1369055936009 -48 45544879;-90267923272\
    53 -51 45544815;-301336371541 -45 45544719;20143702941681 -51 45544687;-8281012535823 -51 4554\
    4591;-197355783369 -46 45544559;-9921571390125 -51 45544527;18845443680079 -51 45544463;169880\
    5855997 -48 45543919;-10468306915739 -50 45543855;-4798379975879 -49 45543791;9781965143 -50 4\
    5543695;-2334953792973 -50 45543663;-4917739855561 -51 45543567;598195452413 -46 45543535;-772\
    5526484489 -51 45543503;-12141293287355 -51 45542831;9696419418357 -50 45542829;-597197330513\
    7 -50 45542765;20727502901439 -51 45542669;2405676169733 -50 45542637;-13971381953433 -51 4554\
    2541;-2804442826813 -50 45542509;-17515567561937 -51 45542445;-4010518472727 -50 45542413;9085\
    540012007 -51 45541807;514649246733 -46 45541805;-5015071378235 -51 45541741;-3985735886233 -5\
    1 45541645;288825465213 -48 45541613;10193870993055 -51 45541517;12530050503525 -51 45541485;-\
    3483264570445 -50 45541421;-6636743090653 -49 45479407;-2539749407745 -48 45479343;30162111065\
    29 -51 45479279;-681904134353 -49 45479183;20744540112185 -51 45479119;4961848881603 -50 45479\
    055;2369185804067 -50 45479023;3386024847751 -51 45478991;-13800785444323 -51 45478927;1221582\
    381863 -50 45478383;-5612160208907 -51 45478223;59610414776559 -51 45478159;29666530652963 -5\
    1 45478095;-7132941836651 -50 45478031;9855766484179 -51 45477967;-4226702211785 -49 45473103;\
    1503611815189 -49 45473099;-8007891713115 -51 45473098;3274398909161 -49 45473034;33674015767\
    9 -49 45472970;506867881945 -50 45472938;2292487864711 -51 45472842;1468226709785 -49 45472810;\
    2607395181413 -50 45472778;-6219873403845 -49 45470893;-274781523189 -44 45470891;-1297068976\
    6133 -51 45470890;-34172917585399 -51 45470885;-4603803268009 -48 45470853;43083677329491 -51 \
    45470794;4170159947315 -50 45470789;33957105307977 -51 45470725;27858579330421 -51 45413871;-1\
    0242746977061 -51 45413807;15277744576687 -51 45413743;4690654578871 -51 45413647;108357362703\
    1 -47 45413519;-1998849430087 -50 45413487;921829334859 -48 45413455;19052160195589 -51 454133\
    91;-19590917373437 -51 45412847;-3136933225159 -48 45412687;-30146974396043 -51 45412623;14123\
    621687549 -51 45412495;13438755474693 -51 45412431;6110195063679 -51 45407567;6245995655047 -5\
    1 45407563;22562907162021 -51 45407562;247599077921 -49 45407498;-1694231225391 -48 45407402;-\
    7039507301559 -50 45407306;-1353827565341 -51 45407274;14475171517915 -51 45407242;-3571403784\
    9337 -51 45405519;7564940272427 -50 45405515;3331693411645 -51 45405514;10124200440879 -51 454\
    05450;5704393646015 -49 45405354;2637937852767 -49 45405258;18745251444403 -51 45405194;-41571\
    80758799 -51 45346127;-6233183288753 -51 45346122;-2629068972613 -50 45346029;6316660089791 -5\
    0 45346026;-7536635280471 -51 45345994;21151847872335 -51 45345933;-488465343599 -51 45345898;\
    -5681987451943 -51 45345805;7045894089369 -51 45345802;1058117919323 -51 45344077;-13970997935\
    283 -50 45344075;-30442428541151 -51 45344074;12461450175935 -50 45343946;-27868040494113 -51 \
    45343914;20351618925359 -51 45343850;-9365210508847 -51 45343754;-6317785445213 -50 45084079;-\
    7045380522313 -50 45084077;604682650959 -51 45084013;-3656644361379 -50 45083949;1859923304000\
    1 -51 45083917;10956247393261 -51 45083885;1229280807307 -48 45083853;-11979350520071 -51 4508\
    3789;1904552588715 -51 45083757;-11538173109377 -51 45083693;30365382818453 -51 45083661;-1210\
    487436409 -50 45083055;-7256860114619 -51 45083053;-8328320942087 -51 45082989;6785563054813 -\
    50 45082925;26861901032375 -51 45082893;-2318497275679 -50 45082861;-7494610894947 -51 4508282\
    9;-18563539528717 -51 45082765;-1544415868299 -49 45082733;118995307399 -49 45082669;-58778301\
    77881 -51 44955119;7548219565917 -51 44955055;-563127746575 -51 44954991;12048205439 -45 44954\
    927;-733087696467 -50 44954895;1102287534935 -48 44954831;709022692041 -47 44954767;6284365731\
    311 -51 44954735;1410608339617 -49 44954703;4960567021865 -51 44954639;-66972897387 -45 449540\
    95;8947489934357 -50 44953903;-9083458468961 -51 44953871;12446024023407 -51 44953807;-1783820\
    0598173 -51 44953743;13133128589011 -50 44953679;373891876035 -46 44948783;-13933543632877 -5\
    1 44948781;13293889709713 -51 44948779;8198678639485 -51 44948777;3499599436871 -51 44948745;-\
    6704376222719 -51 44948681;8177560793239 -51 44948617;-6020409789985 -51 44948553;140146144875\
    65 -51 44948521;1058152650643 -49 44948489;4185065574379 -50 44946735;-11089414262013 -50 4494\
    6733;19851215604503 -51 44946731;15433700266465 -51 44946729;-6299958454821 -50 44946697;10920\
    315338337 -51 44946633;3211956731415 -49 44946569;3549350610625 -48 44946505;2439886050875 -5\
    1 44946441;-2892515841421 -49 44875023;-26555437412985 -51 44875021;-6454962865059 -50 4487501\
    9;-2822799541745 -49 44875017;3379312181905 -50 44875016;7941584040007 -51 44874827;-407991975\
    4163 -49 44874824;838124929711 -49 44874763;-10277587204099 -50 44874760;-23625435942911 -51 4\
    4866925;1930873329105 -50 44866923;-57343721543725 -51 44866827;-63407120885245 -51 44866603;1\
    003345401119 -51 44866571;-21853806705393 -51 43252141;-453251071105 -48 43252045;317427275498\
    7 -50 43251919;-31101388700811 -51 43251917;-832311704373 -51 43251885;14975833811519 -50 4325\
    1823;2069758278521 -49 43251759;15805855249623 -51 43251757;-6934322892247 -49 43248975;-10401\
    979418213 -51 43248970;7180939614385 -50 43248874;899424940529 -49 43248842;-32160264206157 -5\
    1 43248810;4828286795925 -49 43248746;23784090330221 -51 43248682;-216888502103 -46 43248650;1\
    153444613359 -47 43248045;-45404087428999 -51 43247949;-19418474940725 -51 43247853;2448749600\
    535 -50 43247821;25718304169571 -50 43247789;9044153369277 -50 43247757;14399586509477 -51 432\
    47661;-16258094601121 -50 43246765;-412955552657 -46 43246762;9431907720829 -50 43246757;-2496\
    3078783719 -50 43246698;-26224576362853 -51 43246693;-7540997416023 -50 43246597;-321173683955\
    61 -51 43119949;9613592161921 -49 43119946;-3519344316191 -50 40630671;14173950015527 -51 4063\
    0668;-74781774487 -44 40630636;6980027865565 -50 40630572;-10139672411061 -51 40630479;9568757\
    69271 -50 40630476;1379573948819 -50 40630412;-4562306725393 -49 40630380;4426838055613 -49 40\
    630319;-994456133211 -51 40630316;2843761230165 -49 40627503;-1525467659081 -49 40627500;10418\
    738498783 -51 40627499;-1744040695635 -50 40627497;-494923491653 -48 40627433;11728671611811 -\
    51 40627401;6713836989575 -51 40627337;-238343959953 -49 40627305;4195409260025 -51 40627241;-\
    2177267802349 -51 40627209;5217732190405 -51 40626575;-2492093722279 -49 40626572;601851048386\
    3 -50 40626540;15257961525695 -50 40626476;7448609531879 -50 40626412;5887767593053 -51 406263\
    80;-4571611229803 -50 40626316;1006416544611 -51 40626284;-5839705434273 -50 40626220;-1334202\
    4955613 -51 40625452;-1595209842515 -49 40625451;-2744030560309 -49 40625449;-17471039763111 -\
    51 40625353;4132670193127 -50 40625289;-7225179339335 -50 40625257;-895043234455 -47 40625161;\
    -301336371541 -45 40499567;20143702941681 -51 40499564;3354818752169 -49 40499563;136905593600\
    9 -48 40499499;-9026792327253 -51 40499403;-8281012535823 -51 40499339;18845443680079 -51 4049\
    9276;-197355783369 -46 40499275;-9921571390125 -51 40499243;20727502901439 -51 40498479;-73299\
    40947889 -51 40498475;9696419418357 -50 40498473;-5971973305137 -50 40498377;-13971381953433 -\
    51 40498313;-1703740324885 -48 40498249;-17515567561937 -51 40498185;9781965143 -50 40491375;-\
    2334953792973 -50 40491372;1698805855997 -48 40491371;-10468306915739 -50 40491307;-4798379975\
    879 -49 40491211;-4917739855561 -51 40491147;598195452413 -46 40491083;-7725526484489 -51 4049\
    1051;-3985735886233 -51 40490287;288825465213 -48 40490284;9085540012007 -51 40490283;51464924\
    6733 -46 40490281;-5015071378235 -51 40490185;10193870993055 -51 40490121;12530050503525 -51 4\
    0490057;-3483264570445 -50 40489993;-681904134353 -49 7272812;-6636743090653 -49 7272811;-2539\
    749407745 -48 7272747;20744540112185 -51 7272684;3016211106529 -51 7272683;4961848881603 -50 7\
    272587;-13800785444323 -51 7272524;3386024847751 -51 7272523;2369185804067 -50 7272491;-422670\
    2211785 -49 7265580;1503611815189 -49 7265579;-8007891713115 -51 7265577;3274398909161 -49 726\
    5545;336740157679 -49 7265513;506867881945 -50 7265417;1468226709785 -49 7265353;229248786471\
    1 -51 7265321;2607395181413 -50 7265289;42131848711555 -51 7264620;1221582381863 -50 7264619;-\
    5612160208907 -51 7264555;29666530652963 -51 7264523;4369641516251 -49 7264491;-7132941836651 \
    -50 7264395;-516785061845 -50 7264331;10889336607869 -51 7264299;-15012882145893 -49 7261483;-\
    34172917585399 -51 7261481;-14245053124721 -50 7261417;-12970689766133 -51 7261321;43083677329\
    491 -51 7261225;33957105307977 -51 7261193;-4157180758799 -51 7075116;-2629068972613 -50 70751\
    15;-6233183288753 -51 7075113;-7536635280471 -51 7075049;6316660089791 -50 7075017;21151847872\
    335 -51 7074953;-488465343599 -51 7074921;-5681987451943 -51 7074889;7045894089369 -51 7074825;\
    1058117919323 -51 7071020;-13970997935283 -50 7071019;-30442428541151 -51 7071017;10894894601\
    39 -47 7070953;3745534494823 -50 7070921;-27868040494113 -51 7070857;20351618925359 -51 707082\
    5;-9365210508847 -51 7070729;-10242746977061 -51 7009516;15277744576687 -51 7009515;4690654578\
    871 -51 7009513;27858579330421 -51 7009511;19052160195589 -51 7009415;1083573627031 -47 700938\
    3;921829334859 -48 7009351;-1998849430087 -50 7009287;6245995655047 -51 7007532;2256290716202\
    1 -51 7007529;6110195063679 -51 7007468;247599077921 -49 7007465;-1694231225391 -48 7007340;-1\
    353827565341 -51 7007337;-7039507301559 -50 7007244;14475171517915 -51 7007241;-3136933225159 \
    -48 6993132;-9819460749431 -51 6993131;-5081878411653 -49 6993129;-19590917373437 -51 6993127;\
    14123621687549 -51 6992999;290394414403 -50 6992967;12857966645887 -51 6992903;3331693411645 -\
    51 6991244;10124200440879 -51 6991212;7564940272427 -50 6991148;-35714037849337 -51 6991084;57\
    04393646015 -49 6990956;18745251444403 -51 6990892;2637937852767 -49 6990860;-21853806705393 -\
    51 3012971;1361268470567 -50 3012875;-31101388700811 -51 3012811;7446721409711 -51 3012715;149\
    75833811519 -50 3012683;15805855249623 -51 3012651;-6934322892247 -49 3011851;899424940529 -4\
    9 3011849;-10401979418213 -51 3011848;7180939614385 -50 3011784;23784090330221 -51 3011689;-32\
    160264206157 -51 3011688;4828286795925 -49 3011656;-216888502103 -46 3011592;1153444613359 -4\
    7 2996587;-19418474940725 -51 2996523;-45404087428999 -51 2996491;2448749600535 -50 2996427;25\
    718304169571 -50 2996331;9044153369277 -50 2996299;14399586509477 -51 2996267;-16258094601121 \
    -50 2995307;-412955552657 -46 2995304;-20262672085915 -51 2995301;9431907720829 -50 2995299;-2\
    4963078783719 -50 2995272;-2980952138469 -50 2995267;-7540997416023 -50 2995203;-3211736839556\
    1 -51 2487563;9613592161921 -49 2487560;25525726636351 -51 27023103638929408;668067151023 -50 \
    27023103638900736;-8658781390965 -49 27023103638897152;-643946604737 -50 27023103638896704;-53\
    44470849203 -49 27023103638896648;-454558176197 -46 27023103634706432;917530100901 -47 2702310\
    3634702848;1194870734765 -48 27023103634702400;52113520579 -50 27023103634702344;-221214142708\
    7 -50 27023103500488704;-4534503772915 -50 27023103500485120;-936676621921 -50 270231035004846\
    72;7295760131829 -50 27023103500484616;-188021389769 -47 27023103366270976;-186474750053 -48 2\
    7023103366267392;15197037199633 -51 27023103366266944;343953325761 -49 27023103366266888;-2819\
    42477347 -48 27023103299162112;-801287571883 -47 27023103299158528;8100680438033 -51 270231032\
    99158080;-1012257376295 -49 27023103299158024;-6223988137209 -51 27023103164944384;-4443977630\
    297 -50 27023103164940800;-8507007762841 -51 27023103164940352;23570669487321 -50 270231031649\
    40296"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 16 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ)
    orbit (16 : Fin 302) 16 286 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block344.matrixQ orbit (16 : Fin 302)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (16 : Fin 302) 16 64 222 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (16 : Fin
      302) 80 64 158 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (16 : Fin
      302) 144 64 94 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (16 : Fin
      302) 208 64 30 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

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

end EN.Certificate.ReplayResidualRows.BlockSource344UpperRows016Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource344UpperRows017Count001



open ReplayOrbitCoefficients.Generated.UpperBlock344

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock344.termSlice 17 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "22679040675309 -51 4123;-17149431\
    81825 -48 4124;13499388792645 -51 4125;-20037367285587 -51 4126;-3032051940971 -51 4127;-47825\
    298315657 -51 4128;-1306785916463 -50 4129;-8962731351875 -50 4130;-5256492441447 -51 4131;-15\
    260966021019 -51 4132;-7489578028875 -50 4133;3159005573765 -50 4134;-52931384100797 -51 4135;\
    -302192153821 -47 4136;-62980730834481 -51 4137;8691558815037 -51 4138;6687840285865 -50 4139;\
    -14793083290621 -50 4140;3663387061805 -50 4141;627708644705 -48 4142;-1635382991487 -51 4143;\
    12108768051251 -51 4144;-29428465837097 -51 4145;12905410478699 -51 4146;-14140585457391 -51 4\
    147;10008781866533 -51 4148;43278384552577 -51 4149;-3012027997249 -49 4150;4500893009377 -51 \
    4151;1951020713447 -49 4152;8592756382669 -51 4153;-9627786091053 -50 4154;-17880600031185 -5\
    1 4155;-32659639256215 -51 4156;848097853573 -49 4157;-983144444957 -47 4158;-73958251719 -44 \
    4159;-31644018354593 -51 4160;27074489294453 -51 4161;-5524397203923 -50 4162;-974648113631 -4\
    9 4163;-2405426114513 -51 4164;-13362008458431 -50 4165;-3078107418135 -49 4166;1633120539603\
    1 -51 4167;17337785643019 -51 4168;-113014426927 -50 4169;8702661884277 -51 4170;-160727346340\
    75 -51 4171;6721207471551 -51 4172;1051433585769 -48 4173;-5658865861745 -51 4174;78806685571\
    3 -49 4175;5447144816893 -51 4176;7376679775045 -51 4177;5701030563983 -51 4178;-121817696567\
    3 -49 4179;-1078217045079 -51 4180;-5255053245805 -51 4181;-15415399105645 -51 4182;-290232488\
    6929 -50 4183;11090236630689 -50 4184;675979078317 -48 4185;13450104372777 -50 4186"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (17 : Fin 302) 17 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (17 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (17 : Fin 302)) 4503599627370496 true 17 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "2189575129869 -48 4187;-280850020\
    7297 -50 4188;12596987730989 -51 4189;-10997000014807 -51 4190;14159417454965 -51 4191;5411832\
    114385 -50 4192;205043708255 -48 4193;563224878641 -49 4194;115334543735 -48 4195;909032168199\
    1 -50 4196;11155982016551 -51 4197;-7233320808137 -50 4198;-4538010118287 -50 4199;65387217615\
    15 -51 4200;-8692602270069 -51 4201;-1944403258355 -49 4202;-4107426406311 -51 4203;6437372276\
    149 -51 4204;5960443669081 -51 4205;2455730761073 -47 4206;4295586457967 -48 4207;-13637405343\
    173 -51 4208;-577963997863 -45 4209;-5604563375171 -50 4210;-24786700527367 -50 4211;-42816284\
    265839 -51 4212;11845271902943 -51 4213;-726034493813 -49 4214;-4335295762187 -51 4215;1850201\
    229287 -51 4216;15543669351629 -51 4217;-13197330624003 -51 4218;137917586397 -46 4219;-295370\
    0590447 -49 4220;5168932902357 -50 4221;866407442427 -48 4222;-3753890095873 -51 4223;24424852\
    59759 -50 4224;-2307016700205 -50 4225;7325918334029 -51 4226;3517265209707 -51 4227;-19198729\
    33719 -49 4228;3538302981567 -51 4229;-5100974515445 -50 4230;733087016515 -50 4231;-201466129\
    91431 -51 4232;-7987568273293 -51 4233;-3074114048849 -50 4234;82536922879 -44 4235;7447786635\
    53 -51 4236;-10184824216861 -50 4237;-1976946735793 -49 4238;-12360338748023 -51 4239;15224080\
    94053 -48 4240;-5796663389257 -50 4241;-999493424773 -51 4242;5240948185343 -51 4243;-98435691\
    94709 -50 4244;4197224068783 -51 4245;478689597507 -49 4246;-694215751037 -50 4247;31254702401\
    25 -51 4248;4693384918197 -51 4249;287664510585 -50 4250"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (17 : Fin 302) 81 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (17 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (17 : Fin 302)) 4503599627370496 true 81 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-142122035019 -51 4251;-501300645\
    5343 -51 4252;-858179972199 -49 4253;5118149704291 -50 4254;575164412665 -48 4255;20090376242\
    3 -51 4256;-4392635119003 -51 4257;12033426390295 -51 4258;7431341269487 -51 4259;628220753532\
    3 -51 4260;10512211449351 -50 4261;-7104474839661 -51 4262;4145232832755 -49 4263;138274718564\
    1 -50 4264;213269711877 -47 4265;9276625363069 -51 4266;-15982325057733 -51 4267;-658846125248\
    1 -49 4268;-8260561909847 -50 4269;-10578506138959 -51 4270;10487077886003 -51 4271;9914179649\
    517 -50 4272;10873495395775 -51 4273;16501274796903 -51 4274;2816360963207 -49 4275;5333682535\
    29 -49 4276;-11008654553955 -50 4277;8095498856369 -51 4278;-5152110101317 -50 4279;-620149805\
    4731 -51 4280;22179560419991 -51 4281;860256310961 -51 4282;1728156455971 -50 4283;-6693260761\
    319 -50 4284;-16818316176773 -51 4285;-6447055171915 -50 4286;-23730405352081 -51 4287;2100901\
    194337 -50 4288;11936029095205 -51 4289;-18688323037631 -51 4290;1031194419835 -51 4291;-52201\
    48868265 -51 4292;2792880127481 -51 4293;23713216151829 -51 4294;-24981713884229 -51 4295;1702\
    1768376153 -50 4296;1355617464165 -47 4297;23116724324441 -51 4298;12890663590701 -50 4299;115\
    15797777733 -51 4300;-258651974419 -49 4301;23317319592171 -50 4302;55972210509431 -51 4303;-5\
    264028917723 -51 4304;-104484372507 -49 4305;-16927378286267 -51 4306;-4219380594801 -49 4307;\
    -884004945661 -47 4308;-12586471900847 -50 4309;-50006204399961 -51 4310;-2412039538893 -49 43\
    11;-26975557285691 -51 4312;-32383922639 -44 4313;23774570427849 -51 4314"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (17 : Fin 302) 145 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (17 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (17 : Fin 302)) 4503599627370496 true 145 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "425239755521 -50 4315;27728912457\
    07 -48 4316;-49905321703 -51 4317;1579231068117 -51 4318;10049408481155 -51 4319;144840054358\
    9 -50 4320;7575440664733 -49 4321;-2003061259649 -49 4322;-3894023482061 -50 4323;-8567074240\
    1 -48 4324;3673865004585 -50 4325;1443835148109 -48 4326;8646634346493 -50 4327;8678221799775 \
    -51 4328;3985968440771 -51 4329;-2541274013495 -50 4330;-106111565475 -48 4331;-1833875361857 \
    -50 4332;-8910968029169 -51 4333;-27967351312393 -51 4334;32145339999 -48 4335;-5647438174869 \
    -51 4336;-2234845900877 -47 4337;9117537755433 -50 4338;-7400807774157 -48 4339;-180405316752\
    9 -48 4340;5843407933579 -51 4341;2483985204881 -50 4342;-4017768827367 -51 4343;-322789381631\
    9 -50 4344;3044910134215 -50 4345;-4353545956277 -51 4346;-1692499874097 -50 4347;101923432523\
    5 -50 4348;-1321138013505 -48 4349;15877083210561 -51 4350;-805409567947 -50 4351;-3899468839\
    7 -44 4352;16872421854093 -51 4353;549603498189 -48 4354;-2183890679831 -50 4355;303912278883\
    9 -51 4356;-142295361243 -44 4357;883405555959 -48 4358;5731233991725 -51 4359;10764162459865 \
    -51 4360;2834918005113 -50 4361;-4204647662621 -51 4362;-188606311013 -50 4363;-769194256507 -\
    51 4364;5148356068921 -49 4365;5732696572039 -50 4366;-171293188265 -50 4367;1152829339101 -4\
    7 4368;-5321902755197 -51 4369;9261467196241 -50 4370;-5569771276103 -51 4371;17428459409 -51 \
    4372;19570937482165 -51 4373;9744285151545 -51 4374;5846989916921 -50 4375;-3843529161063 -50 \
    4376;673277946785 -50 4377;3953980205025 -51 4378"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (17 : Fin 302) 209 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (17 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (17 : Fin 302)) 4503599627370496 true 209 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-1706410688157 -48 4379;-53721117\
    3953 -48 4380;1218093993837 -51 4381;-5122305528241 -50 4382;2775125167865 -51 4383;6869985788\
    733 -51 4384;500139934091 -51 4385;-6861562679749 -50 4386;18646198518547 -51 4387;-5419468455\
    405 -51 4388;-2607839048871 -51 4389;1772216753597 -50 4390;-11329378085093 -51 4391;-73679267\
    83217 -51 4392;-1428593345723 -50 4393;4180572354875 -51 4394;12261781687631 -50 4395;-4391702\
    713011 -50 4396;-15095028100285 -51 4397;3264837923415 -50 4398;-10160803113303 -50 4399;11470\
    15419409 -48 4400;-3104567408483 -50 4401;-768418205643 -49 4402;-733957276587 -49 4403;106826\
    3660543 -50 4404;206073088609 -45 4405;769144895629 -47 4406;3595870642123 -51 4407"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (17 : Fin 302) 273 29 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (17 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (17 : Fin 302)) 4503599627370496 true 273 29 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1068263660543 -50 27036852171047424;-1016\
    0803113303 -50 27036851902615552;-768418205643 -49 27036851902611968;3264837923415 -50 2703685\
    1835506688;-3104567408483 -50 27036851835503104;-15095028100285 -51 27036851701285376;35958706\
    42123 -51 27036851634176512;206073088609 -45 27036851499962368;769144895629 -47 27036851499958\
    784;1147015419409 -48 27036851365744640;-733957276587 -49 27036851365741056;-5122305528241 -5\
    0 27036847808974848;-2607839048871 -51 27036847808970816;2775125167865 -51 27036847806906368;-\
    1428593345723 -50 27036847806873664;1218093993837 -51 27036847672688640;-5419468455405 -51 270\
    36847672655936;-6861562679749 -50 27036847339212800;-4391702713011 -50 27036847339209216;39539\
    80205025 -51 27036847337144320;1772216753597 -50 27036847337111616;500139934091 -51 2703684727\
    2103936;4180572354875 -51 27036847272100352;-1706410688157 -48 27036847270035456;-113293780850\
    93 -51 27036847270002752;6869985788733 -51 27036847204995072;12261781687631 -50 27036847204991\
    488;673277946785 -50 27036847202926592;18646198518547 -51 27036847202893888;-537211173953 -48 \
    27036847068708864;-7367926783217 -51 27036847068676160;1152829339101 -47 27036845055410177;-38\
    43529161063 -50 27036845047021569;9261467196241 -50 27036845042827328;17428459409 -51 27036845\
    042827265;-5569771276103 -51 27036845040730624;-5321902755197 -51 27036845040730113;9744285151\
    545 -51 27036845038633472;5846989916921 -50 27036845038632961;19570937482165 -51 2703684503653\
    5809;8222188084593 -50 27034513288757248;10764162459865 -51 27034513288724992;-171293188265 -5\
    0 27034513288724544;8678221799775 -51 27034513286660096;2834918005113 -50 27034513286627392;39\
    85968440771 -51 27034513284562944;5148356068921 -49 27034513284530240;3234066578941 -50 270345\
    13083236352;5731233991725 -51 27034513083204096;5732696572039 -50 27034513083203648;-389402348\
    2061 -50 27034513016127488;-4204647662621 -51 27034513016094784;-85670742401 -48 2703451294901\
    8624;-188606311013 -50 27034512948985920;-332257514713 -50 27034512814800896;883405555959 -48 \
    27034512814768640;-769194256507 -51 27034512814768192;575164412665 -48 27034507118907392;20090\
    3762423 -51 27034506917609472;-4392635119003 -51 27034506917580800;287664510585 -50 2703450658\
    2065152;-858179972199 -49 27034506582036480;4693384918197 -51 27034506514956288;-501300645534\
    3 -51 27034506514927616;-142122035019 -51 27034506380738560;5118149704291 -50 2703450638070988\
    8;3125470240125 -51 27034506313601024;7575440664733 -49 27034504434552832;1019234325235 -50 27\
    034504434549248;1579231068117 -51 27034504430358528;-4017768827367 -51 27034504430354944;-4990\
    5321703 -51 27034504428261376;2483985204881 -50 27034504428257792;23774570427849 -51 270345044\
    26164224;-3227893816319 -50 27034504426160640;10049408481155 -51 27034504417775616;-4353545956\
    277 -51 27034504417772032;425239755521 -50 27034504359084032;3044910134215 -50 270345043590517\
    76;1448400543589 -50 27034504350666752;-1692499874097 -50 27034504350663168;-32383922639 -44 2\
    7034504224866304;-1804053167529 -48 27034504224834048;2772891245707 -48 27034504216449024;5843\
    407933579 -51 27034504216445440;-24981713884229 -51 27034375853965824;23713216151829 -51 27034\
    375845577216;2100901194337 -50 27034375577174016;1031194419835 -51 27034375577141760;-33761469\
    71213 -50 27034375442956288;-151704296299 -47 27034375442924032;-23730405352081 -51 2703437537\
    5815168;-1976946735793 -49 27034373773623296;478689597507 -49 27034373773594624;-1018482421686\
    1 -50 27034373769428992;-694215751037 -50 27034373769400320;744778663553 -51 27034373767331840;\
    4197224068783 -51 27034373767303168;82536922879 -44 27034373700222976;-5796663389257 -50 2703\
    4373700194304;-3074114048849 -50 27034373498896384;1522408094053 -48 27034373498867712;-201466\
    12991431 -51 27034373431787520;5240948185343 -51 27034373431758848;-7987568273293 -51 27034373\
    299666944;-9843569194709 -50 27034373299638272;733087016515 -50 27034373297569792;-99949342477\
    3 -51 27034373297541120;-5100974515445 -50 27034373163352064;-12360338748023 -51 2703437316332\
    3392;2442485259759 -50 27034355985547776;7325918334029 -51 27034355985547328;866407442427 -48 \
    27034355983450176;-1919872933719 -49 27034355972964864;3538302981567 -51 27034355972964416;-23\
    07016700205 -50 27034355968770560;-3753890095873 -51 27034355968770112;3517265209707 -51 27034\
    355964575808;-52148501087385 -51 27025923352068096;-805409567947 -50 27025923352035392;-142295\
    361243 -44 27025923352035336;-50006204399961 -51 27025923349970944;-2183890679831 -50 27025923\
    349938184;-5948059321537 -49 27025923215753216;15877083210561 -51 27025923215720512;3039122788\
    839 -51 27025923215720456;-104484372507 -49 27025923081535488;-38994688397 -44 270259230815027\
    28;-22141551296927 -51 27025922947317760;-1321138013505 -48 27025922947285056;549603498189 -4\
    8 27025922947285000;-16927378286267 -51 27025922880208896;16872421854093 -51 27025922880176136;\
    -15415399105645 -51 27025715182469120;-2953700590447 -49 27025715182440448;-2902324886929 -5\
    0 27025715115360256;5168932902357 -50 27025715115331584;-1078217045079 -51 27025715048251392;-\
    4335295762187 -51 27025715048222720;-5255053245805 -51 27025714914033664;1850201229287 -51 270\
    25714914004992;-1218176965673 -49 27025714846924800;-726034493813 -49 27025714846896128;737667\
    9775045 -51 27025714779815936;-13197330624003 -51 27025714779787264;5447144816893 -51 27025714\
    712707072;15543669351629 -51 27025714712678400;5701030563983 -51 27025714645598208;13791758639\
    7 -46 27025714645569536;788066855713 -49 27025714511380480;11845271902943 -51 2702571451135180\
    8;1355617464165 -47 27025712565191168;32145339999 -48 27025712565190720;17021768376153 -50 270\
    25712563094016;-1833875361857 -50 27025712563093568;55972210509431 -51 27025712560996864;-7400\
    807774157 -48 27025712560996416;11515797777733 -51 27025712556802560;-27967351312393 -51 27025\
    712556802112;23116724324441 -51 27025712554705408;-5647438174869 -51 27025712554704960;2331731\
    9592171 -50 27025712552608256;9117537755433 -50 27025712552607808;-258651974419 -49 2702571255\
    0511104;-2234845900877 -47 27025712550510656;12890663590701 -50 27025712483402240;-89109680291\
    69 -51 27025712483401792;-11008654553955 -50 27025646462992384;-16818316176773 -51 27025646462\
    959680;2816360963207 -49 27025646395883520;-6201498054731 -51 27025646395850816;8095498856369 \
    -51 27025646328774656;-6447055171915 -50 27025646328741952;533368253529 -49 27025646194556928;\
    22179560419991 -51 27025646194524224;16501274796903 -51 27025646060339200;-6693260761319 -50 2\
    7025646060306496;9914179649517 -50 27025645993230336;860256310961 -51 27025645993197632;104870\
    77886003 -51 27025645926121472;-5152110101317 -50 27025645926088768;10873495395775 -51 2702564\
    5791903744;1728156455971 -50 27025645791871040;-1944403258355 -49 27025641899589632;-113014426\
    927 -50 27025641899557376;-8692602270069 -51 27025641897492480;17337785643019 -51 270256418974\
    60224;6437372276149 -51 27025641895395328;-5658865861745 -51 27025641895363072;-4107426406311 \
    -51 27025641891201024;1051433585769 -48 27025641891168768;6538721761515 -51 27025641696165888;\
    6721207471551 -51 27025641696137216;-4538010118287 -50 27025641689874432;-16072734634075 -51 2\
    7025641689842176;11155982016551 -51 27025641494839296;16331205396031 -51 27025641494810624;-72\
    33320808137 -50 27025641488547840;8702661884277 -51 27025641488515584;-8260561909847 -50 27025\
    354405183552;10512211449351 -50 27025354203860992;213269711877 -47 27025354203856960;743134126\
    9487 -51 27025354136748096;-10578506138959 -51 27025354002530368;4145232832755 -49 27025353734\
    098944;-15982325057733 -51 27025353734094912;-2405426114513 -51 27023655542226944;429558645796\
    7 -48 27023655542194688;-3078107418135 -49 27023655540129792;-42816284265839 -51 2702365554009\
    7536;-13362008458431 -50 27023655538032640;-24786700527367 -50 27023655538000384;-97464811363\
    1 -49 27023655403814912;2455730761073 -47 27023655403782656;-5524397203923 -50 270236552716943\
    36;-5604563375171 -50 27023655271662080;-31644018354593 -51 27023655269597184;-13637405343173 \
    -51 27023655269564928;27074489294453 -51 27023655202488320;-577963997863 -45 27023655202456064;\
    -73958251719 -44 27023655135379456;5960443669081 -51 27023655135347200;-29428465837097 -51 27\
    023653528932352;-695606014301 -46 27023653126307840;2618346264941 -49 27023653126279168;668784\
    0285865 -50 27023653059198976;627708644705 -48 27023653059170304;8691558815037 -51 27023652924\
    952576;-17880600031185 -51 27023234366967808;12596987730989 -51 27023234366964224;432783845525\
    77 -51 27023234362773504;14159417454965 -51 27023234362769920;4500893009377 -51 27023234360676\
    352;205043708255 -48 27023234360672768;-14140585457391 -51 27023234358579200;675979078317 -48 \
    27023234358575616;-983144444957 -47 27023234356482048;9090321681991 -50 27023234356478464;8480\
    97853573 -49 27023234354384896;115334543735 -48 27023234354381312;8592756382669 -51 2702323422\
    0167168;2189575129869 -48 27023234220163584;-1714943181825 -48 27023103773147136;-629807308344\
    81 -51 27023103773118464;-8962731351875 -50 27023103638900736;-47825298315657 -51 270231035046\
    83008;-52931384100797 -51 27023103437574144;3159005573765 -50 27023103370465280;-1526096602101\
    9 -51 27023103303356416;-20037367285587 -51 27023103169138688;-302192153821 -47 22518473215185\
    408;22679040675309 -51 22518473215181824;563224878641 -49 22518473215181376;-32659639256215 -5\
    1 22518473215181320;-6588461252481 -49 22518473215181313;-4398181972669 -49 22518472946749952;\
    -3012027997249 -49 22518472946749504;-2808500207297 -50 22518472946749448;-7104474839661 -51 2\
    2518472946749441;5411832114385 -50 22518472946745920;-9627786091053 -50 22518472946745864;9276\
    625363069 -51 22518472946745857;-4144272191209 -50 22518472879641088;10008781866533 -51 225184\
    72879640640;13450104372777 -50 22518472879640584;6282207535323 -51 22518472879640577;-10997000\
    014807 -51 22518472879637056;1951020713447 -49 22518472879637000;1382747185641 -50 22518472879\
    636993;13499388792645 -51 22518472745423360;11090236630689 -50 22518472745419328;1290541047869\
    9 -51 22518472745419272;12033426390295 -51 22518472745419265"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 17 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ)
    orbit (17 : Fin 302) 17 285 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block344.matrixQ orbit (17 : Fin 302)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (17 : Fin 302) 17 64 221 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (17 : Fin
      302) 81 64 157 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (17 : Fin
      302) 145 64 93 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (17 : Fin
      302) 209 64 29 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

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

end EN.Certificate.ReplayResidualRows.BlockSource344UpperRows017Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource344UpperRows018Count001



open ReplayOrbitCoefficients.Generated.UpperBlock344

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock344.termSlice 18 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "318531102065721 -52 4408;22260287\
    939927 -51 4409;-41801903458589 -50 4410;-6443658952367 -49 4411;-18117610502569 -51 4412;-380\
    73132170133 -51 4413;-15154698776477 -50 4414;1560921691473 -49 4415;-143479056594441 -51 4416;\
    41843598557541 -51 4417;821394033571 -50 4418;-133425606780947 -51 4419;-2848957453467 -49 44\
    20;64007746409051 -50 4421;-12193350439761 -50 4422;5712576385471 -51 4423;-7332125259179 -49 \
    4424;-11459732578397 -51 4425;-57575745302227 -51 4426;3626396460487 -48 4427;6615541754145 -4\
    9 4428;14089372720155 -49 4429;27951207599225 -51 4430;-21391483777059 -50 4431;-420287885325\
    9 -48 4432;-187651599487741 -51 4433;36819631086327 -51 4434;-29624451851641 -51 4435;10459764\
    787201 -51 4436;-92838507510925 -51 4437;741688624729 -45 4438;-15820140831671 -48 4439;520909\
    62107835 -51 4440;11616661034531 -49 4441;-778304551831 -49 4442;-4545541875937 -49 4443;-3773\
    0994609079 -51 4444;5056259775427 -51 4445;-9501282708365 -51 4446;-57365757236629 -51 4447;-1\
    286971519259 -48 4448;129669038850827 -50 4449;173557490787071 -51 4450;394857529355 -45 4451;\
    6074696224861 -51 4452;-21648398005099 -51 4453;-42573101305819 -51 4454;6781654173571 -50 445\
    5;21944190666291 -51 4456;15787767387295 -51 4457;4777241492479 -48 4458;-41599208228621 -51 4\
    459;-15437982207671 -51 4460;22461019253497 -51 4461;29664129545679 -51 4462;-15743716010949 -\
    51 4463;-3226185918791 -51 4464;-13071730170751 -51 4465;43170543513439 -51 4466;8741597883704\
    1 -51 4467;-37990993217499 -51 4468;-73825135900961 -51 4469;-51202968783413 -51 4470;14432328\
    008117 -51 4471"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (18 : Fin 302) 18 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (18 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (18 : Fin 302)) 4503599627370496 true 18 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-12540351338895 -50 4472;-1606983\
    57936555 -51 4473;30047410525133 -50 4474;-45747772817551 -51 4475;5417402152405 -49 4476;2529\
    318851681 -49 4477;17052768557353 -50 4478;70865418329605 -51 4479;-7547964725723 -50 4480;-54\
    20115858419 -49 4481;-3070892544055 -48 4482;-12320020804781 -49 4483;-117027636691 -48 4484;-\
    20815169347513 -51 4485;-42438672916801 -51 4486;-1379345254447 -47 4487;55202668266371 -51 44\
    88;-35408466259479 -51 4489;-8679565153305 -49 4490;-4818785501535 -51 4491;44205280703499 -5\
    1 4492;9176713483409 -51 4493;44445283201921 -50 4494;33097531352273 -48 4495;105580223852057 \
    -50 4496;491203277269 -48 4497;-4085930297843 -49 4498;2437316838859 -49 4499;-2017175029665 -\
    48 4500;-10458630373257 -50 4501;-14596491239071 -50 4502;-3724089382565 -48 4503;544114272086\
    1 -50 4504;43764412654853 -51 4505;-55641859588767 -51 4506;-57602801215441 -51 4507;-11171664\
    401293 -50 4508;-7289201688423 -51 4509;366959488673 -46 4510;13286886473489 -50 4511;35980352\
    922407 -51 4512;9981754844455 -51 4513;10226990542843 -50 4514;11364913312793 -49 4515;-831886\
    3958813 -50 4516;5951001476587 -49 4517;41396466844421 -50 4518;-8533574610285 -49 4519;233497\
    62883421 -50 4520;12665388633407 -50 4521;-54282528903241 -51 4522;-15951802615319 -51 4523;-5\
    367861067837 -51 4524;-31398256305633 -51 4525;-16851501050889 -51 4526;-12690354026595 -50 45\
    27;50971477197969 -51 4528;429840479893 -48 4529;12160568155053 -51 4530;45455412044411 -51 45\
    31;-851234124849 -48 4532;6382677747077 -49 4533;-1138150136577 -51 4534;-1306883736301 -49 45\
    35"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (18 : Fin 302) 82 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (18 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (18 : Fin 302)) 4503599627370496 true 82 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-12331446417249 -51 4536;21820111\
    556003 -51 4537;-21460352797323 -50 4538;-3819161339203 -49 4539;-11517884456773 -50 4540;6109\
    1021234773 -51 4541;-3056993510211 -50 4542;-1057610222401 -51 4543;-59960667387729 -51 4544;-\
    42430942267649 -50 4545;20543537450463 -51 4546;-22776488356061 -51 4547;16391078174181 -51 45\
    48;-4403561984639 -49 4549;-6881523166203 -51 4550;11278248012201 -51 4551;35667596903293 -51 \
    4552;165006115837161 -51 4553;86851538144939 -51 4554;-6230448882709 -51 4555;-3455644268443 -\
    47 4556;-3696659149425 -50 4557;18919158661835 -51 4558;-2044808992617 -50 4559;1204216248745 \
    -51 4560;65742190535087 -51 4561;29631516221677 -51 4562;-19749668132909 -50 4563;-39694499549\
    25 -48 4564;-23056817901029 -51 4565;126831087201 -46 4566;1523505692347 -50 4567;-28320245597\
    23 -51 4568;84075547064691 -51 4569;44282671564439 -51 4570;-61700755388275 -51 4571;386343509\
    2963 -47 4572;-14932938903745 -50 4573;-22879429881927 -51 4574;41894803489463 -51 4575;109840\
    00508893 -51 4576;-1507013953861 -48 4577;-1414692531013 -46 4578;17863720891081 -50 4579;-255\
    08969447125 -50 4580;-47163294953249 -50 4581;-5008410143831 -48 4582;-16808786113621 -51 4583;\
    -3696259807021 -49 4584;130952379301015 -50 4585;10794570960547 -49 4586;115946470842955 -51 \
    4587;21217180861843 -51 4588;-1920865813695 -51 4589;-2445486078267 -50 4590;1886850754411 -4\
    6 4591;53724544501667 -51 4592;64415841577471 -51 4593;58630024337805 -51 4594;-1609448986615\
    5 -50 4595;12216836419759 -51 4596;2978751424609 -50 4597;-8721593606299 -50 4598;-83000740008\
    13 -49 4599"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (18 : Fin 302) 146 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (18 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (18 : Fin 302)) 4503599627370496 true 146 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-4011564066717 -48 4600;-80756305\
    17615 -51 4601;-11259971967913 -51 4602;88883324262825 -51 4603;-1484364618639 -46 4604;-20694\
    115115827 -51 4605;6863826267503 -50 4606;6830006901105 -50 4607;5229462708273 -51 4608;-26596\
    930143337 -51 4609;-6509823050803 -50 4610;-4540445286411 -48 4611;-425652626149 -50 4612;-992\
    59864123387 -51 4613;-19743177939147 -50 4614;-16349742697119 -51 4615;609033225677 -50 4616;-\
    77542587321607 -51 4617;-3961944679477 -47 4618;-63987605135673 -50 4619;-311683802881 -43 462\
    0;94185533458429 -51 4621;-75599419654889 -50 4622;-65866021692919 -50 4623;3264241879907 -51 \
    4624;-9034838922991 -49 4625;51466146597 -46 4626;82134624859 -50 4627;-72747225990283 -51 462\
    8;-21927856197467 -50 4629;-12113918621921 -50 4630;-19862313476617 -51 4631;-9568986855631 -5\
    0 4632;48733433697319 -51 4633;-1925499148409 -46 4634;38562567033741 -51 4635;56560089492405 \
    -51 4636;-1549820284487 -50 4637;23772073977719 -50 4638;75153451846857 -50 4639;406283057932\
    1 -49 4640;-302480088673 -47 4641;-2726259281389 -47 4642;1162570242929 -50 4643;144005581890\
    7 -51 4644;-17935974336481 -51 4645;-7314051765233 -51 4646;-15283782839125 -50 4647;988285207\
    7227 -51 4648;-41809495010117 -51 4649;-57199281697999 -51 4650;-24051763234825 -50 4651;-3792\
    772514093 -50 4652;7504373481235 -48 4653;-1942479764637 -47 4654;1466527196211 -49 4655;82876\
    47435533 -50 4656;-976495082237 -47 4657;-7957274586869 -51 4658;27818124363669 -50 4659;-7417\
    220394961 -50 4660;-7744944822081 -50 4661;-21913771787371 -51 4662;-1692201890549 -49 4663"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (18 : Fin 302) 210 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (18 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (18 : Fin 302)) 4503599627370496 true 210 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "14045386550435 -51 4664;-53831971\
    159 -43 4665;1703813109129 -48 4666;668168279443 -50 4667;1962389396535 -47 4668;434670236502\
    5 -51 4669;28599172315641 -51 4670;4378440930721 -51 4671;-4397485856573 -51 4672;349634558114\
    5 -50 4673;-4428738718243 -50 4674;5083556945601 -51 4675;14163465932889 -50 4676;-62978477264\
    3 -51 4677;-314678519851 -49 4678;34671424537 -49 4679;-35324551410567 -51 4680;4256343019763 \
    -49 4681;16705472054281 -51 4682;-8345573888153 -49 4683;-54839722616209 -51 4684;-18003772358\
    259 -51 4685;13369878181583 -51 4686;-1268595451209 -51 4687;-9880212526273 -50 4688;372504295\
    2475 -51 4689;2823084512431 -51 4690;17356939999769 -51 4691"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (18 : Fin 302) 274 28 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (18 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (18 : Fin 302)) 4503599627370496 true 274 28 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-9880212526273 -50 46005743;1336987818158\
    3 -51 46005679;-18003772358259 -51 46005615;-8345573888153 -49 46005551;16705472054281 -51 460\
    05519;4256343019763 -49 46005455;17356939999769 -51 46005391;2823084512431 -51 46005359;372504\
    2952475 -51 46005327;-1268595451209 -51 46005295;-54839722616209 -51 46005263;-629784772643 -5\
    1 46004719;5083556945601 -51 46004655;-4428738718243 -50 46004591;3496345581145 -50 46004527;-\
    4397485856573 -51 46004495;4378440930721 -51 46004431;-35324551410567 -51 46004367;3467142453\
    7 -49 46004335;-314678519851 -49 46004303;14163465932889 -50 46004271;1703813109129 -48 460036\
    31;668168279443 -50 46003629;-53831971159 -43 46003565;28599172315641 -51 46003343;-2191377178\
    7371 -51 46003341;4346702365025 -51 46003311;-1692201890549 -49 46003309;1962389396535 -47 460\
    03279;-7744944822081 -50 46003277;14045386550435 -51 46003213;8287647435533 -50 46002607;-9764\
    95082237 -47 46002605;1466527196211 -49 46002541;-7417220394961 -50 46002319;7504373481235 -4\
    8 46002317;27818124363669 -50 46002287;-1942479764637 -47 46002285;-7957274586869 -51 46002255;\
    -3792772514093 -50 46002253;-41809495010117 -51 46001647;-15283782839125 -50 46001583;-731405\
    1765233 -51 46001519;-46663470650743 -51 46001295;-54874141212141 -51 46001263;-3373729642499\
    7 -51 46001199;-17935974336481 -51 46001167;75153451846857 -50 46000623;-1549820284487 -50 460\
    00559;56560089492405 -51 46000495;33722885614973 -51 46000271;-11341162607951 -49 46000239;962\
    77581652757 -51 46000175;-12113918621921 -50 45936111;-21927856197467 -50 45936047;-7274722599\
    0283 -51 45935983;-9568986855631 -50 45935919;-19862313476617 -51 45935887;51466146597 -46 459\
    35759;-9034838922991 -49 45935727;3264241879907 -51 45935663;82134624859 -50 45935631;94185533\
    458429 -51 45935087;-311683802881 -43 45935023;-63987605135673 -50 45934959;-65866021692919 -5\
    0 45934895;-75599419654889 -50 45934863;-3961944679477 -47 45934735;-77542587321607 -51 459347\
    03;609033225677 -50 45934639;-4540445286411 -48 45610415;-99259864123387 -51 45610413;-6509823\
    050803 -50 45610349;-16349742697119 -51 45610253;-425652626149 -50 45610221;-19743177939147 -5\
    0 45610189;6830006901105 -50 45610125;5229462708273 -51 45610093;6863826267503 -50 45610061;-2\
    6596930143337 -51 45609997;-8075630517615 -51 45609391;88883324262825 -51 45609389;-4011564066\
    717 -48 45609325;-20694115115827 -51 45609229;-11259971967913 -51 45609197;-1484364618639 -46 \
    45609165;-8721593606299 -50 45609101;-8300074000813 -49 45609069;2978751424609 -50 45609037;-3\
    819161339203 -49 45608431;21820111556003 -51 45608367;-12331446417249 -51 45608303;61091021234\
    773 -51 45608207;-11517884456773 -50 45608175;-21460352797323 -50 45608143;-1138150136577 -51 \
    45608079;6382677747077 -49 45608047;-851234124849 -48 45607983;-1306883736301 -49 45607951;429\
    840479893 -48 45607407;-12690354026595 -50 45607343;-16851501050889 -51 45607279;4545541204441\
    1 -51 45607183;12160568155053 -51 45607151;50971477197969 -51 45607119;-31398256305633 -51 456\
    07055;-5367861067837 -51 45607023;-15951802615319 -51 45606959;10984000508893 -51 45544879;-14\
    14692531013 -46 45544877;41894803489463 -51 45544813;17863720891081 -50 45544717;-150701395386\
    1 -48 45544685;3863435092963 -47 45544589;-14932938903745 -50 45544557;-61700755388275 -51 455\
    44525;-22879429881927 -51 45544461;1523505692347 -50 45543855;84075547064691 -51 45543853;1268\
    31087201 -46 45543789;44282671564439 -51 45543693;-2832024559723 -51 45543661;-3969449954925 -\
    48 45543565;-23056817901029 -51 45543533;-19749668132909 -50 45543501;23349762883421 -50 45542\
    895;-8533574610285 -49 45542831;41396466844421 -50 45542767;-54282528903241 -51 45542671;12665\
    388633407 -50 45542639;-8318863958813 -50 45542543;11364913312793 -49 45542511;10226990542843 \
    -50 45542447;5951001476587 -49 45542415;13286886473489 -50 45541871;366959488673 -46 45541807;\
    -7289201688423 -51 45541743;9981754844455 -51 45541647;35980352922407 -51 45541615;-1117166440\
    1293 -50 45541519;-57602801215441 -51 45541487;-55641859588767 -51 45541423;64415841577471 -5\
    1 45479343;58630024337805 -51 45479341;53724544501667 -51 45479277;12216836419759 -51 45479181;\
    -16094489866155 -50 45479117;-1920865813695 -51 45479053;-2445486078267 -50 45479021;21217180\
    861843 -51 45478989;1886850754411 -46 45478925;-3696259807021 -49 45478223;130952379301015 -5\
    0 45478218;115946470842955 -51 45478157;-16808786113621 -51 45478154;10794570960547 -49 454780\
    90;-47163294953249 -50 45478029;-25508969447125 -50 45477965;-5008410143831 -48 45477962;54411\
    42720861 -50 45473263;43764412654853 -51 45473135;-14596491239071 -50 45473103;-1045863037325\
    7 -50 45473039;-3724089382565 -48 45472975;2437316838859 -49 45472943;-4085930297843 -49 45472\
    847;-2017175029665 -48 45472815;491203277269 -48 45472783;33097531352273 -48 45471149;10558022\
    3852057 -50 45471085;-4818785501535 -51 45470895;9176713483409 -51 45470893;44205280703499 -5\
    1 45470861;-8679565153305 -49 45470799;44445283201921 -50 45470797;-35408466259479 -51 4547073\
    3;1204216248745 -51 45413807;65742190535087 -51 45413805;-2044808992617 -50 45413741;296315162\
    21677 -51 45413645;-3455644268443 -47 45413517;-3696659149425 -50 45413485;-6230448882709 -51 \
    45413453;18919158661835 -51 45413389;11278248012201 -51 45412687;165006115837161 -51 45412682;\
    86851538144939 -51 45412621;-4403561984639 -49 45412618;-42430942267649 -50 45412493;-10576102\
    22401 -51 45412429;-22776488356061 -51 45412426;-1379345254447 -47 45407727;55202668266371 -5\
    1 45407599;-42438672916801 -51 45407567;-20815169347513 -51 45407503;-12320020804781 -49 45407\
    407;-3070892544055 -48 45407311;-117027636691 -48 45407279;-5420115858419 -49 45407247;7086541\
    8329605 -51 45405679;-7547964725723 -50 45405551;2529318851681 -49 45405519;-45747772817551 -5\
    1 45405455;-160698357936555 -51 45405359;14432328008117 -51 45405263;-73825135900961 -51 45405\
    199;43170543513439 -51 45346287;-3226185918791 -51 45346127;17918065706523 -49 45346031;-13071\
    730170751 -51 45345999;22461019253497 -51 45345935;-15437982207671 -51 45345903;-596753934147\
    1 -50 45345807;15787767387295 -51 45344173;4777241492479 -48 45344109;6781654173571 -50 453440\
    77;21944190666291 -51 45343951;-42573101305819 -51 45343949;-21648398005099 -51 45343917;60746\
    96224861 -51 45343855;394857529355 -45 45343757;-9880212526273 -50 45084143;13369878181583 -5\
    1 45084079;-18003772358259 -51 45084015;17356939999769 -51 45083951;2823084512431 -51 45083919;\
    3725042952475 -51 45083887;-1268595451209 -51 45083855;-8345573888153 -49 45083791;1670547205\
    4281 -51 45083759;4256343019763 -49 45083695;-54839722616209 -51 45083663;-629784772643 -51 45\
    083119;5083556945601 -51 45083055;-4428738718243 -50 45082991;-35324551410567 -51 45082927;346\
    71424537 -49 45082895;-314678519851 -49 45082863;14163465932889 -50 45082831;3496345581145 -5\
    0 45082767;-4397485856573 -51 45082735;4378440930721 -51 45082671;1703813109129 -48 44955055;6\
    68168279443 -50 44955053;-53831971159 -43 44954989;4346702365025 -51 44954925;28599172315641 -\
    51 44954893;1962389396535 -47 44954829;-21913771787371 -51 44954765;-1692201890549 -49 4495473\
    3;-7744944822081 -50 44954701;14045386550435 -51 44954637;8287647435533 -50 44953903;278181243\
    63669 -50 44953901;-976495082237 -47 44953897;-7417220394961 -50 44953869;1466527196211 -49 44\
    953865;-7957274586869 -51 44953801;7504373481235 -48 44953737;-3792772514093 -50 44953677;-194\
    2479764637 -47 44953673;-41809495010117 -51 44948975;-24051763234825 -50 44948911;-57199281697\
    999 -51 44948847;-15283782839125 -50 44948783;-7314051765233 -51 44948751;9882852077227 -51 44\
    948687;1440055818907 -51 44948623;1162570242929 -50 44948559;-17935974336481 -51 44948527;-272\
    6259281389 -47 44948495;75153451846857 -50 44946927;-302480088673 -47 44946863;4062830579321 -\
    49 44946799;-1549820284487 -50 44946735;56560089492405 -51 44946703;23772073977719 -50 4494663\
    9;38562567033741 -51 44946575;-1925499148409 -46 44946511;48733433697319 -51 44946447;-9568986\
    855631 -50 44875055;-72747225990283 -51 44875053;-12113918621921 -50 44875049;-21927856197467 \
    -50 44875021;-19862313476617 -51 44875017;82134624859 -50 44874829;51466146597 -46 44874825;32\
    64241879907 -51 44874765;-9034838922991 -49 44874761;-63987605135673 -50 44866831;-65866021692\
    919 -50 44866829;-311683802881 -43 44866827;-75599419654889 -50 44866825;94185533458429 -51 44\
    866824;609033225677 -50 44866601;-3961944679477 -47 44866600;-77542587321607 -51 44866568;-128\
    6971519259 -48 43252045;129669038850827 -50 43252042;58095866775221 -50 43251914;-377309946090\
    79 -51 43251882;5056259775427 -51 43251818;-27683450212113 -51 43251754;14089372720155 -49 432\
    49135;3626396460487 -48 43248975;-57575745302227 -51 43248879;6615541754145 -49 43248847;-7332\
    125259179 -49 43248815;5712576385471 -51 43248751;-11459732578397 -51 43248687;-1219335043976\
    1 -50 43248655;-15820140831671 -48 43247949;11616661034531 -49 43247946;-778304551831 -49 4324\
    7850;-92838507510925 -51 43247818;-187651599487741 -51 43247786;-29624451851641 -51 43247754;-\
    21391483777059 -50 43247658;64007746409051 -50 43247021;-7166652371453 -49 43246765;-807983335\
    48505 -50 43246703;-133425606780947 -51 43246701;-41801903458589 -50 43246605;318531102065721 \
    -52 43120045;-52673304988407 -51 40630572;-425652626149 -50 40630571;-99259864123387 -51 40630\
    569;-13126500494975 -49 40630473;6830006901105 -50 40630409;5229462708273 -51 40630377;-128692\
    77608331 -51 40630313;-3819161339203 -49 40627695;61091021234773 -51 40627599;-11517884456773 \
    -50 40627567;21820111556003 -51 40627503;-12331446417249 -51 40627439;-21460352797323 -50 4062\
    7407;-1138150136577 -51 40627343;6382677747077 -49 40627311;-1306883736301 -49 40627247;-85123\
    4124849 -48 40627215;-20694115115827 -51 40626479;-8075630517615 -51 40626476;-11259971967913 \
    -51 40626475;88883324262825 -51 40626473;-1484364618639 -46 40626409;-4011564066717 -48 406263\
    77;-8721593606299 -50 40626313;-8300074000813 -49 40626281;2978751424609 -50 40626217;45455412\
    044411 -51 40625551;429840479893 -48 40625548;12160568155053 -51 40625516;-12690354026595 -50 \
    40625452;50971477197969 -51 40625359;-16851501050889 -51 40625356;-31398256305633 -51 40625292;\
    -5367861067837 -51 40625260;-15951802615319 -51 40625164;17863720891081 -50 40499503;-1072111\
    121995 -51 40499499;-1414692531013 -46 40499497;41894803489463 -51 40499401;3863435092963 -47 \
    40499337;-52745307689417 -51 40499273;-61700755388275 -51 40499241;-54282528903241 -51 4049854\
    3;12665388633407 -50 40498540;23349762883421 -50 40498539;-8533574610285 -49 40498475;41396466\
    844421 -50 40498379;-8318863958813 -50 40498315;5951001476587 -49 40498252;11364913312793 -49 \
    40498251;10226990542843 -50 40498187;44282671564439 -51 40491311;-2832024559723 -51 40491308;1\
    523505692347 -50 40491307;84075547064691 -51 40491305;126831087201 -46 40491209;-396944995492\
    5 -48 40491145;-23056817901029 -51 40491081;-19749668132909 -50 40491049;9981754844455 -51 404\
    90351;35980352922407 -51 40490348;13286886473489 -50 40490347;366959488673 -46 40490283;-72892\
    01688423 -51 40490187;-11171664401293 -50 40490123;-57602801215441 -51 40490059;-5564185958876\
    7 -51 40489995;38316338998615 -50 7272747;58630024337805 -51 7272745;21535564769357 -51 727268\
    1;-1920865813695 -51 7272585;81596405002995 -51 7272521;-2445486078267 -50 7272489;54411427208\
    61 -50 7265676;43764412654853 -51 7265644;-14596491239071 -50 7265580;-10458630373257 -50 7265\
    548;-3724089382565 -48 7265516;2437316838859 -49 7265420;-2017175029665 -48 7265356;-408593029\
    7843 -49 7265324;491203277269 -48 7265292;115946470842955 -51 7264556;-3696259807021 -49 72645\
    55;130952379301015 -50 7264553;10794570960547 -49 7264521;-16808786113621 -51 7264489;-4716329\
    4953249 -50 7264393;-25508969447125 -50 7264329;-5008410143831 -48 7264297;105580223852057 -5\
    0 7261548;33097531352273 -48 7261547;9176713483409 -51 7261483;44445283201921 -50 7261420;4420\
    5280703499 -51 7261419;-4818785501535 -51 7261323;-8679565153305 -49 7261227;-35408466259479 -\
    51 7261195;43170543513439 -51 7075212;87415978837041 -51 7075180;-3226185918791 -51 7075116;-1\
    3071730170751 -51 7075052;-15743716010949 -51 7075020;22461019253497 -51 7074956;-154379822076\
    71 -51 7074924;29664129545679 -51 7074892;-41599208228621 -51 7074828;15787767387295 -51 70711\
    16;4777241492479 -48 7071084;6781654173571 -50 7071020;21944190666291 -51 7070956;-42573101305\
    819 -51 7070924;-21648398005099 -51 7070860;6074696224861 -51 7070828;394857529355 -45 7070732;\
    65742190535087 -51 7009676;-2044808992617 -50 7009644;29631516221677 -51 7009580;120421624874\
    5 -51 7009516;18919158661835 -51 7009420;-3455644268443 -47 7009388;-6230448882709 -51 7009356;\
    -3696659149425 -50 7009292;-42438672916801 -51 7007468;-20815169347513 -51 7007467;5520266826\
    6371 -51 7007465;-1379345254447 -47 7007463;-117027636691 -48 7007339;-12320020804781 -49 7007\
    335;-5420115858419 -49 7007243;-3070892544055 -48 7007239;165006115837161 -51 6993292;-4403561\
    984639 -49 6993260;86851538144939 -51 6993196;11278248012201 -51 6993132;-42430942267649 -50 6\
    993004;-1057610222401 -51 6992972;-22776488356061 -51 6992908;2529318851681 -49 6991084;-45747\
    772817551 -51 6991083;-7547964725723 -50 6991081;70865418329605 -51 6991079;-160698357936555 -\
    51 6990951;-73825135900961 -51 6990887;14432328008117 -51 6990855;-1286971519259 -48 3012875;1\
    73557490787071 -51 3012873;129669038850827 -50 3012872;-57365757236629 -51 3012808;-9501282708\
    365 -51 3012713;-37730994609079 -51 3012712;5056259775427 -51 3012680;-4545541875937 -49 30126\
    48;14089372720155 -49 3011947;13868334675119 -49 3011851;-57575745302227 -51 3011787;-40788233\
    615113 -51 3011691;5712576385471 -51 3011659;-12193350439761 -50 3011595;-15820140831671 -48 2\
    996491;-778304551831 -49 2996489;11616661034531 -49 2996488;-92838507510925 -51 2996424;-18765\
    1599487741 -51 2996328;-29624451851641 -51 2996296;-21391483777059 -50 2996264;64007746409051 \
    -50 2995563;-133425606780947 -51 2995371;-7166652371453 -49 2995307;-80798333548505 -50 299527\
    5;-41801903458589 -50 2995211;318531102065721 -52 2487659;-2848957453467 -49 27023103773118464;\
    52090962107835 -51 27023103773114880;17052768557353 -50 27023103773114432;35667596903293 -51 \
    27023103773114376;41843598557541 -51 27023103638900736;741688624729 -45 27023103638897152;5417\
    402152405 -49 27023103638896704;-6881523166203 -51 27023103638896648;1560921691473 -49 2702310\
    3504683008;10459764787201 -51 27023103504679424;30047410525133 -50 27023103504678976;163910781\
    74181 -51 27023103504678920;-38073132170133 -51 27023103370465280;36819631086327 -51 270231033\
    70461696;-12540351338895 -50 27023103370461248;20543537450463 -51 27023103370461192;-644365895\
    2367 -49 27023103303356416;-4202878853259 -48 27023103303352832;-51202968783413 -51 2702310330\
    3352384;-59960667387729 -51 27023103303352328;22260287939927 -51 27023103169138688;27951207599\
    225 -51 27023103169135104;-37990993217499 -51 27023103169134656;-3056993510211 -50 27023103169\
    134600"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 18 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ)
    orbit (18 : Fin 302) 18 284 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block344.matrixQ orbit (18 : Fin 302)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (18 : Fin 302) 18 64 220 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (18 : Fin
      302) 82 64 156 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (18 : Fin
      302) 146 64 92 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (18 : Fin
      302) 210 64 28 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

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

end EN.Certificate.ReplayResidualRows.BlockSource344UpperRows018Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource344UpperRows019Count001



open ReplayOrbitCoefficients.Generated.UpperBlock344

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock344.termSlice 19 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "5005376510641 -49 922;13818532533\
    417 -51 923;1613736381129 -48 929;41940370447229 -51 930;-10457590301151 -51 931;-54283436334\
    9 -46 932;31358583953371 -51 924;-5063044040119 -50 925;574406858303 -50 926;7464290290639 -5\
    0 927;4423897780053 -50 928;18718982386701 -51 933;62028748165869 -51 934;-13322679476417 -51 \
    948;6533379989345 -51 952;-21311419747737 -51 953;-973978242989 -50 954;-15308762092427 -51 94\
    9;-8357979134259 -51 950;-94065211919 -51 951;22823089277 -51 955;32899839825323 -51 994;-1002\
    1418430813 -50 995;23352822802341 -51 1000;9431902280981 -51 1001;-18119930810931 -51 1002;-54\
    92575087513 -50 1003;5416159242839 -50 996;-2726929059347 -49 997;10353394513877 -51 998;-2346\
    488369277 -47 999;-4272602123761 -50 1004;24268008008507 -51 1005;-5098978818777 -50 1006;-155\
    74071373003 -50 1015;-6275237759099 -51 1018;-2108286762323 -51 1019;1935960323533 -49 1020;-4\
    322944960255 -51 1016;-3184144577715 -49 1017;5290094351897 -48 1021;11331962520165 -49 1022;5\
    06680295795 -48 1007;-4592816220657 -51 1011;-2793841231419 -49 1012;4189396114295 -50 1008;28\
    6312907039 -48 1009;167910388081 -46 1010;-6893292291753 -51 1013;575718731521 -49 1014;-13931\
    045898375 -51 1023;32110635921 -50 1027;-4889212031163 -51 1028;8301558712793 -51 1029;3326320\
    440371 -51 1024;14357081886069 -50 1025;-1425091385109 -49 1026;8916684225921 -51 1030;1696343\
    599077 -51 1031;3038540783197 -49 956;-1380130964919 -47 957;12039981212535 -51 962;-320915891\
    1553 -51 963;-501039003033 -49 964"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (19 : Fin 302) 19 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (19 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (19 : Fin 302)) 4503599627370496 true 19 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-27193959126135 -50 965;-50895650\
    71609 -51 958;-22576306132847 -51 959;931044188141 -47 960;-470772710299 -51 961;-305300471504\
    5 -50 966;406446294369 -46 967;10202783682051 -51 968;-1581126607585 -49 977;-10702772330417 -\
    51 980;-8596439535985 -51 981;813953404085 -48 982;8079317601259 -51 978;-13659954856235 -51 9\
    79;1799694496217 -51 983;2270144874199 -51 984;-415208193869 -46 969;-1198447078527 -48 973;-2\
    1857227556857 -51 974;-5952575084843 -51 970;-5490238820711 -50 971;-12037768708491 -51 972;50\
    685124267053 -51 975;41326899653999 -51 976;-1568207809711 -48 985;-9145562945655 -51 989;9478\
    595790617 -51 990;-11578721083507 -51 991;-5784254828437 -51 986;-10992276408429 -51 987;-2563\
    717468561 -49 988;-1328476432945 -50 992;22705233626217 -51 993;-2100631552563 -49 1032;-66563\
    55370351 -50 1035;2290220959637 -50 1036;-9966724983851 -51 1033;5677908590107 -51 1034;854373\
    9820837 -51 1037;-7559447110089 -51 1039;294051196773 -50 1038;-1016088694439 -49 1049;3789708\
    108837 -48 1052;-11863364422913 -51 1053;3020962971741 -51 1054;6491209257309 -50 1050;1481448\
    6664539 -51 1051;1197547860633 -50 1055;-819651842737 -50 1057;2969051158289 -51 1056;-5677372\
    539345 -51 1040;17284840857969 -51 1044;-11293375105095 -51 1045;1642811976127 -49 1041;-26203\
    45234679 -51 1042;-3066775762077 -51 1043;9409404018901 -51 1046;1342964424097 -48 1048;604372\
    7287537 -50 1047;1456246235509 -49 1058;-3684532735021 -50 1062;-3436580418169 -51 1063;-31714\
    58293179 -51 1064;-3395117785613 -50 1059"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (19 : Fin 302) 83 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (19 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (19 : Fin 302)) 4503599627370496 true 83 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-13609988891957 -51 1060;-1511633\
    3586277 -51 1061;-4048270110271 -51 1065;-7887444753637 -51 1067;872643586253 -51 1066;-158252\
    33949 -49 1068;-5396356782965 -51 1069;9300829277213 -51 1074;4730811172321 -51 1075;522022341\
    905 -50 1076;15811811281019 -51 1077;12963471349 -47 1070;-8388027940549 -51 1071;30343212846\
    5 -45 1072;22847177867247 -51 1073;-17635224347461 -51 1078;7071101292883 -51 1079;22944403989\
    083 -50 1080;-10645805791849 -51 1089;-10266380649997 -51 1092;3963627803811 -51 1093;37046201\
    58219 -51 1094;-276230692999 -50 1090;2414939754041 -51 1091;6562484522453 -51 1095;7790973106\
    99 -49 1096;-215649007283 -45 1081;432087716327 -49 1085;2858718128233 -51 1086;2447516839559 \
    -49 1082;1416253978693 -50 1083;6026181262093 -50 1084;14877813050489 -51 1087;3692874758241 -\
    50 1088;-5045673008595 -49 1097;3798767908005 -50 1101;13841648702111 -51 1102;-8764633815367 \
    -50 1103;7516696810427 -51 1098;274473129065 -47 1099;-13053966166145 -51 1100;-4177378742571 \
    -51 1104;-3194857467551 -51 1105;9937668347889 -51 1142;1140648009137 -51 1145;-2033467909784\
    5 -50 1146;-8304874115329 -51 1143;-27943100094719 -51 1144;40204143159241 -51 1147;-396326992\
    6445 -49 1148;-10604536378675 -49 1149;-2127548428731 -51 1159;-96991446661 -47 1162;136921999\
    8163 -51 1163;20451637711913 -51 1164;-290191301557 -47 1160;955791253955 -51 1161;19080161592\
    73 -50 1165;-223750014155 -48 1166;-3147195482285 -51 1167;106096043405 -49 1150;-108252777369\
    39 -51 1154;-11585457730481 -51 1155;-5139046461211 -50 1151"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (19 : Fin 302) 147 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (19 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (19 : Fin 302)) 4503599627370496 true 147 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-3741884967621 -51 1152;115941147\
    74579 -51 1153;-9978273437419 -51 1156;-13460374100715 -51 1157;-9818043417075 -51 1158;-44493\
    78903371 -51 1168;408264004161 -46 1172;350125256037 -50 1173;-7914025528299 -51 1174;-5454623\
    350025 -51 1169;2089139437427 -50 1170;8306769208067 -50 1171;-8070739757635 -51 1175;-5696449\
    82565 -51 1176;1222915505757 -49 1177;1139776722483 -50 1106;15654608378371 -51 1109;-37086393\
    212173 -51 1110;-13077341315813 -51 1107;-24123595814141 -51 1108;40679301164937 -51 1111;1398\
    1599301975 -51 1112;-3974074087757 -51 1113;-3189898479305 -50 1123;330478451907 -51 1126;-646\
    0030233753 -50 1127;614296774347 -47 1128;-3909208739265 -51 1124;-1146738022645 -49 1125;3358\
    022991825 -49 1129;-6299603394023 -51 1130;3313143050435 -51 1131;-176342798119 -51 1114;18979\
    08578267 -49 1118;-2112829696195 -51 1119;4852527676057 -51 1115;1721804987645 -50 1116;458122\
    1768717 -50 1117;2577913972719 -51 1120;4826057919025 -50 1121;858842539379 -51 1122;-76937756\
    97433 -51 1132;-291036314417 -48 1136;-2219637557121 -51 1137;-15000832176331 -51 1138;4849848\
    930605 -51 1133;-13865757233395 -51 1134;-2406913546605 -51 1135;618946106515 -51 1139;2039001\
    928209 -50 1140;-1163603797 -49 1141;1733426738891 -49 1178;2038231144129 -50 1181;33025119042\
    989 -51 1182;-12646167979445 -51 1179;6970773666381 -51 1180;1628397673183 -48 1183;1789897695\
    1031 -51 1185;12287176830523 -50 1184;-1969073953803 -50 1186;-2057711200203 -50 1197;15866555\
    0171 -49 1200;-2252526927801 -51 1201;3003084559739 -51 1202"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (19 : Fin 302) 211 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (19 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (19 : Fin 302)) 4503599627370496 true 211 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-14875297813 -42 1198;-1078450266\
    7 -43 1199;-3202524787955 -50 1203;-21673644859 -50 1205;-946489957587 -49 1204;-366789646383\
    5 -49 1206;10254704608681 -51 1187;-7168926489093 -51 1191;-4856427580191 -50 1192;11842613631\
    509 -51 1188;-2574606839281 -51 1189;-4188219330407 -51 1190;-21804856144969 -51 1193;-2659130\
    406125 -51 1195;-3270493224327 -51 1194;-437006638453 -51 1196;-3635439143161 -49 1207;-315934\
    9669037 -51 1211;-1401949630515 -48 1212;-17168587358311 -51 1213;9037280915835 -51 1208;50152\
    13793211 -51 1209;-17697858985689 -51 1210;8971811728247 -51 1214;1383330713821 -50 1216;-5784\
    816791961 -51 1215;6333776402867 -51 1217"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (19 : Fin 302) 275 27 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (19 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (19 : Fin 302)) 4503599627370496 true 275 27 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "8971811728247 -51 27036851701285376;50152\
    13793211 -51 27036851692900352;-1401949630515 -48 27036851692896768;9037280915835 -51 27036851\
    690803200;-3159349669037 -51 27036851690799616;-3635439143161 -49 27036851686605312;6333776402\
    867 -51 27036851619496448;-5784816791961 -51 27036851485282304;1383330713821 -50 2703685148527\
    8720;-17697858985689 -51 27036851351064576;-17168587358311 -51 27036851351060992;-485642758019\
    1 -50 27036847205023744;-10784502667 -43 27036847204991040;-21804856144969 -51 270368472029265\
    92;-3202524787955 -50 27036847202893888;-7168926489093 -51 27036847198732288;-14875297813 -42 \
    27036847198699584;-2659130406125 -51 27036847196635136;-946489957587 -49 27036847196602432;-43\
    7006638453 -51 27036847194537984;-3667896463835 -49 27036847194505280;-3270493224327 -51 27036\
    847190315008;-21673644859 -50 27036847190310976;11842613631509 -51 27036847188246528;158665550\
    171 -49 27036847188213824;-2574606839281 -51 27036847186149376;-2252526927801 -51 270368471861\
    16672;10254704608681 -51 27036847184052224;-2057711200203 -50 27036847184019520;-418821933040\
    7 -51 27036847049834496;3003084559739 -51 27036847049801792;1628397673183 -48 2703684505541017\
    7;-1969073953803 -50 27036845047021632;12287176830523 -50 27036845042831360;17898976951031 -5\
    1 27036845042827328;-12646167979445 -51 27036845040762880;2038231144129 -50 27036845040730176;\
    6970773666381 -51 27036845038665728;33025119042989 -51 27036845038632968;1733426738891 -49 270\
    36845036535872;-1163603797 -49 27034512823189504;1222915505757 -49 27034512823157248;-22196375\
    57121 -51 27034512818995200;2089139437427 -50 27034512818962944;-15000832176331 -51 2703451281\
    6898048;8306769208067 -50 27034512816865792;618946106515 -51 27034512814800896;-8070739757635 \
    -51 27034512814768640;2039001928209 -50 27034512810606592;-569644982565 -51 27034512810574336;\
    -291036314417 -48 27034512808509440;-5454623350025 -51 27034512808477184;4849848930605 -51 270\
    34512806412288;408264004161 -46 27034512806380032;-13865757233395 -51 27034512804315136;350125\
    256037 -50 27034512804282880;-2406913546605 -51 27034512802217984;-7914025528299 -51 270345128\
    02185280;-7693775697433 -51 27034512800120832;-4449378903371 -51 27034512800088576;-4048270110\
    271 -51 27034506313601024;872643586253 -51 27034506307338240;-7887444753637 -51 27034506307309\
    568;-13609988891957 -51 27034506296852480;-3436580418169 -51 27034506296823808;-3395117785613 \
    -50 27034506294755328;-3684532735021 -50 27034506294726656;-15116333586277 -51 270345062905610\
    24;-3171458293179 -51 27034506290532352;1456246235509 -49 27034506288435200;3313143050435 -51 \
    27034504233254912;-9818043417075 -51 27034504233222656;-6460030233753 -50 27034504229060608;-3\
    741884967621 -51 27034504229028352;614296774347 -47 27034504226963456;11594114774579 -51 27034\
    504226931200;3358022991825 -49 27034504224866304;-9978273437419 -51 27034504224834048;-6299603\
    394023 -51 27034504220672000;-13460374100715 -51 27034504220639744;330478451907 -51 2703450421\
    8546176;-5139046461211 -50 27034504218542592;-3909208739265 -51 27034504216477696;-10825277736\
    939 -51 27034504216445440;-1146738022645 -49 27034504214380544;-11585457730481 -51 27034504214\
    348288;-3189898479305 -50 27034504210186240;106096043405 -49 27034504210153984;-3194857467551 \
    -51 27034375384203776;-4177378742571 -51 27034375375815168;7516696810427 -51 27034375367458816;\
    3798767908005 -50 27034375367426560;-8662396101105 -51 27034375363264512;-3687618928623 -51 2\
    7034375363232256;-5045673008595 -49 27034375361135104;1342964424097 -48 27034373169643520;2969\
    051158289 -51 27034373169614848;21496858593975 -51 27034373163352064;47237002237 -47 270343731\
    63323392;-11293375105095 -51 27034373161254912;14814486664539 -51 27034373161226240;1728484085\
    7969 -51 27034373154963456;6491209257309 -50 27034373154934784;-2620345234679 -51 270343731528\
    66304;-11863364422913 -51 27034373152837632;3504472142431 -51 27034373148672000;3333862784243\
    7 -51 27034373148643328;-5677372539345 -51 27034373144477696;-1016088694439 -49 27034373144449\
    024;294051196773 -50 27034355985580032;-7559447110089 -51 27034355985551360;8543739820837 -51 \
    27034355983450176;5677908590107 -51 27034355972997120;2290220959637 -50 27034355972968448;-996\
    6724983851 -51 27034355968802816;-6656355370351 -50 27034355968774144;-2100631552563 -49 27034\
    355964579840;858842539379 -51 27025922951512064;-3147195482285 -51 27025922951479360;-21128296\
    96195 -51 27025922949414912;955791253955 -51 27025922949382208;2577913972719 -51 2702592294731\
    7760;1908016159273 -50 27025922947285056;4826057919025 -50 27025922945220608;-223750014155 -4\
    8 27025922945187904;1897908578267 -49 27025922943123456;-290191301557 -47 27025922943090752;48\
    52527676057 -51 27025922938929152;-96991446661 -47 27025922938896448;4581221768717 -50 2702592\
    2936832000;20451637711913 -51 27025922936799240;-176342798119 -51 27025922934734848;-212754842\
    8731 -51 27025922934702144;1721804987645 -50 27025922867625984;1369219998163 -51 2702592286759\
    3280;-1328476432945 -50 27025714511380480;8916684225921 -51 27025714511351808;22705233626217 -\
    51 27025714509283328;1696343599077 -51 27025714509254656;9478595790617 -51 27025714507186176;1\
    4357081886069 -50 27025714507157504;-11578721083507 -51 27025714502991872;-1425091385109 -49 2\
    7025714502963200;-9145562945655 -51 27025714500894720;3326320440371 -51 27025714500866048;-109\
    92276408429 -51 27025714498797568;-4889212031163 -51 27025714498768896;-5784254828437 -51 2702\
    5714496700416;32110635921 -50 27025714496671744;-2563717468561 -49 27025714494603264;830155871\
    2793 -51 27025714494574592;-1568207809711 -48 27025714490408960;-13931045898375 -51 2702571449\
    0380288;-3974074087757 -51 27025712766521344;-10604536378675 -49 27025712766517312;-3708639321\
    2173 -51 27025712764420608;-27943100094719 -51 27025712764420160;-13077341315813 -51 270257127\
    62327040;1140648009137 -51 27025712762323008;1139776722483 -50 27025712758132736;993766834788\
    9 -51 27025712758128704;-24123595814141 -51 27025712691023872;-20334679097845 -50 270257126910\
    19840;40679301164937 -51 27025712563094016;40204143159241 -51 27025712563093568;1398159930197\
    5 -51 27025712556806144;-3963269926445 -49 27025712556802112;15654608378371 -51 27025712489697\
    280;-8304874115329 -51 27025712489693248;14877813050489 -51 27025645926121472;6562484522453 -5\
    1 27025645926088768;432087716327 -49 27025645924024320;-276230692999 -50 27025645923991616;369\
    2874758241 -50 27025645921927168;779097310699 -49 27025645921894464;2858718128233 -51 27025645\
    917732864;2414939754041 -51 27025645917700160;6026181262093 -50 27025645913538560;370462015821\
    9 -51 27025645913505856;2447516839559 -49 27025645911441408;-10266380649997 -51 27025645911408\
    704;-215649007283 -45 27025645909344256;-10645805791849 -51 27025645909311552;1416253978693 -5\
    0 27025645775126528;3963627803811 -51 27025645775093824;575718731521 -49 27025641496936448;227\
    0144874199 -51 27025641496907776;-6893292291753 -51 27025641494839296;1799694496217 -51 270256\
    41494810624;-2793841231419 -49 27025641492742144;-13659954856235 -51 27025641492713472;-459281\
    6220657 -51 27025641488547840;8079317601259 -51 27025641488519168;286312907039 -48 27025641484\
    353536;-8596439535985 -51 27025641484324864;167910388081 -46 27025641482256384;813953404085 -4\
    8 27025641482227712;4189396114295 -50 27025641478062080;-10702772330417 -51 27025641478029824;\
    506680295795 -48 27025641475964928;-1581126607585 -49 27025641475936256;7071101292883 -51 2702\
    5354136748096;-8388027940549 -51 27025354130460672;4730811172321 -51 27025354130456640;-539635\
    6782965 -51 27025354128359488;22944403989083 -50 27025353994141760;22847177867247 -51 27025353\
    725710336;15811811281019 -51 27025353725706304;-21857227556857 -51 27023655139573760;-31841445\
    77715 -49 27023655139541504;23003005980263 -49 27023655135379456;21912151223959 -49 2702365513\
    5347200;-1198447078527 -48 27023655131185152;-4322944960255 -51 27023655131152896;-89951718966\
    67 -50 27023655126990848;1468603535033 -51 27023655126958592;-5490238820711 -50 27023655124893\
    696;-2108286762323 -51 27023655124861440;-415208193869 -46 27023655122796544;-15574071373003 -\
    50 27023655122764288;22823089277 -51 27023652924952576;-4226022173089 -50 27023652912398336;-2\
    3259376233715 -51 27023652912369664;-15308762092427 -51 27023652910301184;6533379989345 -51 27\
    023652910272512;-13322679476417 -51 27023652906078208;-27193959126135 -50 27023234501185536;-2\
    346488369277 -47 27023234501181952;-22576306132847 -51 27023234496991232;9431902280981 -51 270\
    23234496987648;-470772710299 -51 27023234494894080;-5492575087513 -50 27023234494890496;-13801\
    30964919 -47 27023234492796928;-10021418430813 -50 27023234492793344;10202783682051 -51 270232\
    34425688064;-5098978818777 -50 27023234425684480;406446294369 -46 27023234358579200;2426800800\
    8507 -51 27023234358575616;-3209158911553 -51 27023234224361472;-2726929059347 -49 27023234224\
    357888;62028748165869 -51 27023103169167360;-542834363349 -46 27023103164973056;4194037044722\
    9 -51 27023103160778752;4423897780053 -50 27023103158681600;7464290290639 -50 2702310315658444\
    8;-5063044040119 -50 27023103154487296;13818532533417 -51 27023103150292992;18718982386701 -5\
    1 22518472745419776;-4272602123761 -50 22518472745419328;-3053004715045 -50 22518472745419272;\
    -17635224347461 -51 22518472745419265;574406858303 -50 22518472737038336;931044188141 -47 2251\
    8472737034304;10353394513877 -51 22518472737034248;303432128465 -45 22518472737034241;-1045759\
    0301151 -51 22518472737031168;-18119930810931 -51 22518472737030720;-501039003033 -49 22518472\
    737030664;522022341905 -50 22518472737030657;31358583953371 -51 22518472734941184;-50895650716\
    09 -51 22518472734937152;5416159242839 -50 22518472734937096;12963471349 -47 22518472734937089;\
    1613736381129 -48 22518472734934016;23352822802341 -51 22518472734933568;12039981212535 -51 2\
    2518472734933512;9300829277213 -51 22518472734933505;5005376510641 -49 22518472730739712;32899\
    839825323 -51 22518472730739264;3038540783197 -49 22518472730739208;-15825233949 -49 225184727\
    30739201"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 19 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ)
    orbit (19 : Fin 302) 19 283 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block344.matrixQ orbit (19 : Fin 302)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (19 : Fin 302) 19 64 219 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (19 : Fin
      302) 83 64 155 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (19 : Fin
      302) 147 64 91 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (19 : Fin
      302) 211 64 27 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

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

end EN.Certificate.ReplayResidualRows.BlockSource344UpperRows019Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource344UpperRows020Count001



open ReplayOrbitCoefficients.Generated.UpperBlock344

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock344.termSlice 20 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "184798217156591 -52 1218;22575775\
    577293 -50 1224;247792734775451 -51 1225;-2056212406331 -50 1226;37012906448657 -51 1227;13042\
    413089753 -49 1219;40949242627559 -49 1220;6104071554297 -50 1221;9704028041161 -50 1222;26858\
    7638396131 -51 1223;48117868060349 -51 1228;25542890649997 -48 1229;-44365731028075 -51 1243;-\
    912925070927 -47 1247;-2047521140035 -51 1248;-4513979909989 -51 1249;-12151983967533 -51 1244;\
    -36174374167475 -51 1245;-38794005046521 -51 1246;16560304682091 -50 1250;-4995828322595 -51 \
    1289;17490493259893 -50 1290;14302396169901 -51 1295;83798893545021 -51 1296;-4620814682071 -4\
    9 1297;-4499753422895 -50 1298;-11653620658127 -51 1291;5988052558007 -49 1292;5644740837105 -\
    49 1293;36083776852989 -51 1294;-5495993060263 -49 1299;31707557359947 -50 1300;4111251582823\
    3 -51 1301;-12627057765685 -50 1310;-1102655271579 -46 1313;-50429592289321 -51 1314;-36204810\
    630809 -51 1315;-39188359548931 -51 1311;-29756301457319 -51 1312;-66086308055229 -51 1316;-21\
    881587643167 -50 1317;373963906857 -49 1302;-7808806268969 -50 1306;15599277153921 -51 1307;10\
    02598848499 -50 1303;-22416019977399 -51 1304;-13668145472579 -50 1305;-173197997619 -44 1308;\
    -1321879556859 -50 1309;7586872674597 -50 1318;24927409429227 -51 1322;-7029210924785 -49 1323;\
    -11930405897043 -51 1324;9049023541789 -51 1319;15816858592447 -51 1320;11652796033247 -50 13\
    21;957490421093 -47 1325;-11353530231767 -51 1326;2381803523553 -49 1251;-12844702174451 -51 1\
    252;-27441512303031 -51 1257;-10949096429909 -48 1258;-10227821466061 -50 1259;2829168684843 -\
    49 1260"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (20 : Fin 302) 20 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (20 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (20 : Fin 302)) 4503599627370496 true 20 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "1106425464317 -48 1253;-239714451\
    58581 -51 1254;-6106382870473 -51 1255;-3458414279589 -48 1256;-14624967330981 -50 1261;342058\
    96119055 -51 1262;-7088945186225 -49 1263;7456911283303 -51 1272;5143510101731 -49 1275;506320\
    3191189 -50 1276;-12947633310505 -51 1277;51244354607705 -51 1273;8566555446227 -51 1274;19661\
    852621645 -50 1278;-28661167292699 -51 1279;-11279151591339 -51 1264;-112960160436411 -51 1268;\
    -25607481929961 -49 1269;-108695290818989 -51 1265;694681058265 -50 1266;-6879794989459 -47 1\
    267;-82671810123135 -51 1270;-58857945422451 -51 1271;4979448740715 -51 1280;4254840640115 -5\
    0 1284;2602456280185 -48 1285;-2189802377361 -51 1286;46144995279 -48 1281;7461191164963 -51 1\
    282;136790469079 -50 1283;-21906194694717 -51 1287;2686565586417 -50 1288;18205859897903 -51 1\
    327;-4493284161311 -50 1330;-1026002194165 -51 1331;-15379699358579 -51 1328;-14947629607147 -\
    51 1329;-1926916104145 -48 1332;-14368663850535 -51 1334;-12974445153617 -51 1333;173647253751\
    3 -51 1344;-5358634329875 -51 1347;13987177304603 -51 1348;750679994323 -47 1349;314184800447 \
    -46 1345;27424329027357 -51 1346;-1775540997997 -47 1350;9173598038995 -51 1352;1101446684253\
    9 -50 1351;7556033059019 -50 1335;-4913418472869 -51 1339;15256575646497 -50 1340;383625413462\
    25 -51 1336;-5395519854233 -50 1337;-10976370680791 -50 1338;-51562816219 -46 1341;19574698304\
    99 -51 1343;-17006456568717 -51 1342;377195002355 -48 1353;-6109207653803 -51 1357;-9992325986\
    871 -51 1358;-1936594371693 -50 1359;-7952240026275 -51 1354;-26114726343401 -51 1355"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (20 : Fin 302) 84 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (20 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (20 : Fin 302)) 4503599627370496 true 84 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-3177431703439 -51 1356;129050675\
    93459 -51 1360;1081020848517 -47 1362;-3678200833781 -49 1361;13692063557069 -50 1363;-4390132\
    97963 -47 1364;15999144067575 -51 1369;641185994441 -46 1370;28797596923081 -51 1371;-43015373\
    10825 -50 1372;-27236911432711 -51 1365;-2909059686081 -49 1366;7552130919643 -49 1367;2591945\
    499651 -48 1368;-5378093378281 -49 1373;-53829814029361 -51 1374;9474921711943 -51 1375;-61794\
    26874645 -51 1384;2633544633477 -50 1387;-14342087547217 -51 1388;-36748168915259 -51 1389;-26\
    749422807811 -51 1385;1043521904647 -51 1386;-2268646300975 -48 1390;-27743394737243 -51 1391;\
    27937829429699 -51 1376;24864295508631 -51 1380;-4920383889105 -49 1381;34053900636859 -51 137\
    7;-285629031293 -48 1378;29264105827779 -50 1379;23317034114865 -50 1382;-24400073515549 -51 1\
    383;16779922046393 -51 1392;-12600505921643 -49 1396;-9263673349173 -50 1397;11652317161599 -5\
    1 1398;8423097932937 -51 1393;2905606950949 -49 1394;8531253364501 -51 1395;-3129951792379 -5\
    1 1399;10722691326439 -50 1400;67532617433501 -51 1437;-4149773804963 -49 1440;-1599612582347 \
    -45 1441;-17038511233159 -50 1438;-67628582692197 -51 1439;-19286020448363 -49 1442;-754902703\
    62829 -51 1443;-136052928819961 -50 1444;-3764581130335 -50 1454;12033715185471 -50 1457;45170\
    12867529 -50 1458;1014304686255 -48 1459;1622492813413 -48 1455;4059259166831 -50 1456;3461042\
    1518383 -51 1460;39776462086593 -50 1461;20230842886717 -50 1462;-7289859818825 -50 1445;-3377\
    7008506943 -51 1449;-9470779729719 -49 1450;-33626858904863 -51 1446;216077047977 -50 1447"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (20 : Fin 302) 148 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (20 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (20 : Fin 302)) 4503599627370496 true 148 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "19926147884807 -51 1448;-35344144\
    972865 -50 1451;-14649536709305 -51 1452;-8098290806427 -48 1453;2085228735523 -49 1463;-64172\
    484935 -51 1467;19215671247041 -51 1468;37861986099 -42 1469;-6739130999283 -49 1464;-85076390\
    27443 -51 1465;2178401468089 -50 1466;17581954404339 -51 1470;7530252087285 -51 1471;148947212\
    08589 -51 1472;64546174320347 -51 1401;147360886260275 -51 1404;10577134980381 -51 1405;892156\
    04521469 -51 1402;-15274431580879 -51 1403;42922251240097 -50 1406;52255206720819 -50 1407;341\
    21430840133 -49 1408;12573290646749 -51 1418;-151169451911 -47 1421;-324901437337 -47 1422;458\
    3200637823 -51 1423;36346188618197 -51 1419;-3109865187707 -50 1420;67007615724157 -51 1424;72\
    90262232955 -51 1425;32439508131 -47 1426;-30655578401735 -51 1409;9850338511799 -51 1413;3143\
    4824253389 -51 1414;-8356851257437 -48 1410;8065403923963 -50 1411;-27248174193319 -50 1412;-9\
    9676139931411 -51 1415;-36762033306415 -51 1416;61398794420801 -51 1417;15079911694619 -51 142\
    7;15434059232829 -51 1431;2977961603009 -51 1432;-3544460325781 -51 1433;-5498555667305 -51 14\
    28;5801259700971 -50 1429;-2894996533635 -51 1430;3228543889501 -51 1434;10915364018245 -51 14\
    35;8506020553359 -50 1436;-471839946479 -45 1473;11458199231 -41 1476;63383880678293 -51 1477;\
    5859625536755 -51 1474;3124903285159 -50 1475;17896879160093 -51 1478;29034189358115 -51 1480;\
    -3994300341769 -49 1479;1433521301427 -50 1481;-5791967519715 -50 1492;1074674720493 -47 1495;\
    17495281337699 -51 1496;2638083041171 -51 1497;-34257530586979 -51 1493"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (20 : Fin 302) 212 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (20 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (20 : Fin 302)) 4503599627370496 true 212 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-323836113135 -51 1494;-664709692\
    3877 -50 1498;-3406362939897 -48 1500;-8131898064245 -51 1499;-17095434025115 -50 1501;6701663\
    766845 -51 1482;4487780499297 -49 1486;-1181030796185 -51 1487;11636548955071 -50 1483;-472321\
    9304243 -50 1484;-5520136609323 -51 1485;-1323404956511 -50 1488;-7041775779453 -51 1490;-2768\
    4977575911 -51 1489;21201619303263 -51 1491;-1925852927187 -51 1502;-1092831341707 -48 1506;48\
    77660873249 -50 1507;-11055520403437 -50 1508;-5726998946635 -49 1503;6238983149031 -50 1504;-\
    6115436465775 -50 1505;-28639490425233 -51 1509;-4191225927013 -50 1511;-2176949838927 -50 151\
    0;928441825059 -50 1512"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (20 : Fin 302) 276 26 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (20 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (20 : Fin 302)) 4503599627370496 true 276 26 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-28639490425233 -51 46005455;487766087324\
    9 -50 46005453;-1092831341707 -48 46005451;6238983149031 -50 46005449;-5726998946635 -49 46005\
    448;-1925852927187 -51 46005446;928441825059 -50 46005382;-4191225927013 -50 46005350;-2176949\
    838927 -50 46005318;-11055520403437 -50 46005286;-6115436465775 -50 46005254;-6647096923877 -5\
    0 46004431;17495281337699 -51 46004429;1074674720493 -47 46004427;-323836113135 -51 46004425;-\
    34257530586979 -51 46004424;-5791967519715 -50 46004422;-17095434025115 -50 46004358;-34063629\
    39897 -48 46004326;-8131898064245 -51 46004294;2638083041171 -51 46004262;-1181030796185 -51 4\
    6003279;-1323404956511 -50 46003277;4487780499297 -49 46003275;-7041775779453 -51 46003273;212\
    01619303263 -51 46003272;-27684977575911 -51 46003270;11636548955071 -50 46003268;-47232193042\
    43 -50 46003267;6701663766845 -51 46003266;-5520136609323 -51 46003202;63383880678293 -51 4600\
    2255;17896879160093 -51 46002253;11458199231 -41 46002251;29034189358115 -51 46002249;14335213\
    01427 -50 46002248;-3994300341769 -49 46002246;5859625536755 -51 46002244;3124903285159 -50 46\
    002243;-471839946479 -45 46002242;17581954404339 -51 46001199;19215671247041 -51 46001197;-641\
    72484935 -51 46001195;14894721208589 -51 46001193;7530252087285 -51 46001192;37861986099 -42 4\
    6001190;-8507639027443 -51 46001188;-6739130999283 -49 46001187;2085228735523 -49 46001185;217\
    8401468089 -50 46001153;34610421518383 -51 46000175;4517012867529 -50 46000173;12033715185471 \
    -50 46000171;20230842886717 -50 46000169;39776462086593 -50 46000168;1014304686255 -48 4600016\
    6;4059259166831 -50 46000164;1622492813413 -48 46000163;-3764581130335 -50 46000161;-353441449\
    72865 -50 45935663;-9470779729719 -49 45935661;-33777008506943 -51 45935659;-8098290806427 -4\
    8 45935657;-14649536709305 -51 45935656;216077047977 -50 45935652;-33626858904863 -51 45935651;\
    -7289859818825 -50 45935649;19926147884807 -51 45935617;-19286020448363 -49 45934639;-1599612\
    582347 -45 45934637;-4149773804963 -49 45934635;-136052928819961 -50 45934633;-75490270362829 \
    -51 45934632;-67628582692197 -51 45934628;-17038511233159 -50 45934627;67532617433501 -51 4593\
    4625;2977961603009 -51 45610063;3228543889501 -51 45610061;15434059232829 -51 45610059;8506020\
    553359 -50 45610056;-3544460325781 -51 45610055;10915364018245 -51 45610054;-5498555667305 -5\
    1 45610052;5801259700971 -50 45610051;15079911694619 -51 45610050;-2894996533635 -51 45609986;\
    -324901437337 -47 45609039;67007615724157 -51 45609037;-151169451911 -47 45609035;32439508131 \
    -47 45609032;4583200637823 -51 45609031;7290262232955 -51 45609030;36346188618197 -51 45609028;\
    -3109865187707 -50 45609027;12573290646749 -51 45609026;12905067593459 -51 45607983;-99923259\
    86871 -51 45607981;-6109207653803 -51 45607979;1081020848517 -47 45607976;-3678200833781 -49 4\
    5607975;-1936594371693 -50 45607974;-26114726343401 -51 45607972;-7952240026275 -51 45607971;3\
    77195002355 -48 45607969;-3177431703439 -51 45607937;-1775540997997 -47 45606959;1398717730460\
    3 -51 45606957;-5358634329875 -51 45606955;9173598038995 -51 45606952;11014466842539 -50 45606\
    951;750679994323 -47 45606950;27424329027357 -51 45606948;314184800447 -46 45606947;1736472537\
    513 -51 45606945;-9263673349173 -50 45544527;-3129951792379 -51 45544525;-12600505921643 -49 4\
    5544523;10722691326439 -50 45544520;11652317161599 -51 45544519;8423097932937 -51 45544516;290\
    5606950949 -49 45544515;16779922046393 -51 45544514;8531253364501 -51 45544450;-1434208754721\
    7 -51 45543503;-2268646300975 -48 45543501;2633544633477 -50 45543499;-27743394737243 -51 4554\
    3496;-36748168915259 -51 45543495;-26749422807811 -51 45543492;1043521904647 -51 45543491;-617\
    9426874645 -51 45543490;-51562816219 -46 45542447;15256575646497 -50 45542445;-4913418472869 -\
    51 45542443;1957469830499 -51 45542440;-17006456568717 -51 45542439;-5395519854233 -50 4554243\
    6;38362541346225 -51 45542435;7556033059019 -50 45542433;-10976370680791 -50 45542401;-1926916\
    104145 -48 45541423;-1026002194165 -51 45541421;-4493284161311 -50 45541419;-14368663850535 -5\
    1 45541416;-12974445153617 -51 45541415;-14947629607147 -51 45541412;-15379699358579 -51 45541\
    411;18205859897903 -51 45541409;31434824253389 -51 45478991;-99676139931411 -51 45478989;98503\
    38511799 -51 45478987;61398794420801 -51 45478984;-36762033306415 -51 45478982;-8356851257437 \
    -48 45478980;8065403923963 -50 45478979;-30655578401735 -51 45478978;-27248174193319 -50 45478\
    914;10577134980381 -51 45477967;42922251240097 -50 45477965;147360886260275 -51 45477963;34121\
    430840133 -49 45477960;52255206720819 -50 45477958;89215604521469 -51 45477956;-1527443158087\
    9 -51 45477955;64546174320347 -51 45477954;957490421093 -47 45472783;-11353530231767 -51 45472\
    779;-7029210924785 -49 45472778;24927409429227 -51 45472776;-11930405897043 -51 45472774;15816\
    858592447 -51 45472773;9049023541789 -51 45472770;11652796033247 -50 45472769;7586872674597 -5\
    0 45472768;-66086308055229 -51 45470733;-21881587643167 -50 45470731;-5011618359165 -47 454707\
    25;-1102655271579 -46 45470724;-18848292544935 -49 45470722;-12627057765685 -50 45470720;-4920\
    383889105 -49 45413455;23317034114865 -50 45413453;24864295508631 -51 45413451;-2440007351554\
    9 -51 45413448;34053900636859 -51 45413444;-285629031293 -48 45413443;27937829429699 -51 45413\
    442;29264105827779 -50 45413378;-4301537310825 -50 45412431;-53829814029361 -51 45412429;64118\
    5994441 -46 45412427;9474921711943 -51 45412424;-2909059686081 -49 45412420;2591945499651 -48 \
    45412419;-439013297963 -47 45412418;-173197997619 -44 45407247;-1321879556859 -50 45407243;155\
    99277153921 -51 45407242;-7808806268969 -50 45407240;-22416019977399 -51 45407237;100259884849\
    9 -50 45407234;-13668145472579 -50 45407233;373963906857 -49 45407232;31707557359947 -50 45405\
    199;41112515828233 -51 45405195;-4499753422895 -50 45405194;83798893545021 -51 45405192;360837\
    76852989 -51 45405189;5988052558007 -49 45405186;17490493259893 -50 45405184;-21906194694717 -\
    51 45345807;2686565586417 -50 45345803;2602456280185 -48 45345802;4254840640115 -50 45345799;-\
    2189802377361 -51 45345798;7461191164963 -51 45345797;46144995279 -48 45345795;136790469079 -5\
    0 45345793;4979448740715 -51 45345792;19661852621645 -50 45343757;-28661167292699 -51 45343755;\
    5063203191189 -50 45343754;7626407096419 -51 45343750;8566555446227 -51 45343749;512443546077\
    05 -51 45343747;7456911283303 -51 45343744;-28639490425233 -51 45083695;4877660873249 -50 4508\
    3693;-1092831341707 -48 45083691;928441825059 -50 45083689;-4191225927013 -50 45083688;-217694\
    9838927 -50 45083687;-11055520403437 -50 45083686;6238983149031 -50 45083684;-5726998946635 -4\
    9 45083683;-1925852927187 -51 45083681;-6115436465775 -50 45083649;-6647096923877 -50 45082671;\
    17495281337699 -51 45082669;1074674720493 -47 45082667;-17095434025115 -50 45082665;-34063629\
    39897 -48 45082664;-8131898064245 -51 45082663;2638083041171 -51 45082662;-323836113135 -51 45\
    082660;-34257530586979 -51 45082659;-5791967519715 -50 45082657;-1181030796185 -51 44954703;-1\
    323404956511 -50 44954701;4487780499297 -49 44954699;-7041775779453 -51 44954697;2120161930326\
    3 -51 44954696;-27684977575911 -51 44954694;11636548955071 -50 44954692;-4723219304243 -50 449\
    54691;6701663766845 -51 44954690;-5520136609323 -51 44954626;63383880678293 -51 44953679;17896\
    879160093 -51 44953677;11458199231 -41 44953675;29034189358115 -51 44953673;1433521301427 -50 \
    44953672;-3994300341769 -49 44953670;5859625536755 -51 44953668;3124903285159 -50 44953667;-47\
    1839946479 -45 44953666;17581954404339 -51 44948495;14894721208589 -51 44948493;7530252087285 \
    -51 44948491;19215671247041 -51 44948489;-64172484935 -51 44948488;37861986099 -42 44948486;-8\
    507639027443 -51 44948484;-6739130999283 -49 44948482;2178401468089 -50 44948481;208522873552\
    3 -49 44948480;34610421518383 -51 44946447;20230842886717 -50 44946445;39776462086593 -50 4494\
    6443;4517012867529 -50 44946441;12033715185471 -50 44946440;1014304686255 -48 44946438;4059259\
    166831 -50 44946436;1622492813413 -48 44946434;-3764581130335 -50 44946432;-8098290806427 -48 \
    44874767;-35344144972865 -50 44874765;-14649536709305 -51 44874763;-33777008506943 -51 4487476\
    1;-9470779729719 -49 44874760;216077047977 -50 44874755;19926147884807 -51 44874754;-336268589\
    04863 -51 44874753;-7289859818825 -50 44874752;-136052928819961 -50 44866607;-4149773804963 -4\
    9 44866605;-1599612582347 -45 44866603;-19286020448363 -49 44866601;-75490270362829 -51 448666\
    00;-67628582692197 -51 44866594;67532617433501 -51 44866593;-17038511233159 -50 44866561;-2560\
    7481929961 -49 43251757;-82671810123135 -51 43251754;-58857945422451 -51 43251751;-11296016043\
    6411 -51 43251750;-108695290818989 -51 43251749;694681058265 -50 43251748;-6879794989459 -47 4\
    3251746;-11279151591339 -51 43251745;16560304682091 -50 43248655;-2047521140035 -51 43248650;-\
    912925070927 -47 43248647;-4513979909989 -51 43248646;-36174374167475 -51 43248645;-1215198396\
    7533 -51 43248643;-38794005046521 -51 43248641;-44365731028075 -51 43248640;2829168684843 -49 \
    43247661;34205896119055 -51 43247658;-7088945186225 -49 43247655;-10949096429909 -48 43247654;\
    -23971445158581 -51 43247653;-3458414279589 -48 43247652;-12844702174451 -51 43247649;25542890\
    649997 -48 43119629;37012906448657 -51 43119626;247792734775451 -51 43119622;9704028041161 -5\
    0 43119621;40949242627559 -49 43119620;268587638396131 -51 43119618;184798217156591 -52 431196\
    16;8506020553359 -50 40630319;2977961603009 -51 40630316;-3544460325781 -51 40630315;322854388\
    9501 -51 40630313;10915364018245 -51 40630311;15434059232829 -51 40630310;-5498555667305 -51 4\
    0630308;5801259700971 -50 40630307;-2894996533635 -51 40630306;15079911694619 -51 40630305;129\
    05067593459 -51 40627215;1081020848517 -47 40627212;-3678200833781 -49 40627211;-999232598687\
    1 -51 40627209;-6109207653803 -51 40627207;-1936594371693 -50 40627206;-26114726343401 -51 406\
    27204;-7952240026275 -51 40627203;-3177431703439 -51 40627201;377195002355 -48 40627200;324395\
    08131 -47 40626223;-324901437337 -47 40626220;4583200637823 -51 40626219;67007615724157 -51 40\
    626217;7290262232955 -51 40626215;-151169451911 -47 40626214;36346188618197 -51 40626212;-3109\
    865187707 -50 40626211;12573290646749 -51 40626209;-19235057928957 -51 40625164;1101446684253\
    9 -50 40625163;13987177304603 -51 40625161;6652245579293 -51 40625158;27424329027357 -51 40625\
    156;314184800447 -46 40625155;1736472537513 -51 40625152;10722691326439 -50 40499247;-68750295\
    36747 -51 40499243;-3129951792379 -51 40499241;-12600505921643 -49 40499238;8423097932937 -51 \
    40499236;20153681168297 -51 40499234;16779922046393 -51 40499233;1957469830499 -51 40498191;-1\
    8656466687725 -51 40498187;15256575646497 -50 40498185;-4913418472869 -51 40498182;-5395519854\
    233 -50 40498180;16409799984643 -51 40498178;7556033059019 -50 40498176;-27743394737243 -51 40\
    491055;-36748168915259 -51 40491052;-14342087547217 -51 40491051;-2268646300975 -48 40491049;2\
    633544633477 -50 40491046;-26749422807811 -51 40491044;1043521904647 -51 40491042;-61794268746\
    45 -51 40491041;-14368663850535 -51 40489999;-12974445153617 -51 40489996;-1926916104145 -48 4\
    0489995;-1026002194165 -51 40489993;-4493284161311 -50 40489990;-14947629607147 -51 40489988;-\
    15379699358579 -51 40489986;18205859897903 -51 40489984;61398794420801 -51 7272524;31434824253\
    389 -51 7272523;-99676139931411 -51 7272521;-36762033306415 -51 7272520;9850338511799 -51 7272\
    519;-8356851257437 -48 7272516;-27248174193319 -50 7272515;-30655578401735 -51 7272514;8065403\
    923963 -50 7272482;957490421093 -47 7265292;-11353530231767 -51 7265291;-7029210924785 -49 726\
    5289;24927409429227 -51 7265288;-11930405897043 -51 7265287;15816858592447 -51 7265284;1165279\
    6033247 -50 7265282;9049023541789 -51 7265281;7586872674597 -50 7265280;34121430840133 -49 726\
    4332;10577134980381 -51 7264331;42922251240097 -50 7264329;52255206720819 -50 7264328;14736088\
    6260275 -51 7264327;89215604521469 -51 7264324;64546174320347 -51 7264322;-15274431580879 -51 \
    7264290;-109849483341563 -51 7261195;-50429592289321 -51 7261193;-71489779321337 -51 7261191;-\
    29756301457319 -51 7261188;-39188359548931 -51 7261185;-12627057765685 -50 7261184;-2190619469\
    4717 -51 7074828;2686565586417 -50 7074827;2602456280185 -48 7074825;-2189802377361 -51 707482\
    3;4254840640115 -50 7074822;7461191164963 -51 7074820;46144995279 -48 7074819;136790469079 -5\
    0 7074818;4979448740715 -51 7074816;19661852621645 -50 7070732;-28661167292699 -51 7070731;506\
    3203191189 -50 7070729;-12947633310505 -51 7070727;5143510101731 -49 7070726;8566555446227 -5\
    1 7070724;51244354607705 -51 7070723;7456911283303 -51 7070720;23317034114865 -50 7009356;2486\
    4295508631 -51 7009355;-24400073515549 -51 7009353;-4920383889105 -49 7009351;29264105827779 -\
    50 7009348;34053900636859 -51 7009347;27937829429699 -51 7009346;-285629031293 -48 7009282;-13\
    21879556859 -50 7007244;-173197997619 -44 7007243;15599277153921 -51 7007241;-7808806268969 -5\
    0 7007239;-22416019977399 -51 7007236;-13668145472579 -50 7007235;1002598848499 -50 7007233;37\
    3963906857 -49 7007232;-53829814029361 -51 6992972;641185994441 -46 6992971;9474921711943 -51 \
    6992969;-4301537310825 -50 6992967;-2909059686081 -49 6992963;-439013297963 -47 6992962;259194\
    5499651 -48 6992898;-4499753422895 -50 6990892;83798893545021 -51 6990891;41112515828233 -51 6\
    990889;31707557359947 -50 6990887;36083776852989 -51 6990883;17490493259893 -50 6990881;598805\
    2558007 -49 6990849;-25607481929961 -49 3012651;-70764877772793 -50 3012648;-112960160436411 -\
    51 3012646;-218772010650333 -51 3012643;694681058265 -50 3012642;-11279151591339 -51 3012641;1\
    6560304682091 -50 3011595;-820187631253 -48 3011592;-912925070927 -47 3011590;-18742094803499 \
    -49 3011587;-12151983967533 -51 3011586;-44365731028075 -51 3011584;2829168684843 -49 2996267;\
    -7088945186225 -49 2996265;34205896119055 -51 2996264;-10949096429909 -48 2996262;-23971445158\
    581 -51 2996259;-3458414279589 -48 2996258;-12844702174451 -51 2996257;25542890649997 -48 2487\
    307;37012906448657 -51 2487304;247792734775451 -51 2487302;268587638396131 -51 2487300;9704028\
    041161 -50 2487299;40949242627559 -49 2487298;184798217156591 -52 2487296;48117868060349 -51 2\
    7023103169167360;-14624967330981 -50 27023103169135104;-5495993060263 -49 27023103169134656;-5\
    378093378281 -49 27023103169134600;-2056212406331 -50 27023103164973056;-10227821466061 -50 27\
    023103164940800;-4620814682071 -49 27023103164940352;28797596923081 -51 27023103164940296;2257\
    5775577293 -50 27023103160778752;-27441512303031 -51 27023103160746496;14302396169901 -51 2702\
    3103160746048;15999144067575 -51 27023103160745992;6104071554297 -50 27023103156584448;-610638\
    2870473 -51 27023103156552192;5644740837105 -49 27023103156551744;7552130919643 -49 2702310315\
    6551688;13042413089753 -49 27023103154487296;1106425464317 -48 27023103154455040;-116536206581\
    27 -51 27023103154454592;-27236911432711 -51 27023103154454536;2381803523553 -49 2702310315026\
    0736;-4995828322595 -51 27023103150260288;13692063557069 -50 27023103150260232"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 20 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ)
    orbit (20 : Fin 302) 20 282 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block344.matrixQ orbit (20 : Fin 302)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (20 : Fin 302) 20 64 218 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (20 : Fin
      302) 84 64 154 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (20 : Fin
      302) 148 64 90 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (20 : Fin
      302) 212 64 26 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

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

end EN.Certificate.ReplayResidualRows.BlockSource344UpperRows020Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource344UpperRows021Count001



open ReplayOrbitCoefficients.Generated.UpperBlock344

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock344.termSlice 21 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "21842390050843 -51 2973;194259007\
    5993 -46 2974;-2249385004959 -50 2975;-425697132183 -46 2976;44166190236503 -51 4692;574269863\
    76683 -51 4693;6069718368765 -50 4694;26930850450927 -51 4695;70096682425671 -51 4696;57801987\
    57459 -49 2977;51441501394783 -51 2978;-20658973943493 -51 2992;-9987614974141 -51 2996;-10829\
    821578051 -50 2997;478304743855 -49 2998;-20938677271401 -51 2993;-389362987789 -46 2994;-5008\
    826554463 -50 2995;-106080669293 -47 2999;-8757933332735 -51 3038;235168220473 -48 3039;489486\
    5437051 -49 3044;33286973077717 -51 3045;-1521620003987 -50 3046;201319932391 -51 3047;-495853\
    6167567 -50 3040;-6038008526341 -50 3041;534888913459 -49 3042;-2507858776333 -49 3043;3195805\
    393335 -51 3048;16064386770541 -51 3049;-8763484437203 -50 3050;-3730359384229 -49 3059;767151\
    754377 -51 3062;-33143113806107 -51 3063;-3206311118855 -50 3064;34672043849251 -51 3060;-1040\
    6952234423 -51 3061;-5253765465123 -50 3065;-590469463045 -47 3066;-3811763027175 -50 3051;-22\
    44562325685 -50 3055;-11893037985437 -51 3056;2114499114641 -50 3052;1147035176783 -51 3053;-1\
    3736223856051 -51 3054;1714573692287 -51 3057;3578022574559 -50 3058;94285213735 -50 3067;1620\
    7785569017 -51 3071;-13789472981205 -51 3072;-4420705791815 -51 3073;-2328173948781 -50 3068;2\
    2471361959869 -51 3069;-28492423985 -50 3070;4605836653317 -51 3074;-6225004364779 -50 3075;11\
    80946614217 -48 3000;-23344273120999 -51 3001;10845912004301 -51 3006;-275484011173 -45 3007;2\
    78596361749 -47 3008;-9238393390943 -49 3009;-2371821354811 -51 3002"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (21 : Fin 302) 21 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (21 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (21 : Fin 302)) 4503599627370496 true 21 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "1472176644579 -47 3003;2603376246\
    109 -51 3004;3951252586927 -49 3005;-14495297884369 -50 3010;2083556429289 -49 3011;1047738200\
    081 -49 3012;-13067303040831 -51 3021;106657900677 -48 3024;-2701070807615 -50 3025;2929007174\
    401 -51 3026;6107156526919 -49 3022;-1016028045147 -48 3023;22787912883935 -51 3027;-734175315\
    307 -51 3028;2633716786183 -49 3013;975492699275 -48 3017;-18580868443981 -50 3018;-1245642160\
    2799 -50 3014;-765789381139 -47 3015;-12103654221187 -50 3016;-3435562861183 -51 3019;27249610\
    77467 -49 3020;46435162529 -50 3029;-4200719063759 -50 3033;9103853573679 -51 3034;-1478141203\
    1393 -51 3035;-12037562708225 -51 3030;10852836771213 -51 3031;-813842901819 -49 3032;-2077600\
    055949 -50 3036;7126312991003 -51 3037;-9415153610147 -51 3076;-413993277097 -47 3079;-1075348\
    5769477 -51 3080;6157889012271 -51 3077;-1833826482017 -49 3078;459530666199 -50 3081;-1097129\
    7411993 -50 3083;-17085152302681 -51 3082;313646928477 -48 3093;6816543747269 -50 3096;-342107\
    3243813 -50 3097;4120886106099 -49 3098;-2066610145945 -50 3094;7218107640855 -50 3095;-172972\
    8439809 -49 3099;873224140911 -48 3101;9927128094773 -50 3100;4540036133041 -50 3084;-34159028\
    50903 -51 3088;5415611277293 -50 3089;573487199299 -51 3085;2431498162535 -51 3086;-3191568073\
    101 -49 3087;447013669625 -48 3090;20948229421185 -51 3092;-6575064712685 -51 3091;11355977634\
    433 -51 3102;474104657249 -50 3106;3795208028697 -51 3107;-674202348899 -49 3108;-245730721344\
    7 -51 3103;-19731105538251 -51 3104;-12506832085163 -51 3105"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (21 : Fin 302) 85 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (21 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (21 : Fin 302)) 4503599627370496 true 85 64 (by decide)
    (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-2910663890669 -50 3109;225079438\
    4899 -49 3111;-12924311962699 -51 3110;3864752441153 -49 3112;-3430772882675 -51 3113;18778457\
    281337 -51 3118;17948997714109 -51 3119;8216411055591 -51 3120;2139100769449 -51 3121;-1115304\
    07715 -49 3114;-2555251435165 -50 3115;1532794589145 -49 3116;29667822113041 -51 3117;-2048736\
    363077 -48 3122;-18010528763851 -51 3123;23234556006233 -50 3124;-13771405408169 -51 3133;3811\
    192781047 -50 3136;6073607075681 -51 3137;-8918012016445 -50 3138;-5915046607995 -51 3134;-448\
    502439881 -48 3135;4723450068027 -51 3139;-7357556664865 -51 3140;-22923077879 -48 3125;-56051\
    23344545 -51 3129;9078624401107 -51 3130;205438017349 -49 3126;-4365614266591 -50 3127;5483983\
    714849 -50 3128;3364191557811 -49 3131;-1305314364305 -51 3132;560166331735 -49 3141;-11283988\
    02597 -48 3145;-2969092761785 -50 3146;1860233599599 -51 3147;7986546988013 -51 3142;-11525893\
    62943 -48 3143;-2102876529317 -50 3144;13801103447199 -51 3148;-5176835456779 -50 3149;-289509\
    553297 -47 3186;-9565457716239 -51 3189;-39155148393911 -51 3190;-3366334669333 -49 3187;-7258\
    268617791 -50 3188;-35063537470201 -51 3191;-26459315993985 -51 3192;-71527530152319 -51 3193;\
    4134720988403 -51 3203;2539745680007 -48 3206;13163821111979 -50 3207;12111402940575 -51 3208;\
    -585383691919 -46 3204;-777285752821 -48 3205;3384799333205 -49 3209;19886636035773 -51 3210;-\
    311359290747 -48 3211;-751464799365 -50 3194;-20858922931343 -51 3198;-21093983175717 -51 3199;\
    -11596364973375 -51 3195;74872612831 -47 3196;273940706599 -47 3197"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (21 : Fin 302) 149 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (21 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (21 : Fin 302)) 4503599627370496 true 149 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-9231613179427 -51 3200;-37227592\
    86905 -50 3201;-15514747631653 -51 3202;10234748507255 -51 3212;-268482795909 -48 3216;5441223\
    512509 -51 3217;7223773256771 -51 3218;-2762395785957 -50 3213;-4295511237675 -51 3214;8829450\
    504891 -51 3215;6440371934525 -50 3219;7338694644423 -51 3220;6166863595733 -51 3221;151535694\
    28505 -51 3150;18864695149739 -51 3153;93488244417 -45 3154;20391304182171 -50 3151;-513454494\
    6973 -51 3152;29782405648379 -51 3155;720597205007 -48 3156;3767878947361 -51 3157;11977313659\
    91 -51 3167;501180778107 -49 3170;-1734173875893 -51 3171;6444315777875 -51 3172;720971896184\
    7 -51 3168;4942946088873 -51 3169;17051426047735 -51 3173;-3965459342829 -51 3174;-35170464981\
    41 -50 3175;8081031142761 -51 3158;3946910201713 -49 3162;-15837584539731 -51 3163;-2222120473\
    5715 -51 3159;316732285015 -50 3160;-4828395476307 -50 3161;-17181993333199 -51 3164;-21314521\
    33757 -49 3165;-1591694288025 -49 3166;-2729259783397 -49 3176;-9599514665411 -51 3180;4461819\
    282479 -51 3181;-4480658001307 -50 3182;9594413364397 -51 3177;1261011569963 -49 3178;-4938721\
    930649 -51 3179;-367423806105 -50 3183;4298126461415 -49 3184;7623309295125 -51 3185;817727545\
    087 -48 3222;-642949149289 -51 3225;3578176095867 -48 3226;-558776569711 -46 3223;65628371680\
    1 -51 3224;28266437069937 -51 3227;11204450612727 -51 3229;13138416202321 -51 3228;-5397330867\
    749 -50 3230;649118358889 -48 3241;7642673803391 -50 3244;227816796401 -50 3245;2738459503735 \
    -50 3246;-8473596626507 -50 3242;2204964291733 -51 3243"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (21 : Fin 302) 213 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (21 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (21 : Fin 302)) 4503599627370496 true 213 64 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-334609371009 -49 3247;-180083555\
    86729 -51 3249;-7218697208285 -51 3248;-9645045191 -44 3250;-1861265105903 -49 3231;-227642626\
    2141 -51 3235;-1495088646753 -49 3236;3285410720713 -50 3232;-632527978593 -49 3233;2039824253\
    395 -49 3234;-158519714823 -48 3237;-219913272277 -49 3239;-18336341705631 -51 3238;8759939544\
    073 -51 3240;5594508443 -47 3251;-5905613384979 -51 3255;941755120503 -51 3256;-3202406158049 \
    -50 3257;-223374956615 -51 3252;-523384242891 -51 3253;-6333771619047 -51 3254;-3855251429647 \
    -51 3258;-2377356470289 -49 3260;-4127450614081 -51 3259;3130367951095 -51 3261"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (21 : Fin 302) 277 25 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block344.matrixQ orbit (21 : Fin 302)
    (ReplaySquareRows.Block344.matrixRow (21 : Fin 302)) 4503599627370496 true 277 25 (by
    decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-3855251429647 -51 27036851835503104;-523\
    384242891 -51 27036851833405952;-223374956615 -51 27036851829211648;941755120503 -51 270368518\
    27114496;-5905613384979 -51 27036851825017344;5594508443 -47 27036851690799616;3130367951095 -\
    51 27036851623690752;-4127450614081 -51 27036851493670912;-2377356470289 -49 27036851489473024;\
    -6333771619047 -51 27036851359453184;-3202406158049 -50 27036851355255296;-158519714823 -48 2\
    7036847672688640;-1495088646753 -49 27036847672659968;-2276426262141 -51 27036847668465664;220\
    4964291733 -51 27036847339208768;-334609371009 -49 27036847337111616;3285410720713 -50 2703684\
    7332950016;8759939544073 -51 27036847332921344;-8473596626507 -50 27036847332917312;-964504519\
    1 -44 27036847328723008;7642673803391 -50 27036847322431552;-632527978593 -49 2703684726584115\
    2;-219913272277 -49 27036847265812480;-7218697208285 -51 27036847261614592;227816796401 -50 27\
    036847255322688;-1861265105903 -49 27036847198732288;-18336341705631 -51 27036847198703616;-18\
    008355586729 -51 27036847194505728;649118358889 -48 27036847188213824;2039824253395 -49 270368\
    47064485888;2738459503735 -50 27036847053996096;-5397330867749 -50 27036845181239360;-55877656\
    9711 -46 27036845181239297;-642949149289 -51 27036845174947848;656283716801 -51 27036845047021\
    632;11204450612727 -51 27036845047021569;13138416202321 -51 27036845040734208;28266437069937 -\
    51 27036845040730624;817727545087 -48 27036845040730176;3578176095867 -48 27036845040730120;76\
    23309295125 -51 27034513091624960;4461819282479 -51 27034513087430656;-4480658001307 -50 27034\
    513085333504;-367423806105 -50 27034513083236352;4298126461415 -49 27034513079042048;-95995146\
    65411 -51 27034513076944896;-4295511237675 -51 27034513020289536;6166863595733 -51 27034513020\
    289088;8829450504891 -51 27034513018191936;6440371934525 -50 27034513016094784;9594413364397 -\
    51 27034513009836032;-2762395785957 -50 27034513009803776;7338694644423 -51 27034513009803328;\
    -268482795909 -48 27034513007706176;1261011569963 -49 27034512942727168;5441223512509 -51 2703\
    4512940597312;-4938721930649 -51 27034512810606592;-2729259783397 -49 27034512808509440;102347\
    48507255 -51 27034512806380032;7223773256771 -51 27034512806379584;-2910663890669 -50 27034506\
    514927616;-12924311962699 -51 27034506510733312;2250794384899 -49 27034506508636160;-197311055\
    38251 -51 27034506506539008;-2457307213447 -51 27034506502344704;3795208028697 -51 27034506498\
    150400;474104657249 -50 27034506496053248;-12506832085163 -51 27034506368155648;-674202348899 \
    -49 27034506361835520;11355977634433 -51 27034506294726656;-15514747631653 -51 270345044345492\
    48;74872612831 -47 27034504430354944;273940706599 -47 27034504428257792;-9231613179427 -51 270\
    34504426160640;-20858922931343 -51 27034504417772032;-3722759286905 -50 27034504359051776;-210\
    93983175717 -51 27034504350663168;-3517046498141 -50 27034504233226240;6444315777875 -51 27034\
    504229031936;-1734173875893 -51 27034504226934784;7209718961847 -51 27034504224837632;-1159636\
    4973375 -51 27034504224834048;4942946088873 -51 27034504220643328;1197731365991 -51 2703450421\
    8546176;17051426047735 -51 27034504216449024;-751464799365 -50 27034504216445440;-396545934282\
    9 -51 27034504214351872;501180778107 -49 27034504210157568;-5176835456779 -50 2703437558553036\
    8;13801103447199 -51 27034375577141760;7986546988013 -51 27034375570850304;-1128398802597 -48 \
    27034375568753152;-6713233981089 -50 27034375436664832;-4077951923971 -51 27034375434535424;56\
    0166331735 -49 27034375367426560;20948229421185 -51 27034373505187840;-2998955355685 -51 27034\
    373498896384;5415611277293 -50 27034373496799232;-3415902850903 -51 27034373490507776;24314981\
    62535 -51 27034373423398912;9927128094773 -50 27034373303832576;873224140911 -48 2703437329963\
    8272;-1729728439809 -49 27034373297541120;7218107640855 -50 27034373295443968;-12192785093105 \
    -51 27034373289181184;-2066610145945 -50 27034373289152512;-3421073243813 -50 2703437328705536\
    0;4120886106099 -49 27034373284958208;6816543747269 -50 27034373282861056;4540036133041 -50 27\
    034373154963456;313646928477 -48 27034373148643328;-1833826482017 -49 27034356115574784;-10971\
    297411993 -50 27034356115571200;6157889012271 -51 27034356109279296;-10753485769477 -51 270343\
    56107186176;-17085152302681 -51 27034356107182592;-413993277097 -47 27034356102988288;-9415153\
    610147 -51 27034355968774144;459530666199 -50 27034355968770560;-1591694288025 -49 27025923219\
    947520;-15837584539731 -51 27025923217850368;-17181993333199 -51 27025923215753216;-2131452133\
    757 -49 27025923213656064;3946910201713 -49 27025923211558912;-777285752821 -48 27025923083599\
    936;-311359290747 -48 27025923083599880;3384799333205 -49 27025923081502728;-22221204735715 -5\
    1 27025923077341184;-585383691919 -46 27025923077308480;19886636035773 -51 27025923077308424;2\
    539745680007 -48 27025923073114120;-4828395476307 -50 27025922945220608;8081031142761 -51 2702\
    5922943123456;4134720988403 -51 27025922938896448;12111402940575 -51 27025922938896392;3167322\
    85015 -50 27025922876014592;13163821111979 -50 27025922871787528;-2077600055949 -50 2702571484\
    6924800;7126312991003 -51 27025714844827648;9103853573679 -51 27025714842730496;-1478141203139\
    3 -51 27025714838536192;-4200719063759 -50 27025714836439040;10852836771213 -51 27025714769330\
    176;4605836653317 -51 27025714712678400;-6225004364779 -50 27025714710581248;22471361959869 -5\
    1 27025714708484096;-28492423985 -50 27025714704289792;-12037562708225 -51 27025714702221312;-\
    2328173948781 -50 27025714702192640;-13789472981205 -51 27025714700095488;16207785569017 -51 2\
    7025714697998336;-813842901819 -49 27025714635112448;-4420705791815 -51 27025714630889472;4643\
    5162529 -50 27025714500894720;94285213735 -50 27025714496671744;-71527530152319 -51 2702571290\
    0735040;-9565457716239 -51 27025712896540736;-7258268617791 -50 27025712766517312;-28950955329\
    7 -47 27025712762323008;-39155148393911 -51 27025712695214144;-35063537470201 -51 270257125651\
    90720;-26459315993985 -51 27025712560996416;20391304182171 -50 27025712493891584;376787894736\
    1 -51 27025712493888000;-3366334669333 -49 27025712493887552;15153569428505 -51 27025712489697\
    280;93488244417 -45 27025712489693696;-5134544946973 -51 27025712487596544;720597205007 -48 27\
    025712483405824;29782405648379 -51 27025712483402240;18864695149739 -51 27025712481305088;3364\
    191557811 -49 27025646395883520;-5605123344545 -51 27025646393786368;-1305314364305 -51 270256\
    46326677504;9078624401107 -51 27025646192459776;5483983714849 -50 27025646058242048;4723450068\
    027 -51 27025645993197632;205438017349 -49 27025645991133184;-5915046607995 -51 27025645991100\
    480;-7357556664865 -51 27025645989003328;-448502439881 -48 27025645984809024;-8918012016445 -5\
    0 27025645980614720;3811192781047 -50 27025645978517568;-22923077879 -48 27025645924024320;-13\
    771405408169 -51 27025645911408704;-4365614266591 -50 27025645789806592;6073607075681 -51 2702\
    5645777190976;3578022574559 -50 27025641899589632;1714573692287 -51 27025641897492480;-1189303\
    7985437 -51 27025641895395328;-2244562325685 -50 27025641891201024;1147035176783 -51 270256416\
    96165888;-13736223856051 -51 27025641689874432;-1016028045147 -48 27025641496904192;2114499114\
    641 -50 27025641494839296;6107156526919 -49 27025641494807040;-734175315307 -51 27025641492709\
    888;-3811763027175 -50 27025641488547840;22787912883935 -51 27025641488515584;2929007174401 -5\
    1 27025641484321280;-2701070807615 -50 27025641482224128;-13067303040831 -51 27025641478029824;\
    106657900677 -48 27025641475932672;-18010528763851 -51 27025354203856960;-2555251435165 -50 2\
    7025354201759808;17948997714109 -51 27025354197565504;-3430772882675 -51 27025354130456640;232\
    34556006233 -50 27025353996238912;29667822113041 -51 27025353732001792;2139100769449 -51 27025\
    353727803456;-18580868443981 -50 27023655408009216;7464281448685 -51 27023655403814912;9754926\
    99275 -48 27023655399620608;-10406952234423 -51 27023655273759232;-590469463045 -47 2702365527\
    1662080;-5253765465123 -50 27023655269564928;-12280037911993 -49 27023655265402880;34672043849\
    251 -51 27023655265370624;-3206311118855 -50 27023655263273472;767151754377 -51 27023655261176\
    320;-765789381139 -47 27023655198294016;-33143113806107 -51 27023655194067456;2633716786183 -4\
    9 27023655131185152;-3730359384229 -49 27023655126958592;-106080669293 -47 27023653059170304;-\
    11238634359087 -50 27023653054976000;-20938677271401 -51 27023653050781696;-9873212090341 -50 \
    27023653046587392;-9987614974141 -51 27023653044490240;-20658973943493 -51 27023652910272512;-\
    2507858776333 -49 27023234635399680;33286973077717 -51 27023234631205376;201319932391 -51 2702\
    3234564096512;235168220473 -48 27023234496987648;-8763484437203 -50 27023234429878784;16064386\
    770541 -51 27023234362769920;-9238393390943 -49 27023234232750080;1472176644579 -47 2702323422\
    8555776;-6038008526341 -50 27023234228552192;3951252586927 -49 27023234226458624;-233442731209\
    99 -51 27023234224361472;1047738200081 -49 27023234222264320;2083556429289 -49 270232342201671\
    68;-275484011173 -45 27023234215972864;51441501394783 -51 27023103504711680;-425697132183 -46 \
    27023103500517376;1942590075993 -46 27023103496323072;70096682425671 -51 27023103429214208;269\
    30850450927 -51 27023103362105344;57426986376683 -51 27023103294996480;5780198757459 -49 22518\
    472879637504;3195805393335 -51 22518472879637056;-14495297884369 -50 22518472879637000;-204873\
    6363077 -48 22518472879636993;6069718368765 -50 22518472877540352;534888913459 -49 22518472877\
    539904;2603376246109 -51 22518472877539848;1532794589145 -49 22518472877539841;44166190236503 \
    -51 22518472873346048;-4958536167567 -50 22518472873345600;-2371821354811 -51 2251847287334554\
    4;-111530407715 -49 22518472873345537;-2249385004959 -50 22518472871248896;-1521620003987 -50 \
    22518472871248448;278596361749 -47 22518472871248392;8216411055591 -51 22518472871248385;21842\
    390050843 -51 22518472869151744;4894865437051 -49 22518472869151296;10845912004301 -51 2251847\
    2869151240;18778457281337 -51 22518472869151233;-8757933332735 -51 22518472734933568;118094661\
    4217 -48 22518472734933512;3864752441153 -49 22518472734933505"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 21 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ)
    orbit (21 : Fin 302) 21 281 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block344.matrixQ orbit (21 : Fin 302)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit
    (21 : Fin 302) 21 64 217 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (21 : Fin
      302) 85 64 153 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (21 : Fin
      302) 149 64 89 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block344.matrixQ) orbit (21 : Fin
      302) 213 64 25 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq, part256_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 21 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 21 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource344UpperRows021Count001
end
end
end
