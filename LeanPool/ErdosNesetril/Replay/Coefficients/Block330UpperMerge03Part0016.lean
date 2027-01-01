/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.ReplayPlan326337
public import LeanPool.ErdosNesetril.Replay.RunCollect
import LeanPool.ErdosNesetril.Replay.RankedCollect
public import LeanPool.ErdosNesetril.Replay.StreamRow
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.ZipColumns

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Block330UpperMerge03Part0016 -/
section
section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows256Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 256 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "23875002138069 -52 18117;-4060\
    258582873 -50 18119;-928646959477 -50 18120;15386584185 -48 18122;2554696625479 -51 18121;4851\
    760394309 -51 18123;-5004798034603 -51 18125;6166799428651 -51 18124;185783669727 -47 18126"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "15386584185 -48 132119952;2554696625479 -\
    51 132119951;-4060258582873 -50 132119950;23875002138069 -52 132119948;185783669727 -47 132119\
    724;-5004798034603 -51 132119661;6166799428651 -51 132119660;4851760394309 -51 132119628;-9286\
    46959477 -50 132119596;15386584185 -48 132118928;2554696625479 -51 132118927;-4060258582873 -5\
    0 132118926;23875002138069 -52 132118924;185783669727 -47 132118700;-5004798034603 -51 1321186\
    37;6166799428651 -51 132118636;4851760394309 -51 132118604;-928646959477 -50 132118572"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 256 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (256 : Fin
    265)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (256 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (256 : Fin 265)) 81129638414606681695789005144064 true
    256 9 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 256 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 256 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows256Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows257Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 257 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "8751136264613 -50 18127;478362\
    560769 -48 18128;-13552159572489 -51 18129;65368115309 -51 18129;1079575114951 -51 18130;27616\
    61228471 -51 18131;-2386905955933 -51 18131;-526351592341 -50 18132"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-526351592341 -50 18132;18737\
    7636269 -50 18131;1079575114951 -51 18130;-3371697864295 -49 18129;478362560769 -48 18128;8751\
    136264613 -50 18127"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-3371697864295 -49 132120015;875113626461\
    3 -50 132120014;-526351592341 -50 132119726;187377636269 -50 132119662;1079575114951 -51 13211\
    9630;478362560769 -48 132119598;-3371697864295 -49 132118991;8751136264613 -50 132118990;-5263\
    51592341 -50 132118702;187377636269 -50 132118638;1079575114951 -51 132118606;478362560769 -4\
    8 132118574"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 257 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (257 : Fin
    265)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (257 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (257 : Fin 265)) 81129638414606681695789005144064 true
    257 8 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 257 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 257 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows257Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0128



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource330UpperRows256Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource330UpperRows257Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-3371697864295 -49 132120015;87511362\
    64613 -50 132120014;15386584185 -48 132119952;2554696625479 -51 132119951;-4060258582873 -\
    50 132119950;23875002138069 -52 132119948;-526351592341 -50 132119726;185783669727 -47 132\
    119724;187377636269 -50 132119662;-5004798034603 -51 132119661;6166799428651 -51 132119660\
    \x3b1079575114951 -51 132119630;4851760394309 -51 132119628;478362560769 -48 132119598;-92\
    8646959477 -50 132119596;-3371697864295 -49 132118991;8751136264613 -50 132118990;15386584\
    185 -48 132118928;2554696625479 -51 132118927;-4060258582873 -50 132118926;23875002138069 \
    -52 132118924;-526351592341 -50 132118702;185783669727 -47 132118700;187377636269 -50 1321\
    18638;-5004798034603 -51 132118637;6166799428651 -51 132118636;1079575114951 -51 132118606\
    \x3b4851760394309 -51 132118604;478362560769 -48 132118574;-928646959477 -50 132118572"

theorem rowsMatch : ReplayPlan326337.merge 30 76635965896069125
    EN.Certificate.ReplayResidualRows.BlockSource330UpperRows256Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource330UpperRows257Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource330UpperRows256Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource330UpperRows257Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource330UpperRows256Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource330UpperRows257Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource330UpperRows256Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource330UpperRows257Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource330UpperRows256Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource330UpperRows257Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0128
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows258Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 258 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "3507600989897 -50 18133;-76682\
    9180151 -48 18134;2053705774783 -49 18134;792673309225 -50 18135;4151099517953 -50 18136;43221\
    0035399 -51 18136;-2532013001679 -50 18137"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-2532013001679 -50 18137;8734\
    409071305 -51 18136;792673309225 -50 18135;520047414481 -49 18134;3507600989897 -50 18133"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "520047414481 -49 132119599;-253201300167\
    9 -50 132119594;8734409071305 -51 132119592;792673309225 -50 132119591;3507600989897 -50 13211\
    9590;520047414481 -49 132118575;-2532013001679 -50 132118570;8734409071305 -51 132118568;79267\
    3309225 -50 132118567;3507600989897 -50 132118566"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 258 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (258 : Fin
    265)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (258 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (258 : Fin 265)) 81129638414606681695789005144064 true
    258 7 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 258 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 258 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows258Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows259Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 259 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "10249257775109 -50 18138;-\
    5613351475299 -51 18139;-2487072132639 -50 18140;-4023594524067 -50 18141;-3002093106871 -\
    49 18142;-9442291261505 -51 18143"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-5613351475299 -51 132120048;102492577751\
    09 -50 132120047;-9442291261505 -51 132119727;-3002093106871 -49 132119664;-4023594524067 -50 \
    132119663;-2487072132639 -50 132119631;-5613351475299 -51 132119024;10249257775109 -50 1321190\
    23;-9442291261505 -51 132118703;-3002093106871 -49 132118640;-4023594524067 -50 132118639;-248\
    7072132639 -50 132118607"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 259 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (259 : Fin
    265)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (259 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (259 : Fin 265)) 81129638414606681695789005144064 true
    259 6 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 259 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 259 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows259Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0129



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource330UpperRows258Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource330UpperRows259Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-5613351475299 -51 132120048;10249257\
    775109 -50 132120047;-9442291261505 -51 132119727;-3002093106871 -49 132119664;-4023594524\
    067 -50 132119663;-2487072132639 -50 132119631;520047414481 -49 132119599;-2532013001679 -\
    50 132119594;8734409071305 -51 132119592;792673309225 -50 132119591;3507600989897 -50 1321\
    19590;-5613351475299 -51 132119024;10249257775109 -50 132119023;-9442291261505 -51 1321187\
    03;-3002093106871 -49 132118640;-4023594524067 -50 132118639;-2487072132639 -50 132118607;\
    520047414481 -49 132118575;-2532013001679 -50 132118570;8734409071305 -51 132118568;792673\
    309225 -50 132118567;3507600989897 -50 132118566"

theorem rowsMatch : ReplayPlan326337.merge 22 5725226325
    EN.Certificate.ReplayResidualRows.BlockSource330UpperRows258Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource330UpperRows259Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource330UpperRows258Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource330UpperRows259Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource330UpperRows258Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource330UpperRows259Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource330UpperRows258Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource330UpperRows259Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource330UpperRows258Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource330UpperRows259Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0129
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge01Part0064



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0128.source ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0129.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-5613351475299 -51 132120048;102492577751\
    09 -50 132120047;-3371697864295 -49 132120015;8751136264613 -50 132120014;15386584185 -48 1321\
    19952;2554696625479 -51 132119951;-4060258582873 -50 132119950;23875002138069 -52 132119948;-9\
    442291261505 -51 132119727;-526351592341 -50 132119726;185783669727 -47 132119724;-30020931068\
    71 -49 132119664;-4023594524067 -50 132119663;187377636269 -50 132119662;-5004798034603 -51 13\
    2119661;6166799428651 -51 132119660;-2487072132639 -50 132119631;1079575114951 -51 132119630;4\
    851760394309 -51 132119628;520047414481 -49 132119599;478362560769 -48 132119598;-92864695947\
    7 -50 132119596;-2532013001679 -50 132119594;8734409071305 -51 132119592;792673309225 -50 1321\
    19591;3507600989897 -50 132119590;-5613351475299 -51 132119024;10249257775109 -50 132119023;-3\
    371697864295 -49 132118991;8751136264613 -50 132118990;15386584185 -48 132118928;255469662547\
    9 -51 132118927;-4060258582873 -50 132118926;23875002138069 -52 132118924;-9442291261505 -51 1\
    32118703;-526351592341 -50 132118702;185783669727 -47 132118700;-3002093106871 -49 132118640;-\
    4023594524067 -50 132118639;187377636269 -50 132118638;-5004798034603 -51 132118637;6166799428\
    651 -51 132118636;-2487072132639 -50 132118607;1079575114951 -51 132118606;4851760394309 -51 1\
    32118604;520047414481 -49 132118575;478362560769 -48 132118574;-928646959477 -50 132118572;-25\
    32013001679 -50 132118570;8734409071305 -51 132118568;792673309225 -50 132118567;350760098989\
    7 -50 132118566"

theorem rowsMatch : ReplayPlan326337.merge 52 1257377594900790527096061957
    EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0128.rows
      EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0129.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0128.checked.append
    EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0129.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0128.rows
      EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0129.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0128.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0129.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0128.rows
      EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0129.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block330UpperMerge01Part0064
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows260Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 260 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "39503238988007 -51 18138;-1827\
    995076999 -51 18140;3098395103023 -51 18142;5035153185727 -51 18141;-18124187919129 -51 18143"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "39503238988007 -51 132120047;-18124187919\
    129 -51 132119727;3098395103023 -51 132119664;5035153185727 -51 132119663;-1827995076999 -51 1\
    32119631;39503238988007 -51 132119023;-18124187919129 -51 132118703;3098395103023 -51 13211864\
    0;5035153185727 -51 132118639;-1827995076999 -51 132118607"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 260 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (260 : Fin
    265)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (260 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (260 : Fin 265)) 81129638414606681695789005144064 true
    260 5 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 260 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 260 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows260Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows261Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 261 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "16168159224057 -51 18144;-2105\
    019360427 -50 18145;6128805426619 -51 18145;-534924483953 -50 18146"

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "-534924483953 -50 18146;19187\
    66705765 -51 18145;16168159224057 -51 18144"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-534924483953 -50 132119626;191876670576\
    5 -51 132119624;16168159224057 -51 132119623;-534924483953 -50 132118602;1918766705765 -51 132\
    118600;16168159224057 -51 132118599"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 261 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (261 : Fin
    265)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (261 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (261 : Fin 265)) 81129638414606681695789005144064 true
    261 4 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 261 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 261 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows261Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0130



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource330UpperRows260Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource330UpperRows261Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "39503238988007 -51 132120047;-18124187919\
    129 -51 132119727;3098395103023 -51 132119664;5035153185727 -51 132119663;-1827995076999 -51 1\
    32119631;-534924483953 -50 132119626;1918766705765 -51 132119624;16168159224057 -51 132119623;\
    39503238988007 -51 132119023;-18124187919129 -51 132118703;3098395103023 -51 132118640;5035153\
    185727 -51 132118639;-1827995076999 -51 132118607;-534924483953 -50 132118602;1918766705765 -5\
    1 132118600;16168159224057 -51 132118599"

theorem rowsMatch : ReplayPlan326337.merge 16 21504
    EN.Certificate.ReplayResidualRows.BlockSource330UpperRows260Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource330UpperRows261Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource330UpperRows260Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource330UpperRows261Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource330UpperRows260Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource330UpperRows261Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource330UpperRows260Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource330UpperRows261Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource330UpperRows260Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource330UpperRows261Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0130
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows262Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 262 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "33637939703289 -52 18147;68840\
    43006305 -51 18148;-5442481493925 -51 18149"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-5442481493925 -51 132119658;688404300630\
    5 -51 132119657;33637939703289 -52 132119656;-5442481493925 -51 132118634;6884043006305 -51 13\
    2118633;33637939703289 -52 132118632"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 262 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (262 : Fin
    265)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (262 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (262 : Fin 265)) 81129638414606681695789005144064 true
    262 3 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 262 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 262 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows262Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows263Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 263 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "52369781167915 -52 18147;67661\
    16080225 -51 18149"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "6766116080225 -51 132119658;5236978116791\
    5 -52 132119656;6766116080225 -51 132118634;52369781167915 -52 132118632"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 263 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (263 : Fin
    265)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (263 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (263 : Fin 265)) 81129638414606681695789005144064 true
    263 2 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 263 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 263 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows263Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0131



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource330UpperRows262Count001.source ++
    EN.Certificate.ReplayResidualRows.BlockSource330UpperRows263Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "330908646575 -49 132119658;6884043006305 \
    -51 132119657;21501930217801 -50 132119656;330908646575 -49 132118634;6884043006305 -51 132118\
    633;21501930217801 -50 132118632"

theorem rowsMatch : ReplayPlan326337.merge 10 2210
    EN.Certificate.ReplayResidualRows.BlockSource330UpperRows262Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource330UpperRows263Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource330UpperRows262Count001.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource330UpperRows263Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.BlockSource330UpperRows262Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource330UpperRows263Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource330UpperRows262Count001.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource330UpperRows263Count001.keysMatch).trans
    (ReplayPlan326337.keys
      EN.Certificate.ReplayResidualRows.BlockSource330UpperRows262Count001.rows
      EN.Certificate.ReplayResidualRows.BlockSource330UpperRows263Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0131
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge01Part0065



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0130.source ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0131.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "39503238988007 -51 132120047;-18124187919\
    129 -51 132119727;3098395103023 -51 132119664;5035153185727 -51 132119663;330908646575 -49 132\
    119658;6884043006305 -51 132119657;21501930217801 -50 132119656;-1827995076999 -51 132119631;-\
    534924483953 -50 132119626;1918766705765 -51 132119624;16168159224057 -51 132119623;3950323898\
    8007 -51 132119023;-18124187919129 -51 132118703;3098395103023 -51 132118640;5035153185727 -5\
    1 132118639;330908646575 -49 132118634;6884043006305 -51 132118633;21501930217801 -50 13211863\
    2;-1827995076999 -51 132118607;-534924483953 -50 132118602;1918766705765 -51 132118600;1616815\
    9224057 -51 132118599"

theorem rowsMatch : ReplayPlan326337.merge 22 22548583680
    EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0130.rows
      EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0131.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0130.checked.append
    EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0131.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0130.rows
      EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0131.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0130.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0131.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0130.rows
      EN.Certificate.ReplayResidualRows.Block330UpperMerge00Part0131.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block330UpperMerge01Part0065
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge02Part0032



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge01Part0064.source ++
    EN.Certificate.ReplayResidualRows.Block330UpperMerge01Part0065.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-5613351475299 -51 132120048;600017545382\
    25 -51 132120047;-3371697864295 -49 132120015;8751136264613 -50 132120014;15386584185 -48 1321\
    19952;2554696625479 -51 132119951;-4060258582873 -50 132119950;23875002138069 -52 132119948;-1\
    3783239590317 -50 132119727;-526351592341 -50 132119726;185783669727 -47 132119724;-8909977324\
    461 -51 132119664;-3012035862407 -51 132119663;187377636269 -50 132119662;-5004798034603 -51 1\
    32119661;6166799428651 -51 132119660;330908646575 -49 132119658;6884043006305 -51 132119657;21\
    501930217801 -50 132119656;-6802139342277 -51 132119631;1079575114951 -51 132119630;4851760394\
    309 -51 132119628;-534924483953 -50 132119626;1918766705765 -51 132119624;16168159224057 -51 1\
    32119623;520047414481 -49 132119599;478362560769 -48 132119598;-928646959477 -50 132119596;-25\
    32013001679 -50 132119594;8734409071305 -51 132119592;792673309225 -50 132119591;350760098989\
    7 -50 132119590;-5613351475299 -51 132119024;60001754538225 -51 132119023;-3371697864295 -49 1\
    32118991;8751136264613 -50 132118990;15386584185 -48 132118928;2554696625479 -51 132118927;-40\
    60258582873 -50 132118926;23875002138069 -52 132118924;-13783239590317 -50 132118703;-52635159\
    2341 -50 132118702;185783669727 -47 132118700;-8909977324461 -51 132118640;-3012035862407 -51 \
    132118639;187377636269 -50 132118638;-5004798034603 -51 132118637;6166799428651 -51 132118636;\
    330908646575 -49 132118634;6884043006305 -51 132118633;21501930217801 -50 132118632;-680213934\
    2277 -51 132118607;1079575114951 -51 132118606;4851760394309 -51 132118604;-534924483953 -50 1\
    32118602;1918766705765 -51 132118600;16168159224057 -51 132118599;520047414481 -49 132118575;4\
    78362560769 -48 132118574;-928646959477 -50 132118572;-2532013001679 -50 132118570;87344090713\
    05 -51 132118568;792673309225 -50 132118567;3507600989897 -50 132118566"

theorem rowsMatch : ReplayPlan326337.merge 74 6826695399172110415662310217613320
    EN.Certificate.ReplayResidualRows.Block330UpperMerge01Part0064.rows
      EN.Certificate.ReplayResidualRows.Block330UpperMerge01Part0065.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block330UpperMerge01Part0064.checked.append
    EN.Certificate.ReplayResidualRows.Block330UpperMerge01Part0065.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block330UpperMerge01Part0064.rows
      EN.Certificate.ReplayResidualRows.Block330UpperMerge01Part0065.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block330UpperMerge01Part0064.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block330UpperMerge01Part0065.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block330UpperMerge01Part0064.rows
      EN.Certificate.ReplayResidualRows.Block330UpperMerge01Part0065.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block330UpperMerge02Part0032
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows264Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 264 1 (by decide)

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := packedIndices% "7831839479445 -50 18150"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "7831839479445 -50 132119722;783183947944\
    5 -50 132118698"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 264 1 (by decide)

theorem routedMatch : routed = routedRows := by
  refine (UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (264 : Fin
    265)).trans ?_
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (264 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (264 : Fin 265)) 81129638414606681695789005144064 true
    264 1 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 264 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 264 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows264Count001
end

section
namespace EN.Certificate.ReplayResidualRows.Block330UpperMerge03Part0016



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block330UpperMerge02Part0032.source ++
    EN.Certificate.ReplayResidualRows.BlockSource330UpperRows264Count001.source

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-5613351475299 -51 132120048;600017545382\
    25 -51 132120047;-3371697864295 -49 132120015;8751136264613 -50 132120014;15386584185 -48 1321\
    19952;2554696625479 -51 132119951;-4060258582873 -50 132119950;23875002138069 -52 132119948;-1\
    3783239590317 -50 132119727;-526351592341 -50 132119726;185783669727 -47 132119724;78318394794\
    45 -50 132119722;-8909977324461 -51 132119664;-3012035862407 -51 132119663;187377636269 -50 13\
    2119662;-5004798034603 -51 132119661;6166799428651 -51 132119660;330908646575 -49 132119658;68\
    84043006305 -51 132119657;21501930217801 -50 132119656;-6802139342277 -51 132119631;1079575114\
    951 -51 132119630;4851760394309 -51 132119628;-534924483953 -50 132119626;1918766705765 -51 13\
    2119624;16168159224057 -51 132119623;520047414481 -49 132119599;478362560769 -48 132119598;-92\
    8646959477 -50 132119596;-2532013001679 -50 132119594;8734409071305 -51 132119592;79267330922\
    5 -50 132119591;3507600989897 -50 132119590;-5613351475299 -51 132119024;60001754538225 -51 13\
    2119023;-3371697864295 -49 132118991;8751136264613 -50 132118990;15386584185 -48 132118928;255\
    4696625479 -51 132118927;-4060258582873 -50 132118926;23875002138069 -52 132118924;-1378323959\
    0317 -50 132118703;-526351592341 -50 132118702;185783669727 -47 132118700;7831839479445 -50 13\
    2118698;-8909977324461 -51 132118640;-3012035862407 -51 132118639;187377636269 -50 132118638;-\
    5004798034603 -51 132118637;6166799428651 -51 132118636;330908646575 -49 132118634;68840430063\
    05 -51 132118633;21501930217801 -50 132118632;-6802139342277 -51 132118607;1079575114951 -51 1\
    32118606;4851760394309 -51 132118604;-534924483953 -50 132118602;1918766705765 -51 132118600;1\
    6168159224057 -51 132118599;520047414481 -49 132118575;478362560769 -48 132118574;-92864695947\
    7 -50 132118572;-2532013001679 -50 132118570;8734409071305 -51 132118568;792673309225 -50 1321\
    18567;3507600989897 -50 132118566"

theorem rowsMatch : ReplayPlan326337.merge 66 309485009821345068728975360
    EN.Certificate.ReplayResidualRows.Block330UpperMerge02Part0032.rows
      EN.Certificate.ReplayResidualRows.BlockSource330UpperRows264Count001.rows = rows := by
  checked_rfl

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block330UpperMerge02Part0032.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource330UpperRows264Count001.checked).trans
    (ReplayPlan326337.coefficients
      EN.Certificate.ReplayResidualRows.Block330UpperMerge02Part0032.rows
      EN.Certificate.ReplayResidualRows.BlockSource330UpperRows264Count001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block330UpperMerge02Part0032.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource330UpperRows264Count001.keysMatch).trans
    (ReplayPlan326337.keys EN.Certificate.ReplayResidualRows.Block330UpperMerge02Part0032.rows
      EN.Certificate.ReplayResidualRows.BlockSource330UpperRows264Count001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block330UpperMerge03Part0016
end
end

/- ENReplay.Coefficients.BlockSource330UpperRows006Count001 -/
section
/- ENReplay.Coefficients.BlockSource330UpperRows006Count001 -/
section
section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows006Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 6 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "832063001023550713150925090887 -1\
    04 940;1353379959214906913087 -77 683;308552934343002485378287874595 -103 941;-989999047385943\
    581043 -76 942;-382545530277476749943543048417 -103 943;-354806797464854720247892089583 -103 9\
    44;-4059109338583449997831 -77 945;-55028133615045535611705200005 -103 946;-959245544002163713\
    75 -76 947;22605821932102016519661865557 -103 948;-2106227181741722399585 -77 949;420121967162\
    0898006605 -76 950;2240403860701989690775 -77 951;159637504352886060551 -75 952;14823768823582\
    98774737 -76 953;-1128427510517861120975 -77 954;-189572581681126232843 -75 955;16044613072131\
    06153795 -77 956;6563612731464240502213 -77 957;572171240281710036427 -77 958;-380777155069100\
    1105863 -77 959;-328282635700666356228521493855 -103 960;-196864328888871155928737928915 -103 \
    961;9233513873038339989573172559 -97 962;-14241745419962221713297116775 -100 963;-100708460316\
    992502090594335311 -101 964;140713521821764254771855693743 -102 965;72487968795893402569603177\
    69 -97 966;-24792583464742812547 -74 967;6111317908359461635467 -77 968;-452622601726779787674\
    3 -77 969;940845700327284020683 -77 970;-605285392323111341115 -77 971;-1466538418038449552257\
    7 -77 972;-82647134698947597259 -76 973;-2158729906939302893335 -76 974;375141989837017595339 \
    -76 975;-264755640388904748979 -75 976;3045871640540129478117 -75 977;2652743328081791143105 -\
    77 978;39270874492529949825 -75 979;724821593505977814999 -77 980;-2755525508858939937179 -77 \
    981;-3282151680647793690501 -77 982;2419954498955326657469 -77 983;1347389575912303335083 -77 \
    984;773222184803476976509 -76 985;-3998135415619689084849 -77 986;-2641876279670547991389 -77 \
    987;-22296887356062845251 -74 988;-19953615641353684213 -70 989;-87935346680299665399 -75 990;\
    2400064406026473344475 -77 991;-713889706716751893015 -76 992;-372610706318854088885 -77 993;-\
    513682433956926532839 -77 994;1710540272096305479069 -77 995;-313726869319070291359 -74 996;21\
    51179192755773145 -68 997;493916291528119756531 -77 998;-1089005759996778394467 -77 999;156714\
    7124389460062423 -77 1000;405181507582705986779 -73 1001;6118577975650821121743 -77 1002"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (6 : Fin 265) 6 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (6 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (6 : Fin 265)) 81129638414606681695789005144064 true 6
    64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "1756645951256354504081 -75 1003;-\
    345048605753768729923 -77 1004;2199550459519667374565 -76 1005;-1338439906176677148363 -76 100\
    6;-3661221032314450566573 -77 1007;884404069279307974273 -74 1008;-477265683199558524947 -74 1\
    009;2432106554616032974299 -75 1010;637837062410862749383 -77 1011;-343398883718518326893 -77 \
    1012;-620127730368563111449 -76 1013;13745856412686173719 -73 1014;444534823465576251003 -75 1\
    015;951307085518088702253 -77 1016;2329950311676181385447 -77 1017;3038519406552656506915 -77 \
    1018;-486403907473422899335 -76 1019;-1202218912445893959659 -76 1020;-2485849837842599070689 \
    -77 1021;-4552699632111051067699 -77 1022;1996344546485604627905 -76 1023;18652446255259849994\
    25 -76 1024;-687710557303568262105 -77 1025;-518160809859174270649 -76 1026;-77145786863726054\
    4729 -75 1027;-141480828520044981901 -77 1028;-917950570454654245013 -76 1029;-482884661939113\
    747075 -76 1030;40505006571432354971 -76 1031;510854634145995470013 -77 1032;-3114090865679972\
    70432243009319 -103 1033;-100597902448207671675417230793 -102 1034;256456887079101382101392591\
    91 -101 1035;-1748028299218778547017079425 -97 1036;220819956303715087487127972307 -102 1037;1\
    49820083479920739341673412619 -101 1038;156566015720390355014378603885 -103 1039;1656759282737\
    73268101 -76 1040;759465050589768812309 -76 1041;3397361801190246084227 -77 1042;-357937699564\
    6771299 -71 1043;212753164101924955137 -75 1044;1850930572581817931537 -76 1045;25070756577140\
    2832055 -73 1046;-2149584146433909746511 -77 1047;-185164747788416779605 -77 1048;-92003695676\
    0951278667 -77 1049;-1630599826687949009425 -77 1050;-3010955756560628802173 -77 1051;-3762806\
    67570535873323 -75 1052;122372392291656407283 -75 1053;223560841893096614481 -75 1054;-3985773\
    8654561288317 -75 1055;-118965184227675969619 -75 1056;-274218781504703326779 -76 1057;-731587\
    278722568698783 -75 1058;-749501986448153337907 -77 1059;-207376846191043195341 -74 1060;-7763\
    67825883149428321 -77 1061;1206372531603642199489 -76 1062;233787154871015825101 -76 1063;1066\
    09760014822115901 -75 1064;3512956716317493065061 -77 1065;-453575542333639468961 -77 1066"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (6 : Fin 265) 70 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (6 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (6 : Fin 265)) 81129638414606681695789005144064 true 70
    64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-308936463644552819657 -76 10\
    67;-2540415968443950023687 -77 1068;1368355950121826994405 -75 1069;10996378317184589913 -\
    73 1070;-1384015335376441172849 -75 1071;-290807427200824834557 -77 1072;-3904566204567157\
    144285 -77 1073;-645169444212470691141 -74 1074;2603208367239738034475 -76 1075;-323815298\
    495755179327 -76 1076;-34625034426642176181 -75 1077;-1597309785373593565423 -75 1078;-259\
    9251361054613503435 -77 1079;-3434840423247636674855 -77 1080;-1854651178221411229823 -77 \
    1081;-531395134629146681043 -76 1082;-212648869431479839874081933193 -103 1083;30521643884\
    9952845556950171101 -102 1084;-198788536558139719983809461275 -103 1085;-98029048167595871\
    600166243021 -101 1086;82481727627522537591776458281 -102 1087;119540189677240437864419632\
    285 -102 1088;625693136252142287852178451743 -103 1089;-1247826669324830745157 -77 1090;23\
    5942150933484082777 -75 1091;923524811239357992879 -76 1092;122065683139643574485 -76 1093\
    \x3b756009683466481085695 -77 1094;820777173986027115943 -77 1095;2918027013774387863733 -\
    77 1096;7392960034653247282037 -77 1097;193408655951443655689 -75 1098;-126170479640963167\
    6827 -77 1099;-3279315063714091536817 -77 1100;-205937855946599788069 -76 1101;-1071184935\
    3019044964729 -77 1102;550006948476303533781 -75 1103;7075919092857698685795 -77 1104;-215\
    5634817867375432749 -77 1105;1240060768891402064227 -77 1106;-993662757203100135977 -76 11\
    07;8792663636500203065 -71 1108;-233512055607137814129 -77 1109;873647831679669230133 -76 \
    1110;-119233672796263784089 -74 1111;-249622783206409441779 -77 1112;61405571764892402269\
    3 -76 1113;845607819135619453575 -77 1114;2114055736495994907597 -76 1115;-187127000751920\
    7357 -77 1116;1411639593276673501381 -77 1117;-4395827792665335452455 -77 1118;42889557090\
    43545500061 -77 1119;-705785007269478796009 -76 1120;1933323123938883470339 -77 1121;75793\
    6047989072168927 -77 1122;-85856107445014804093 -74 1123;14019738194548023483 -71 1124;703\
    511200440356173773 -77 1125;-597604586383070585621 -76 1126;-1214594360640963879925 -77 11\
    27;996202974145323090229 -76 1128;1233402595390569480683 -77 1129;836846447334460899663 -7\
    5 1130"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (6 : Fin 265) 134 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (6 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (6 : Fin 265)) 81129638414606681695789005144064 true
    134 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-5388950284716263127907 -77 1131;\
    -292782308794989119337 -75 1132;-3632310818127322517703 -77 1133;3241057543638546330193 -76 11\
    34;-3899480092657631231249 -77 1135;12302617989489266526277 -77 1136;-906387179181051516369 -7\
    7 1137;-448441654824964299839 -77 1138;1704497122302055675023 -77 1139;-215209289807985464063 \
    -77 1140;629930494940955238785 -77 1141;-196701206645099807579 -77 1142;101502259371674940869\
    9 -76 1143;906920917903276617365 -77 1144;1168452344479681885169 -77 1145;-2563296484097092974\
    105 -76 1146;-5140887815036042760369 -77 1147;-1798521347507232970427 -76 1148;-22703900682028\
    2092469 -77 1149;-479118451125581133645 -77 1150;1122017393895709944237 -76 1151;1381568553458\
    312191073 -77 1152;2509592452504567046887 -77 1153;-29504252936310406777 -70 1154;-33239930658\
    20685345859 -77 1155;-457542713454727684841 -76 1156;-287938389827591425577 -76 1157;181932222\
    956667673763 -76 1158;3011231424148359207199 -77 1159;197896201039750450725 -77 1160;183007358\
    4994616768791 -77 1161;-13468084551910687843998488603 -100 1162;62646649710758758503559243889 \
    -103 1163;-199090925273109707608275716125 -103 1164;-39986605447596247861014652439 -101 1165;5\
    37754355502342183831724355855 -103 1166;197396338105134006704278207897 -103 1167;-564442463107\
    17764314483315939 -103 1168;-138523766353093236282599350551 -102 1169;-984423704276334674343 -\
    77 1170;671818618909681510265 -76 1171;475192369588324793173 -74 1172;-563037983730240998093 -\
    76 1173;-2031104169936901531689 -77 1174;-867091351069553890393 -77 1175;83539225455178584489 \
    -75 1176;-468828546488421920377 -76 1177;26306993348587739039 -74 1178;-110916103303583098645\
    5 -77 1179;3313293692448774197647 -77 1180;-212669899824477333859 -77 1181;-255907275837734505\
    9797 -77 1182;-2652545652098897258607 -77 1183;656235485684634753673 -76 1184;3533321711324822\
    866343 -77 1185;-180202523108486717857 -76 1186;1968230859081982815847 -77 1187;93754562122814\
    7351683 -77 1188;235831790828957881727 -77 1189;-734394498043994658959 -77 1190;-2915024867185\
    21403181 -77 1191;-41298074618920557689 -73 1192;663066849469132056749 -76 1193;-1130355779350\
    729755481 -76 1194"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (6 : Fin 265) 198 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (6 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (6 : Fin 265)) 81129638414606681695789005144064 true
    198 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "844178161093396492579 -77 1195;96\
    9319669212397202747 -77 1196;-758065217952380779639 -77 1197"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (6 : Fin 265) 262 3 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (6 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (6 : Fin 265)) 81129638414606681695789005144064 true
    262 3 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "663066849469132056749 -76 8322284;-41\
    298074618920557689 -73 8322283;-734394498043994658959 -77 8322281;235831790828957881727 -7\
    7 8322280;937545621228147351683 -77 8322279;-758065217952380779639 -77 8322183;96931966921\
    2397202747 -77 8322120;844178161093396492579 -77 8322119;-1130355779350729755481 -76 83220\
    87;-291502486718521403181 -77 8322055;-2652545652098897258607 -77 8321260;-255907275837734\
    5059797 -77 8321259;-212669899824477333859 -77 8321257;3313293692448774197647 -77 8321256;\
    -1109161033035830986455 -77 8321255;1968230859081982815847 -77 8321159;-180202523108486717\
    857 -76 8321096;3533321711324822866343 -77 8321095;656235485684634753673 -76 8321063;-8670\
    91351069553890393 -77 8320076;-2031104169936901531689 -77 8320075;26306993348587739039 -7\
    4 8320073;-468828546488421920377 -76 8320072;83539225455178584489 -75 8320071;475192369588\
    324793173 -74 8320068;671818618909681510265 -76 8320067;-984423704276334674343 -77 8320066\
    \x3b-563037983730240998093 -76 8320002;537754355502342183831724355855 -103 8319052;-399866\
    05447596247861014652439 -101 8319051;-138523766353093236282599350551 -102 8319049;-5644424\
    6310717764314483315939 -103 8319048;197396338105134006704278207897 -103 8319047;-199090925\
    273109707608275716125 -103 8319044;62646649710758758503559243889 -103 8319043;-13468084551\
    910687843998488603 -100 8319042;-287938389827591425577 -76 8123500;181932222956667673763 -\
    76 8123499;1830073584994616768791 -77 8123497;197896201039750450725 -77 8123495;3011231424\
    148359207199 -77 8123494;-3323993065820685345859 -77 8123492;2509592452504567046887 -77 81\
    23491;-597604586383070585621 -76 8123468;703511200440356173773 -77 8123467;123340259539056\
    9480683 -77 8123465;996202974145323090229 -76 8123463;-1214594360640963879925 -77 8123462;\
    -85856107445014804093 -74 8123460;-3018608327858659898529 -77 8123459;19333231239388834703\
    39 -77 8123458;-457542713454727684841 -76 8123395;14019738194548023483 -71 8123394;-179852\
    1347507232970427 -76 8122476;-227039006820282092469 -77 8122475;1381568553458312191073 -7\
    7 8122473;1122017393895709944237 -76 8122471;-479118451125581133645 -77 8122470;-514088781\
    5036042760369 -77 8122468;1168452344479681885169 -77 8122467;1411639593276673501381 -77 81\
    22444;-1871270007519207357 -77 8122443;-705785007269478796009 -76 8122441;4288955709043545\
    500061 -77 8122439;-4395827792665335452455 -77 8122438;2114055736495994907597 -76 8122436;\
    -4280985149058566494635 -77 8122435;614055717648924022693 -76 8122434;62993049494095523878\
    5 -77 8057964;-196701206645099807579 -77 8057963;906920917903276617365 -77 8057961;1015022\
    593716749408699 -76 8057959;1704497122302055675023 -77 8057956;-906387179181051516369 -77 \
    8057955;873647831679669230133 -76 8057932;-233512055607137814129 -77 8057931;-249622783206\
    409441779 -77 8057929;-119233672796263784089 -74 8057927;-993662757203100135977 -76 805792\
    4;197904778516609441097 -75 8057923;-2155634817867375432749 -77 8057922;-21520928980798546\
    4063 -77 8057859;8792663636500203065 -71 8057858;-3632310818127322517703 -77 8056940;32410\
    57543638546330193 -76 8056939;12302617989489266526277 -77 8056937;-3899480092657631231249 \
    -77 8056935;-292782308794989119337 -75 8056932;836846447334460899663 -75 8056931;-10711849\
    353019044964729 -77 8056908;-205937855946599788069 -76 8056907;7075919092857698685795 -77 \
    8056905;550006948476303533781 -75 8056903;-3279315063714091536817 -77 8056900;-33253275405\
    62947402367 -76 8056899;193408655951443655689 -75 8056898;820777173986027115943 -77 799239\
    6;756009683466481085695 -77 7992395;7392960034653247282037 -77 7992393;2918027013774387863\
    733 -77 7992390;923524811239357992879 -76 7992388;235942150933484082777 -75 7992387;-12478\
    26669324830745157 -77 7992386;122065683139643574485 -76 7992322;82481727627522537591776458\
    281 -102 7991372;-98029048167595871600166243021 -101 7991371;62569313625214228785217845174\
    3 -103 7991369;119540189677240437864419632285 -102 7991366;-19878853655813971998380946127\
    5 -103 7991364;305216438849952845556950171101 -102 7991363;-21264886943147983987408193319\
    3 -103 7991362;-1854651178221411229823 -77 7926860;-3434840423247636674855 -77 7926859;-53\
    1395134629146681043 -76 7926857;-1597309785373593565423 -75 7926852;-34625034426642176181 \
    -75 7926851;-323815298495755179327 -76 7926850;-2599251361054613503435 -77 7926786;-645169\
    444212470691141 -74 7925836;-290807427200824834557 -77 7925835;2603208367239738034475 -76 \
    7925833;10996378317184589913 -73 7925828;-2540415968443950023687 -77 7925827;-453575542333\
    639468961 -77 7925826;549765873055114685177 -77 7337036;-289972995428884310719 -74 7337035\
    \x3b-758065217952380779639 -77 7337033;1395758709271685666351 -77 7337032;1311752470835428\
    142781 -77 7337031;9502094031614055501 -73 7337030;-731587278722568698783 -75 7337029;-734\
    394498043994658959 -77 7337028;-312605772180448771831 -77 7337027;461684884317443473207 -7\
    7 7337026;-32531389786458585659 -72 7336962;-4157668322381040751899 -77 7336012;-278501425\
    7468986930985 -76 7336011;1968230859081982815847 -77 7336009;-259918000417609294491 -76 73\
    36008;4427565078897209324267 -77 7336007;900980270267947568239 -76 7336006;-16305998266879\
    49009425 -77 7336005;-212669899824477333859 -77 7336004;598314183921955729745 -75 7336003;\
    -323581445206061941515 -75 7336002;2834769794094081972681 -77 7271500;-1180091513529201711\
    141 -77 7271499;26306993348587739039 -74 7271497;-3087241239410753587265 -77 7271496;10863\
    69488540789912709 -75 7271495;3397361801190246084227 -77 7271493;475192369588324793173 -7\
    4 7271492;715641834749725161287 -75 7271491;-653071847728788138141 -77 7271490;-6775780475\
    90937679661 -76 7271426;979394268109772358805980300469 -103 7270476;-679550582350967046132\
    87923239 -101 7270475;-138523766353093236282599350551 -102 7270473;50060884704836295349947\
    643973 -102 7270472;796676672024816964070971858373 -103 7270471;25645688707910138210139259\
    191 -101 7270469;-199090925273109707608275716125 -103 7270468;-138549155185656584847275217\
    697 -103 7270467;-419153762983282773184230918143 -103 7270466;-602944480141122835295 -75 7\
    074924;-9404763718201439791 -71 7074923;1830073584994616768791 -77 7074921;354375417592872\
    960369 -76 7074919;3092241437291223917141 -77 7074918;-771457868637260544729 -75 7074917;-\
    3323993065820685345859 -77 7074916;910940947600499392391 -76 7074915;-4690271303759266050\
    1 -76 7074892;-1806303754112206157099 -77 7074891;1233402595390569480683 -77 7074889;90340\
    0188293867785991 -77 7074887;-360339034556422061697 -76 7074886;-513682433956926532839 -7\
    7 7074885;-85856107445014804093 -74 7074884;-553442581736982816089 -74 7074883;50554371050\
    5379684309 -77 7074882;-1056566255429500351583 -77 7074819;2607803516547378981981 -77 7074\
    818;-6082892532857065011543 -77 7073900;-597467329866416645021 -74 7073899;138156855345831\
    2191073 -77 7073897;1493631009710847471831 -75 7073895;3513570641845628122165 -77 7073894;\
    -1202218912445893959659 -76 7073893;-5140887815036042760369 -77 7073892;105174293775808459\
    8021 -75 7073891;-2553993223355555669901 -77 7073865;6508773746213996875171 -77 7073863;-4\
    747569179386534114051 -77 7073862;-2641876279670547991389 -77 7073861;-3139885566645694726\
    85 -73 7073859;693638951226200499601 -75 7073858;2408069788803260242797 -77 7009388;377302\
    939436494447337 -76 7009387;906920917903276617365 -77 7009385;4359995499109680202845 -77 7\
    009383;-620127730368563111449 -76 7009381;1704497122302055675023 -77 7009380;-134275058385\
    094383493 -76 7009379;4167250162314665117735 -77 7009356;-1757831868127465752315 -76 70093\
    55;-249622783206409441779 -77 7009353;393520193542193062371 -77 7009351;724821593505977814\
    999 -77 7009349;-993662757203100135977 -76 7009348;605303728318039236795 -77 7009347;12427\
    7127553603927589 -75 7009346;4724412794993315441 -77 7009283;-2192795036122926941019 -77 7\
    009282;-1823382962610443271069 -75 7008364;1331994810840312230405 -76 7008363;123026179894\
    89266526277 -77 7008361;5828946125806500665947 -77 7008359;2199550459519667374565 -76 7008\
    357;-292782308794989119337 -75 7008356;2457572477665284846779 -75 7008355;-234747641085848\
    2637425 -76 7008329;603386176893370417799 -73 7008327;-14665384180384495522577 -77 7008325\
    \x3b-61329394983977634517 -72 7008323;6884952532165236258223 -77 7008322;-7763678258831494\
    28321 -77 6812748;-207376846191043195341 -74 6812747;106609760014822115901 -75 6812744;233\
    787154871015825101 -76 6812743;1206372531603642199489 -76 6812742;-731587278722568698783 -\
    75 6812740;-274218781504703326779 -76 6812739;-118965184227675969619 -75 6812738;-74950198\
    6448153337907 -77 6812674;-52017300778137145205 -72 6811720;-2116712388988242344249 -77 68\
    11719;122372392291656407283 -75 6811718;-1630599826687949009425 -77 6811716;-9200369567609\
    51278667 -77 6811715;-185164747788416779605 -77 6811714;1850930572581817931537 -76 6741004\
    \x3b-2149584146433909746511 -77 6741003;212753164101924955137 -75 6741000;2507075657714028\
    32055 -73 6740999;3397361801190246084227 -77 6740996;-3579376995646771299 -71 6740994;7594\
    65050589768812309 -76 6740993;165675928273773268101 -76 6740992;59820592832782052998863454\
    8499 -103 6736907;121851630692420282589400141819 -101 6736903;2564568870791013821013925919\
    1 -101 6736900;-100597902448207671675417230793 -102 6736897;-31140908656799727043224300931\
    9 -103 6736896;7392960034653247282037 -77 3012715;168254233693430570583921203119 -102 3012\
    713;-88024722559383720155974810191 -101 3012712;10308569973584832785562011977 -97 3012710;\
    9233513873038339989573172559 -97 3012709;-133529090013420530499752187603 -103 3012708;-412\
    022865947959394528281265503 -103 3012707;923524811239357992879 -76 3012675;-12193823087740\
    863301150183015 -100 3012643;625693136252142287852178451743 -103 3010667;10168060860191083\
    7852783752745 -102 3010665;-71110654252839231627018308301 -101 3010664;-822742189195531175\
    4185202531 -102 3010662;-1128427510517861120975 -77 3010661;32664262198778732284697581922\
    9 -102 3010660;351229289722383167892170160247 -103 3010659;-19878853655813971998380946127\
    5 -103 3010627;-531395134629146681043 -76 2947179;-101857711754598431590602585515 -103 294\
    7177;-285536372440473623545961614725 -103 2947176;-382545530277476749943543048417 -103 294\
    7173;299258347437671094266308801059 -103 2947172;745139493712066557523920072775 -104 29471\
    71;-958014184165706393515463875311 -103 2947107;2603208367239738034475 -76 2943083;-645169\
    444212470691141 -74 2943081;-290807427200824834557 -77 2943080;-2540415968443950023687 -7\
    7 2943076;-453575542333639468961 -77 2943075;10996378317184589913 -73 2943011;510854634145\
    995470013 -77 2619499;-917950570454654245013 -76 2619496;-55297456920960174013 -73 2619494\
    \x3b-771457868637260544729 -75 2619492;-687710557303568262105 -77 2619491;-108900575999677\
    8394467 -77 2619435;2151179192755773145 -68 2619432;493916291528119756531 -77 2619431;-313\
    726869319070291359 -74 2619430;-513682433956926532839 -77 2619428;-387603288639311903021 -\
    75 2619427;1710540272096305479069 -77 2619426;-713889706716751893015 -76 2619425;186524462\
    5525984999425 -76 2615403;-2485849837842599070689 -77 2615400;1996344546485604627905 -76 2\
    615399;-4552699632111051067699 -77 2615398;-1202218912445893959659 -76 2615396;30385194065\
    52656506915 -77 2615395;2400064406026473344475 -77 2615339;-19953615641353684213 -70 26153\
    36;-87935346680299665399 -75 2615335;-22296887356062845251 -74 2615334;-264187627967054799\
    1389 -77 2615332;-4970943230566534883519 -77 2615331;773222184803476976509 -76 2615329;444\
    534823465576251003 -75 2487371;2329950311676181385447 -77 2487368;951307085518088702253 -7\
    7 2487366;-620127730368563111449 -76 2487364;13745856412686173719 -73 2487363;637837062410\
    862749383 -77 2487362;2419954498955326657469 -77 2487307;1347389575912303335083 -77 248730\
    4;-3282151680647793690501 -77 2487302;724821593505977814999 -77 2487300;-27555255088589399\
    37179 -77 2487299;-186315385748398527593 -77 2487298;2652743328081791143105 -77 2487296;-3\
    661221032314450566573 -77 2479179;2432106554616032974299 -75 2479176;-47726568319955852494\
    7 -74 2479174;2199550459519667374565 -76 2479172;405181507582705986779 -73 2479170;-264755\
    640388904748979 -75 2479115;3045871640540129478117 -75 2479112;-2158729906939302893335 -7\
    6 2479110;-14665384180384495522577 -77 2479108;7967429505352702037007 -77 2479106;61113179\
    08359461635467 -77 2479104;372675021968623142994585862351 -102 522279;-1007084603169925020\
    90594335311 -101 522278;9233513873038339989573172559 -97 522276;-3107982922485689296351148\
    63115 -103 522274;-328282635700666356228521493855 -103 522273;-3807771550691001105863 -77 \
    514088;572171240281710036427 -77 514087;1604461307213106153795 -77 514086;-112842751051786\
    1120975 -77 514084;159637504352886060551 -75 514082;4201219671620898006605 -76 514081;2260\
    5821932102016519661865557 -103 260135;-55028133615045535611705200005 -103 260134;-46084520\
    483895716886964696125 -99 260131;308552934343002485378287874595 -103 260130;83206300102355\
    0713150925090887 -104 260129;-95924554400216371375 -76 27021868426887168;65636127314642405\
    02213 -77 27021868426858496;375141989837017595339 -76 27021868426854912;884404069279307974\
    273 -74 27021868426854464;-3904566204567157144285 -77 27021868426854401;-40591093385834499\
    97831 -77 27021868424790016;-189572581681126232843 -75 27021868424761344;-8264713469894759\
    7259 -76 27021868424757760;-1338439906176677148363 -76 27021868424757312;-1384015335376441\
    172849 -75 27021868424757249;-989999047385943581043 -76 27021868420595712;1482376882358298\
    774737 -76 27021868420567040;-605285392323111341115 -77 27021868420563456;-345048605753768\
    729923 -77 27021868420563008;1368355950121826994405 -75 27021868420562952;1353379959214906\
    913087 -77 27021868418498560;2240403860701989690775 -77 27021868418469888;1990439947978779\
    05625 -74 27021868418465856;-308936463644552819657 -76 27021868418465793;-2106227181741722\
    399585 -77 27021868416372736;-24792583464742812547 -74 27021868416369152;15671471243894600\
    62423 -77 27021868416368704;3512956716317493065061 -77 27021868416368641"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 6 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ)
    orbit (6 : Fin 265) 6 259 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (6 : Fin 265)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (6 : Fin 265) 6 64 195 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (6 : Fin
      265) 70 64 131 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (6 : Fin
      265) 134 64 67 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (6 : Fin
      265) 198 64 3 (by decide)]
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

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows006Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows007Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 7 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "30089072927387 -50 680;278412\
    2183052607366201 -76 681;4340462927249 -49 684;-5845790300160269149427 -77 685;17692530012\
    01044204835 -75 686;-3514644858465 -47 689;-2125133757533872792789 -76 690;45259517724821 \
    -51 687;1863068048597577679031 -76 688;266651901683 -51 693;-30733389340523 -50 694;158798\
    99160177 -49 691;-32957355564763 -51 692;24879974054691 -51 695;24321242896863 -51 696;642\
    5706701829 -51 699;-434741898351 -47 700;30975582914905 -51 697;11622264586631 -51 698;-22\
    9626756795257 -51 701;-3306465652008255550089 -77 703;1386052502451695370815 -77 702;39944\
    25578750106124257 -77 704;1981345486638727343109 -76 705;-2025951702077543731663 -77 707;4\
    865070918457143641097 -77 706;1779942051617947744393 -76 708;40623474318501 -50 744;-11686\
    929630019 -50 745;-27987222494587 -50 742;-39815492541671 -50 743;37958047208345 -50 746;-\
    49527076478923 -51 747;32821610982079 -51 750;-38520906605213 -51 751;110195529631 -46 748\
    \x3b-2355441108691 -47 749;147222214516245 -51 752;-12600908139355 -51 754;-2815511382243 \
    -48 753;5607610329595 -51 755;-7344554965889 -49 756;-43282376428221 -51 758;1092433769450\
    5 -49 757;18993383947603 -50 759;-18229789681415 -50 761;16942196724347 -51 760;-826727837\
    079 -46 762;15381759828621 -50 764;-1864143171739 -47 763;-35486513654391 -51 765;-1621899\
    4243555 -49 766;-2366428751721 -49 768;-26137586667299 -50 767;5762778078283 -50 769;-5782\
    65376901 -47 770;3608303647875 -51 772;2083781326495 -50 771;10675270473785 -51 773;153585\
    01274829 -50 774;-17122672337521 -51 711;15759208933257 -50 712;1772954664577 -50 709;2726\
    7833106941 -51 710"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (7 : Fin 265) 7 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (7 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (7 : Fin 265)) 81129638414606681695789005144064 true 7
    64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "2963764792167 -51 713;1743445\
    3901853 -50 714;-48874530782353 -51 717;-52717694071615 -51 718;47588896447169 -51 715;-10\
    3509093127659 -51 716;-9303288305651 -50 719;10651696533087 -51 721;8873082119987 -50 720;\
    1330430527375 -50 722;50600246289735 -51 723;17799157623085 -51 725;11172891133871 -49 724\
    \x3b-7597481638961 -51 726;-16394212827653 -50 728;21401611150329 -50 727;6823165704939 -5\
    1 729;19943616592975 -51 731;12347614573927 -51 730;14860748620405 -51 732;18046674991717 \
    -51 733;25521827867367 -51 735;2460655223805 -51 734;-35124938805697 -51 736;-120334766000\
    7 -49 737;9646043011535 -51 739;17333657835855 -51 738;12384798746477 -51 740;-23479619861\
    65 -51 741;5638912937665332445333 -77 776;1787080731256811062619 -77 775;-4367791333225464\
    880773 -77 777;-743252812444627459793 -77 779;3097713787610475158375 -76 778;6037269232701\
    755539437 -77 781;794747106903753178793 -77 780;12762508473745 -51 783;14161792756957 -51 \
    782;-918393883807 -49 784;7103194715011 -50 785;625061620851 -50 787;-5853500464449 -51 78\
    6;4481942478939 -51 789;-3931322458811 -51 788;12473380441631 -50 791;9247556001393 -50 79\
    0;-29854189091 -48 792;-36883842337953 -51 794;1197807200921 -49 793;-7123848533601 -51 79\
    5;-1931825157163 -49 797;10485219163743 -51 796;1580286420885 -51 799;-8615274027747 -51 7\
    98;4334103394739 -50 800;7835537722959 -50 801;4490853162829 -50 803;-32817486238345 -51 8\
    02;21527579049571 -51 804;36852030942791 -51 806;1659329776289 -51 805;-25210214350003 -5\
    1 809;23226222491687 -50 810;2346113471419 -51 807"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (7 : Fin 265) 71 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (7 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (7 : Fin 265)) 81129638414606681695789005144064 true 71
    64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "52895242263937 -51 808;-71959\
    658776851 -51 811;-4191931945515 -51 812;134979546535 -51 815;16262617644969 -50 816;-1862\
    2035148235 -50 813;-29531093988505 -51 814;-80935800156285 -51 817;28419169644185 -51 819;\
    36360449178585 -51 818;51800640810229 -51 820;68393451786533 -51 821;-486535462359 -48 823\
    \x3b89470438170217 -51 822;13414066108637 -50 824;1220235187450585931417 -77 826;-44315283\
    69493680695053 -77 825;-1234798383296063162117 -77 827;-12982390574605984200887 -77 829;41\
    00783441591090648697 -77 828;-32993943396082000783 -73 830;12656027368601405941433 -77 831\
    \x3b2911342137827 -50 833;-26674821363 -46 832;-8521184418595 -51 834;6842083898449 -50 83\
    5;4835839332471 -51 837;-2617253338707 -50 836;13370011467325 -50 838;2554307645421 -48 83\
    9;14693676242553 -51 873;6472419433487 -50 872;25039140692147 -51 874;23923571613771 -51 8\
    76;-44415902724593 -51 875;32399400913075 -50 877;67311164445573 -50 878;-7906302033723 -5\
    0 880;953600608147 -50 879;4662157608869 -50 881;10276925039433 -50 882;-21166261531763 -5\
    1 884;17710975491707 -49 883;4349523806905 -50 885;13553814472217 -51 886;2892379833539 -4\
    7 888;134986854889467 -51 887;11112006084345 -49 889;5779863786691 -49 891;13424910358769 \
    -50 890;14608945073011 -50 892;54683153067767 -51 893;-1584046109893 -50 894;655032048874\
    3 -50 896;29773835087619 -51 895;-18682010362791 -51 897;-20263848392621 -51 898;-67262206\
    03845 -51 900;-541829789043 -50 899;21140706986063 -51 901;-2202413311991 -49 902;28804713\
    70643 -48 903;-43219299807155 -51 841;-98460740563797 -51 840"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (7 : Fin 265) 135 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (7 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (7 : Fin 265)) 81129638414606681695789005144064 true
    135 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "74186187351953 -50 842;125752\
    8626917 -51 844;23594786862923 -50 843;-2433616932929 -49 845;124995961676349 -51 846;-125\
    17505500843 -50 848;-23581063911121 -51 847;12006560398825 -51 849;9401056535869 -50 850;-\
    13365134564029 -51 852;32383052694723 -51 851;11870357768417 -51 853;-1133372643095 -48 85\
    4;-62559021815 -46 856;-578482626975 -50 855;550594178393 -50 857;2226471599059 -50 859;20\
    273773916873 -51 858;86696311071409 -51 860;58854183623117 -51 861;8404705694605 -48 862;-\
    2289427250157 -49 864;-31952562756403 -51 863;-7106035757407 -51 865;-477450321801 -48 866\
    \x3b5767230389735 -50 868;5843786507225 -50 867;8505767338495 -51 869;3744917772677 -49 87\
    0;-6862492287953 -51 871;-2055614705834946476563 -76 905;480647022148966187587 -73 904;-93\
    1056245677020425799 -74 906;529357600703093601229 -77 908;-1125993321400330350387 -76 907;\
    242463141254377133191 -74 910;2852534774099619719347 -77 909;-7431164161536479284471 -77 9\
    11;-36464369575523 -51 913;-27983133844587 -51 912;-2554916423921 -48 914;-1620907687491 -\
    50 915;-38277308027081 -51 917;-262014893773 -49 916;-21916517646857 -51 919;-252648651742\
    19 -51 918;-3335145916715 -48 920;-41112319118707 -51 922;34272202771705 -51 921;112281457\
    79233 -51 923;-21367566021577 -51 925;24199864385049 -51 924;17145537913877 -51 926;467646\
    3686649 -50 928;8438127857195 -49 927;409318218823 -51 929;-6173232356197 -50 931;-4004678\
    343187 -51 930;-8059465108521 -50 932;-562177929245 -49 933;-404251061381 -50 935;12287068\
    209757 -51 934;-3754454271919 -51 936;-271768489647 -47 938"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (7 : Fin 265) 199 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (7 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (7 : Fin 265)) 81129638414606681695789005144064 true
    199 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "4701043994415 -50 937;72349070236\
    91 -51 939"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (7 : Fin 265) 263 2 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (7 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (7 : Fin 265)) 81129638414606681695789005144064 true
    263 2 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-404251061381 -50 27025925367402496;1\
    2287068209757 -51 27025925365305344;-8059465108521 -50 27025925363208192;-6173232356197 -5\
    0 27025925361111040;-4004678343187 -51 27025925359013888;7234907023691 -51 270259252247961\
    60;-271768489647 -47 27025925092675584;4701043994415 -50 27025925090578432;-3754454271919 \
    -51 27025925023469568;-562177929245 -49 27025924956360704;-21367566021577 -51 270259232199\
    18848;24199864385049 -51 27025923217821696;11228145779233 -51 27025923215724544;-411123191\
    18707 -51 27025923213627392;34272202771705 -51 27025923211530240;409318218823 -51 27025923\
    077312512;4676463686649 -50 27025922945191936;8438127857195 -49 27025922943094784;17145537\
    913877 -51 27025922875985920;-38277308027081 -51 27025920804028416;-262014893773 -49 27025\
    920801931264;-3335145916715 -48 27025920799834112;-21916517646857 -51 27025920797708288;-2\
    5264865174219 -51 27025920795611136;-2554916423921 -48 27025920791445504;-36464369575523 -\
    51 27025920789348352;-27983133844587 -51 27025920787251200;-1620907687491 -50 270259206530\
    33472;-7431164161536479284471 -77 27025918652350464;529357600703093601229 -77 270259186523\
    17760;242463141254377133191 -74 27025918650220552;-931056245677020425799 -74 2702591864396\
    1856;-1125993321400330350387 -76 27025918643929152;-2055614705834946476563 -76 27025918641\
    864704;2852534774099619719347 -77 27025918641831944;480647022148966187587 -73 270259186397\
    34848;-541829789043 -50 27025714712707072;-6726220603845 -51 27025714710609920;28804713706\
    43 -48 27025714708512768;-2202413311991 -49 27025714704318464;21140706986063 -51 270257147\
    02221312;-18682010362791 -51 27025714700124160;29773835087619 -51 27025714698027008;576723\
    0389735 -50 27025714645598208;5843786507225 -50 27025714643501056;-6862492287953 -51 27025\
    714641403904;3744917772677 -49 27025714637209600;8505767338495 -51 27025714635112448;-7106\
    035757407 -51 27025714633015296;1971465988429 -50 27025714630918144;-31952562756403 -51 27\
    025714628820992;-20263848392621 -51 27025714496700416;-477450321801 -48 27025714494603264;\
    13424910358769 -50 27025712565223424;5779863786691 -49 27025712563126272;-1584046109893 -5\
    0 27025712561029120;54683153067767 -51 27025712556834816;14608945073011 -50 27025712554737\
    664;11112006084345 -49 27025712552640512;134986854889467 -51 27025712550543360;35845294377\
    479 -50 27025712493920256;39563978769995 -50 27025712489725952;86696311071409 -51 27025712\
    487628800;22688688497665 -50 27025712483434496;-578482626975 -50 27025712481337344;1771097\
    5491707 -49 27025645993230336;-21166261531763 -51 27025645991133184;13553814472217 -51 270\
    25645989036032;4349523806905 -50 27025645984841728;4662157608869 -50 27025645980647424;953\
    600608147 -50 27025645978550272;-13365134564029 -51 27025645926121472;32383052694723 -51 2\
    7025645924024320;-1133372643095 -48 27025645921927168;11870357768417 -51 27025645917732864\
    \x3b12006560398825 -51 27025645913538560;-10211903767283 -49 27025645911441408;-2358106391\
    1121 -51 27025645909344256;10276925039433 -50 27025645777223680;9401056535869 -50 27025645\
    775126528;-44415902724593 -51 27025643845746688;23923571613771 -51 27025643843616832;67311\
    164445573 -50 27025643841552384;32399400913075 -50 27025643837325376;25039140692147 -51 27\
    025643833163776;6472419433487 -50 27025643831066624;63126745151633 -50 27025643774410816;1\
    4980843892413 -48 27025643763957760;18727552997065 -50 27025643763925056;-98460740563797 -\
    51 27025643761827904;4490853162829 -50 27025439767691264;-32817486238345 -51 2702543976559\
    4112;36852030942791 -51 27025439761399808;1659329776289 -51 27025439759302656;215275790495\
    71 -51 27025439757205504;4334103394739 -50 27025439755108352;1580286420885 -51 27025439753\
    011200;-8615274027747 -51 27025439750914048;7835537722959 -50 27025439616696320;-446111429\
    66605 -51 27025437613916160;15276447967427 -51 27025437611819008;-7123848533601 -51 270254\
    37609721856;-29854189091 -48 27025437607624704;12473380441631 -50 27025437605527552;924755\
    6001393 -50 27025437603430400;625061620851 -50 27025358029094912;4481942478939 -51 2702535\
    8026997760;-5853500464449 -51 27025358022803456;-3931322458811 -51 27025358020706304;-9183\
    93883807 -49 27025358016512000;7103194715011 -50 27025358012317696;12762508473745 -51 2702\
    5358010220544;14161792756957 -51 27025358008123392;2554307645421 -48 27023655273791488;483\
    5839332471 -51 27023655271694336;-2617253338707 -50 27023655269597184;13370011467325 -50 2\
    7023655265402880;2911342137827 -50 27023655263305728;-26674821363 -46 27023655261208576;-8\
    521184418595 -51 27023655194099712;6842083898449 -50 27023655126990848;1265602736860140594\
    1433 -77 27023650978824192;-12982390574605984200887 -77 27023650976698368;4100783441591090\
    648697 -77 27023650974601216;1220235187450585931417 -77 27023650968338432;-443152836949368\
    0695053 -77 27023650966241280;-32993943396082000783 -73 27023650907492352;-123479838329606\
    3162117 -77 27023650899132416;-4367791333225464880773 -77 27023646549606912;13235041050642\
    82019911 -75 27023646545412608;5638912937665332445333 -77 27023646541218304;69901746821247\
    03495543 -77 27023646537024000;1787080731256811062619 -77 27023646532829696;1341406610863\
    7 -50 27023586554314752;-486535462359 -48 27023586552217600;89470438170217 -51 27023586550\
    120448;28419169644185 -51 27023586543828992;36360449178585 -51 27023586541731840;600970462\
    98381 -50 27023586407514112;-80935800156285 -51 27023577964380160;16262617644969 -50 27023\
    577962283008;-29531093988505 -51 27023577960185856;23226222491687 -50 27023577953894400;52\
    895242263937 -51 27023577951797248;-4191931945515 -51 27023577817579520;15358501274829 -5\
    0 27023242956931072;2083781326495 -50 27023242952736768;3570893530415 -49 2702324294854246\
    4;5762778078283 -50 27023242946445312;-26137586667299 -50 27023242944348160;-234796198616\
    5 -51 27023242822713344;9646043011535 -51 27023242818519040;12384798746477 -51 27023242816\
    421888;17333657835855 -51 27023242814324736;-35124938805697 -51 27023242812227584;68038668\
    30067 -51 27023242810130432;-1203347660007 -49 27023242808033280;2460655223805 -51 2702324\
    2805936128;-16218994243555 -49 27023234366996480;-1864143171739 -47 27023234362802176;-354\
    86513654391 -51 27023234360705024;15381759828621 -50 27023234358607872;-826727837079 -46 2\
    7023234356510720;16942196724347 -51 27023234354413568;18046674991717 -51 27023234232778752\
    \x3b19943616592975 -51 27023234228584448;14860748620405 -51 27023234226487296;123476145739\
    27 -51 27023234224390144;6823165704939 -51 27023234222292992;-8656000627267 -48 2702323422\
    0195840;21401611150329 -50 27023234216001536;10924337694505 -49 27023103303385088;18993383\
    947603 -50 27023103299190784;-43282376428221 -51 27023103294996480;5607610329595 -51 27023\
    103292899328;-7344554965889 -49 27023103290802176;-2815511382243 -48 27023103288705024;177\
    99157623085 -51 27023103169167360;-7597481638961 -51 27023103164973056;11172891133871 -49 \
    27023103160778752;1330430527375 -50 27023103158681600;50600246289735 -51 27023103156584448\
    \x3b-487302901567 -49 27023103154487296;8873082119987 -50 27023103150292992;-235544110869\
    1 -47 27023086123515904;147222214516245 -51 27023086119321600;-38520906605213 -51 27023086\
    115098624;-49527076478923 -51 27023086113030144;-39815492541671 -50 27023086108835840;-527\
    17694071615 -51 27023085989269504;17434453901853 -50 27023085978812416;-9303288305651 -50 \
    27023085978783744;2036139651619 -49 27023085974618112;-103509093127659 -51 270230859745894\
    40;27267833106941 -51 27023085970395136;1533932401158351757123 -77 27022143304794112;48650\
    70918457143641097 -77 27022143302696960;3994425578750106124257 -77 27022143300599808;65622\
    5321269199136129 -77 27022143296405504;1386052502451695370815 -77 27022143294308352;-22962\
    6756795257 -51 27022126127022080;-434741898351 -47 27022126124896256;11622264586631 -51 27\
    022126122799104;24321242896863 -51 27022126120730624;-30733389340523 -50 27022126116536320\
    \x3b-32957355564763 -51 27022126114439168;-2125133757533872792789 -76 27021868426887168;18\
    63068048597577679031 -76 27021868424790016;1231221704643907669913 -77 27021868420595712;27\
    84122183052607366201 -76 27021868416401408;-3514644858465 -47 22518131358441472;6425706701\
    829 -51 22518131358437888;-48874530782353 -51 22518131358437440;32821610982079 -51 2251813\
    1358437384;134979546535 -51 22518131358437377;45259517724821 -51 22518131356344320;3097558\
    2914905 -51 22518131356340736;47588896447169 -51 22518131356340288;110195529631 -46 225181\
    31356340232;-18622035148235 -50 22518131356340225;4340462927249 -49 22518131354247168;2487\
    9974054691 -51 22518131354243584;2963764792167 -51 22518131354243136;37958047208345 -50 22\
    518131354243080;-71959658776851 -51 22518131354243073;266651901683 -51 22518131352146432;6\
    4124276299481 -51 22518131352145928;-25210214350003 -51 22518131352145921;30089072927387 -\
    50 22518131350052864;15879899160177 -49 22518131350049280;1772954664577 -50 22518131350048\
    832;-27987222494587 -50 22518131350048776;2346113471419 -51 22518131350048769"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 7 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ)
    orbit (7 : Fin 265) 7 258 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (7 : Fin 265)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (7 : Fin 265) 7 64 194 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (7 : Fin
      265) 71 64 130 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (7 : Fin
      265) 135 64 66 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (7 : Fin
      265) 199 64 2 (by decide)]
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

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows007Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows008Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 8 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "59507990839255621948578178925\
    9 -102 940;370889168330000032681 -73 942;-789810721336805391305437673355 -102 943;51956567\
    3854678168024805920343 -101 944;1035993614805179724853 -76 947;-19232814590004020983486583\
    8243 -103 948;2273754694815855156537 -76 945;142658975666795603286907279979 -101 946;-4594\
    528061331224078681 -77 951;-8910662953699018830683 -77 952;-800687093148989071253 -76 949;\
    5505435703257323043895 -77 950;2776831076956868650293 -76 953;-18451624729204213137247 -7\
    7 954;-1532235022059933714337 -77 957;-1071109472644969858759 -74 958;-4275654827574817142\
    023 -77 955;2324239171545793323691 -77 956;-5785952762806170765987 -75 959;-50464192067715\
    9079444399670697 -103 961;-38097506281809207583907869939 -103 960;320218032296402712083130\
    131247 -102 962;-22041344321959459299745979605 -99 963;247313401886146070106086636309 -10\
    2 965;157330797071118129631658729079 -102 964;36035192739097041169704492653 -102 966;11483\
    038710542165708251 -77 1002;9079400937466762472297 -77 1003;-3674495764317303148165 -76 10\
    00;-664433059301174974063 -74 1001;6952321199708941980001 -77 1004;-233064831870110583168\
    3 -77 1005;1031995857267462289867 -75 1008;3943139036240474830205 -77 1009;-27375692575967\
    07818639 -77 1006;-5015805930371977576963 -77 1007;12738782386380054730457 -76 1010;-54271\
    538550608135459 -72 1012;417242725169980514663 -76 1011;-1175882321236646044085 -75 1013;-\
    4721696029858932862613 -76 1014;-9640639915544284407645 -77 1016;401919408134648017645 -7\
    7 1015;727983841362449055965 -76 1017;-3744068968980601407939 -77 1019;6254853395040138516\
    393 -76 1018;-476061448312385956337 -77 1020;1901024606649412238569 -77 1022;-563432480467\
    693911845 -74 1021;-4168318501581686045951 -76 1023;806298285339197609017 -77 1024;-204565\
    9101865336996661 -77 1026;-553320443069688391409 -73 1025;1623005666543868258411 -76 1027;\
    71078484812393744227 -77 1028;-77020028567522927833 -76 1030;1260407473613755311133 -76 10\
    29;-1140112892520864022821 -77 1031;154782664594871821745 -74 1032;-814032539898348961626\
    1 -77 969;9248387375269500228335 -76 970;-4801452949443746535719 -77 967;51786519145457370\
    653 -70 968;-5135825695675342211515 -76 971"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (8 : Fin 265) 8 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (8 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (8 : Fin 265)) 81129638414606681695789005144064 true 8
    64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-8383973827133582033437 -77 972;7\
    1605650906905153279 -72 975;-4876764104175995081349 -77 976;79058410474613948071 -77 973;-1883\
    685525436626560953 -76 974;-9255510890098993011119 -77 977;-3051075063885271919747 -77 979;335\
    8061422744713054353 -77 978;-2537931593805967842113 -77 980;1511203565251006245857 -76 981;257\
    8550754226075051569 -76 983;-1037517725059450577833 -77 982;-2987385254827761618631 -77 984;-2\
    613830630364191910233 -77 986;7043356649024668208049 -77 985;96221047442210047253 -77 987;5993\
    57370872164785959 -75 989;-286562552612257254013 -77 988;2094020112799355109437 -77 990;471421\
    0015583616264895 -77 991;3679595639181005145041 -77 993;188275756440214274273 -75 992;24907585\
    00053552069297 -77 994;-2183397112973241425907 -77 995;1871573901277581217095 -76 997;81040566\
    368206591817 -72 996;2706111491338413470491 -77 998;2054389046114324696721 -77 999;23041987237\
    8237158482538030579 -102 1034;140091893949020994205102853893 -102 1033;-4166634349386824598466\
    21992261 -103 1035;-145838646821677140236493229029 -102 1037;-145379241709101198990211038837 -\
    102 1036;954752719187996572044009977013 -103 1039;248544345051416797782491649489 -101 1038;451\
    575905543441815941 -75 1041;-29424250465403481515 -75 1040;20255640734518164105 -72 1042;46122\
    8377498464321163 -74 1043;217437137582354296747 -74 1045;378473866230119598891 -74 1044;190819\
    5452936040281295 -77 1047;-2324772067498143508537 -77 1046;2025639927545419479657 -76 1049;518\
    7835962085257136969 -77 1048;898155654643290557507 -76 1050;-55182384479082037897 -76 1052;-15\
    21634719603114560811 -77 1051;-489927064491764102201 -77 1053;569977255888490119141 -75 1055;-\
    22069983485935853905 -69 1054;197669129593199226147 -76 1057;4539651337938778523 -71 1056;2071\
    172056849237955405 -77 1058;655792423385706085267 -76 1059;-314035533337048971625 -76 1061;-58\
    0867719745116832861 -74 1060;4175050757918808542737 -77 1062;1291607752867285338083 -76 1064;-\
    2529857216337161819 -68 1063;-3837325875932728214767 -77 1067;1880582767015560092111 -77 1068;\
    4751970687302962246847 -77 1065;-509868774035030699957 -76 1066"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (8 : Fin 265) 72 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (8 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (8 : Fin 265)) 81129638414606681695789005144064 true 72
    64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-1080510148090532689037 -77 1069;\
    124276602087602823451 -77 1070;-349978024458259777585 -77 1073;-2449103651890164973873 -77 107\
    4;-3713773575652392019187 -75 1071;-13131748877082435923869 -77 1072;-139523692022652719363 -7\
    5 1075;8790129972231977833695 -77 1077;6037142134975208640407 -76 1076;-126331225286479687717 \
    -76 1078;2640439643964949069721 -74 1079;-2532009863949439369013 -77 1081;11637804987123263460\
    691 -77 1080;3200288710367044517495 -77 1082;53882205903908892830871584189 -99 1084;-689381258\
    324812644485586448265 -103 1083;-824278649659115915416416867179 -103 1085;-1856369849885064641\
    48647487301 -100 1087;-176385821602423421158016891985 -103 1086;-9995220318099166815349059537\
    5 -103 1088;1136391148225468197065913824385 -102 1089;1044440632998216766685 -75 1091;-2783460\
    063895306635685 -77 1090;830245627618123251921 -77 1092;158239287360909451261 -75 1093;-111829\
    8570651782062911 -76 1095;-16732855126638447339 -71 1094;4281542999217699319081 -77 1096;46385\
    61450430416501441 -76 1097;239211163880710071415 -73 1131;10140060785098286793223 -77 1130;-93\
    46270479273140537777 -77 1132;17066741555590462495629 -77 1134;889803025583807451875 -77 1133;\
    -10041527554411339318561 -77 1135;817213037395348216125 -74 1136;-11955720546889300137 -72 113\
    8;3114379233996636567203 -77 1137;-35993483884596180249 -72 1139;-3565103244175909815995 -77 1\
    140;321812897375829998529 -74 1142;2088717079437469079173 -75 1141;-1765001971260157709677 -7\
    7 1143;147468144886762242067 -74 1144;2653088393549244269159 -77 1146;1030748845587800912177 -\
    73 1145;-1380002856100419115459 -76 1147;5728499752658730790783 -76 1149;90404890765511526515\
    5 -77 1148;-576403481720710975281 -76 1150;3728446409205356384903 -77 1151;8978141734002961430\
    81 -77 1152;511977208044112449801 -77 1154;59156061606173683147 -73 1153;10837242019602243670\
    7 -76 1155;-1275410232218432974675 -76 1156;-788730136893017823549 -77 1158;-47868737476055180\
    1241 -76 1157;6494192790476193491687 -77 1159;-593033859815732641353 -76 1160;-736209601800844\
    096281 -76 1161;-2468074850849913491187 -77 1099;4717356767240892673111 -77 1098;1612575597390\
    7214603191 -77 1100"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (8 : Fin 265) 136 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (8 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (8 : Fin 265)) 81129638414606681695789005144064 true
    136 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-1499112324397606984237 -77 1102;\
    -4831566987500993982021 -77 1101;-2200829826500702755965 -75 1103;-6176602626310962185915 -77 \
    1104;-3395259934932588859 -66 1106;-1763945108177237148501 -76 1105;443445775512206930457 -77 \
    1107;1135449445942919793181 -77 1108;-142738751639425131139 -76 1110;354257819008596367061 -7\
    4 1109;-291481957054212325295 -77 1111;-206284491262838350307 -76 1112;-512878879717579117353\
    9 -77 1114;2709347312374652940859 -77 1113;5831210373952433078125 -77 1115;-434327769107545805\
    9103 -77 1117;4060191766894592821267 -77 1116;5810026379199746285567 -77 1118;-318208405912940\
    71721 -75 1119;-1324261606790276048189 -76 1120;99292782492506462595 -74 1122;-272199914673228\
    4505931 -77 1121;757226324801482285959 -75 1123;2459021180377389729759 -77 1124;19828532150077\
    33836077 -77 1126;990383566172735227723 -75 1125;429096644398871639789 -75 1127;81753461703616\
    4740039 -76 1128;808999872891284013541 -77 1129;-147222617931553581571136499729 -101 1163;2228\
    54627200912857244271775599 -102 1162;11831768019174402187334270001 -102 1164;66945529718695574\
    4217228124989 -103 1166;-81397421246345518648429429393 -101 1165;-4765317515981812911135761603\
    69 -103 1168;-191214535725978960435006605871 -101 1167;-2039527710686927873489456533091 -103 1\
    169;-1568506628650848871603 -77 1171;-37982514165122764769 -75 1170;1134974017085477377873 -7\
    6 1172;-2149586782523456661663 -77 1173;-2070044191419211370239 -75 1175;-21709095664269472669\
    77 -76 1174;-126366727204630332877 -72 1177;-7790111707775474014635 -77 1176;-8088312401801340\
    881553 -76 1178;-7944400835219413138843 -77 1180;484841853930968449847 -75 1179;10931046043660\
    169759 -73 1181;-4589269841554660798651 -77 1183;4909366398743500245155 -77 1182;5070659586476\
    866432463 -77 1184;249399199308473323169 -72 1186;3765123182292357620325 -77 1185;183378498064\
    1919800675 -77 1187;1957119795296702600923 -77 1189;402616152326068247565 -75 1188;90075030250\
    7791759847 -77 1190;-292379744896262342193 -77 1191;666467320228973767039 -75 1193;-2692541441\
    545583051093 -77 1192;-26757662024043783569 -75 1194;-16573960687398561969 -70 1196;-324804971\
    652964103807 -75 1195"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (8 : Fin 265) 200 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (8 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (8 : Fin 265)) 81129638414606681695789005144064 true
    200 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 256. -/
noncomputable def part256 : List (ℕ × ℚ) := packedIndices% "-2097652240356700532529 -77 1197"

theorem part256_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (8 : Fin 265) 264 1 (by decide) = part256 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (8 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (8 : Fin 265)) 81129638414606681695789005144064 true
    264 1 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192 ++ part256

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "666467320228973767039 -75 8322284;-26\
    92541441545583051093 -77 8322283;900750302507791759847 -77 8322281;1957119795296702600923 \
    -77 8322280;402616152326068247565 -75 8322279;-2097652240356700532529 -77 8322183;-1657396\
    0687398561969 -70 8322120;-324804971652964103807 -75 8322119;-26757662024043783569 -75 832\
    2087;-292379744896262342193 -77 8322055;-4589269841554660798651 -77 8321260;49093663987435\
    00245155 -77 8321259;10931046043660169759 -73 8321257;-7944400835219413138843 -77 8321256;\
    484841853930968449847 -75 8321255;1833784980641919800675 -77 8321159;24939919930847332316\
    9 -72 8321096;3765123182292357620325 -77 8321095;5070659586476866432463 -77 8321063;-20700\
    44191419211370239 -75 8320076;-2170909566426947266977 -76 8320075;-8088312401801340881553 \
    -76 8320073;-126366727204630332877 -72 8320072;-7790111707775474014635 -77 8320071;1134974\
    017085477377873 -76 8320068;-1568506628650848871603 -77 8320067;-37982514165122764769 -75 \
    8320066;-2149586782523456661663 -77 8320002;669455297186955744217228124989 -103 8319052;-8\
    1397421246345518648429429393 -101 8319051;-2039527710686927873489456533091 -103 8319049;-4\
    76531751598181291113576160369 -103 8319048;-191214535725978960435006605871 -101 8319047;11\
    831768019174402187334270001 -102 8319044;-147222617931553581571136499729 -101 8319043;2228\
    54627200912857244271775599 -102 8319042;-478687374760551801241 -76 8123500;-78873013689301\
    7823549 -77 8123499;-736209601800844096281 -76 8123497;-593033859815732641353 -76 8123495;\
    6494192790476193491687 -77 8123494;108372420196022436707 -76 8123492;59156061606173683147 \
    -73 8123491;1982853215007733836077 -77 8123468;990383566172735227723 -75 8123467;808999872\
    891284013541 -77 8123465;817534617036164740039 -76 8123463;429096644398871639789 -75 81234\
    62;757226324801482285959 -75 8123460;1306319467984164150561 -77 8123459;-27219991467322845\
    05931 -77 8123458;-1275410232218432974675 -76 8123395;2459021180377389729759 -77 8123394;9\
    04048907655115265155 -77 8122476;5728499752658730790783 -76 8122475;897814173400296143081 \
    -77 8122473;3728446409205356384903 -77 8122471;-576403481720710975281 -76 8122470;-1380002\
    856100419115459 -76 8122468;1030748845587800912177 -73 8122467;-4343277691075458059103 -7\
    7 8122444;4060191766894592821267 -77 8122443;-1324261606790276048189 -76 8122441;-31820840\
    591294071721 -75 8122439;5810026379199746285567 -77 8122438;5831210373952433078125 -77 812\
    2436;-618925100906636726095 -75 8122435;2709347312374652940859 -77 8122434;208871707943746\
    9079173 -75 8057964;321812897375829998529 -74 8057963;147468144886762242067 -74 8057961;-1\
    765001971260157709677 -77 8057959;-35993483884596180249 -72 8057956;311437923399663656720\
    3 -77 8057955;-142738751639425131139 -76 8057932;354257819008596367061 -74 8057931;-206284\
    491262838350307 -76 8057929;-291481957054212325295 -77 8057927;443445775512206930457 -77 8\
    057924;-229252356382574987113 -72 8057923;-1763945108177237148501 -76 8057922;-35651032441\
    75909815995 -77 8057859;1135449445942919793181 -77 8057858;889803025583807451875 -77 80569\
    40;17066741555590462495629 -77 8056939;817213037395348216125 -74 8056937;-1004152755441133\
    9318561 -77 8056935;-9346270479273140537777 -77 8056932;10140060785098286793223 -77 805693\
    1;-1499112324397606984237 -77 8056908;-4831566987500993982021 -77 8056907;-617660262631096\
    2185915 -77 8056905;-2200829826500702755965 -75 8056903;16125755973907214603191 -77 805690\
    0;1359303771241447651453 -77 8056899;4717356767240892673111 -77 8056898;-11182985706517820\
    62911 -76 7992396;-16732855126638447339 -71 7992395;4638561450430416501441 -76 7992393;428\
    1542999217699319081 -77 7992390;830245627618123251921 -77 7992388;1044440632998216766685 -\
    75 7992387;-2783460063895306635685 -77 7992386;158239287360909451261 -75 7992322;-18563698\
    4988506464148647487301 -100 7991372;-176385821602423421158016891985 -103 7991371;113639114\
    8225468197065913824385 -102 7991369;-99952203180991668153490595375 -103 7991366;-824278649\
    659115915416416867179 -103 7991364;53882205903908892830871584189 -99 7991363;-689381258324\
    812644485586448265 -103 7991362;-2532009863949439369013 -77 7926860;1163780498712326346069\
    1 -77 7926859;3200288710367044517495 -77 7926857;-126331225286479687717 -76 7926852;879012\
    9972231977833695 -77 7926851;6037142134975208640407 -76 7926850;2640439643964949069721 -7\
    4 7926786;-2449103651890164973873 -77 7925836;-13131748877082435923869 -77 7925835;-139523\
    692022652719363 -75 7925833;124276602087602823451 -77 7925828;1880582767015560092111 -77 7\
    925827;-509868774035030699957 -76 7925826;1018899107120898562453 -76 7337036;-733948319950\
    6517713981 -77 7337035;-2097652240356700532529 -77 7337033;230874268873777372067 -76 73370\
    32;-648626695344120816639 -75 7337031;4068020109822633408461 -77 7337030;20711720568492379\
    55405 -77 7337029;900750302507791759847 -77 7337028;2352458054483101053217 -77 7337027;475\
    250573733088703933 -75 7337026;1019205101875149828341 -77 7336962;-4699634610512824874445 \
    -77 7336012;423466459892548210543 -74 7336011;1833784980641919800675 -77 7336009;256517085\
    0356276704493 -75 7336008;-1884792590107220979355 -77 7336007;2290366260992551165131 -76 7\
    336006;898155654643290557507 -76 7336005;10931046043660169759 -73 7336004;-389312098012857\
    4179529 -77 7336003;7127203377809130936357 -77 7336002;-1635169916254502776745 -75 7271500\
    \x3b-657014101506468871413 -76 7271499;-8088312401801340881553 -76 7271497;-21355398176121\
    30370769 -77 7271496;-2528720943818404380793 -75 7271495;20255640734518164105 -72 7271493;\
    1134974017085477377873 -76 7271492;237796993522918392161 -77 7271491;-1685169115763156157\
    1 -73 7271490;1540240237464257907641 -77 7271426;377778003543601463744241666931 -103 72704\
    76;-308174084201792236287069897623 -102 7270475;-2039527710686927873489456533091 -103 7270\
    473;119555241897453820232608454161 -101 7270472;28664904662718918673742521809 -100 7270471\
    \x3b-416663434938682459846621992261 -103 7270469;11831768019174402187334270001 -102 727046\
    8;-64025363484870004659734968879 -102 7270467;90736630287483462862343657373 -100 7270466;1\
    95430024713300877473 -74 7074924;-942770194028063679215 -77 7074923;-73620960180084409628\
    1 -76 7074921;26096798563754645627 -76 7074919;2677039948977664734433 -76 7074918;16230056\
    66543868258411 -76 7074917;108372420196022436707 -76 7074916;-247082190731757354131 -72 70\
    74915;5726001017562896270267 -77 7074892;1638708097118387962259 -75 7074891;80899987289128\
    4013541 -77 7074889;3689458280186654176799 -77 7074887;4422498068933900029647 -77 7074886;\
    2490758500053552069297 -77 7074885;757226324801482285959 -75 7074884;294025600529983229894\
    1 -77 7074883;-1968896120971427408839 -77 7074882;-2479741979624472205123 -77 7074819;6890\
    6016851037075963 -75 7074818;-3603410936086436029605 -77 7073900;13358024111966873820135 -\
    77 7073899;897814173400296143081 -77 7073897;70855385852258656155 -71 7073895;-29654512395\
    6399813827 -72 7073894;-476061448312385956337 -77 7073893;-1380002856100419115459 -76 7073\
    892;14500844159742545813809 -76 7073891;-4594371421167351011645 -77 7073865;83605558675007\
    75545265 -77 7073863;1976011622999775348751 -75 7073862;96221047442210047253 -77 7073861;-\
    3002389629018907144427 -77 7073859;2438175990349830287227 -75 7073858;87567877258845243343\
    37 -77 7009388;-7066136736537644419413 -77 7009387;147468144886762242067 -74 7009385;-3090\
    34288535259597747 -77 7009383;-1175882321236646044085 -75 7009381;-35993483884596180249 -7\
    2 7009380;3948864684336597596529 -77 7009379;1217906001293324960215 -75 7009356;1796544827\
    009320358655 -77 7009355;-206284491262838350307 -76 7009353;-1639433605940986971963 -76 70\
    09351;-2537931593805967842113 -77 7009349;443445775512206930457 -77 7009348;-1212383970174\
    7131842051 -77 7009347;-169828793609761242649 -77 7009346;-13008495303893775541221 -77 700\
    9283;4157856576444932284895 -77 7009282;-128937590774630316409 -72 7008364;105049402959154\
    68662917 -76 7008363;817213037395348216125 -74 7008361;15436037218348770142353 -77 7008359\
    \x3b-2330648318701105831683 -77 7008357;-9346270479273140537777 -77 7008356;48245963106888\
    87000719 -77 7008355;-12552479054884564251501 -77 7008329;-13328884117238025569453 -76 700\
    8327;-8383973827133582033437 -77 7008325;45061235433154425183611 -77 7008323;1134603121785\
    9436116695 -77 7008322;-314035533337048971625 -76 6812748;-580867719745116832861 -74 68127\
    47;1291607752867285338083 -76 6812744;-2529857216337161819 -68 6812743;4175050757918808542\
    737 -77 6812742;2071172056849237955405 -77 6812740;197669129593199226147 -76 6812739;45396\
    51337938778523 -71 6812738;655792423385706085267 -76 6812674;1084772127297898200385 -76 68\
    11720;-7171550492002693160491 -77 6811719;-489927064491764102201 -77 6811718;8981556546432\
    90557507 -76 6811716;2025639927545419479657 -76 6811715;5187835962085257136969 -77 6811714\
    \x3b217437137582354296747 -74 6741004;1908195452936040281295 -77 6741003;37847386623011959\
    8891 -74 6741000;-2324772067498143508537 -77 6740999;20255640734518164105 -72 6740996;4612\
    28377498464321163 -74 6740994;451575905543441815941 -75 6740993;-29424250465403481515 -75 \
    6740992;663075425544642291571023518955 -103 6736907;351709448393732396574772260141 -102 67\
    36903;-416663434938682459846621992261 -103 6736900;230419872378237158482538030579 -102 673\
    6897;140091893949020994205102853893 -102 6736896;4638561450430416501441 -76 3012715;172265\
    655196881236288552893205 -102 3012713;121397264302309094763047116407 -102 3012712;17969993\
    6161423386168254209645 -102 3012710;320218032296402712083130131247 -102 3012709;-224277023\
    093354114492466087337 -103 3012708;-224892349159190650836390081779 -103 3012707;8302456276\
    18123251921 -77 3012675;-19386529618219411479498710229 -99 3012643;11363911482254681970659\
    13824385 -102 3010667;-257517924917349466684204427077 -100 3010665;-2040877113568410722632\
    9594961 -103 3010664;-1653107071459325957335080230447 -103 3010662;-1845162472920421313724\
    7 -77 3010661;16508176634557283353262554557 -99 3010660;-319917722454172595328770862985 -1\
    03 3010659;-824278649659115915416416867179 -103 3010627;3200288710367044517495 -77 2947179\
    \x3b-362248451506481639326205069475 -103 2947177;337908943701639812991827696235 -101 29471\
    76;-789810721336805391305437673355 -102 2947173;8790129972231977833695 -77 2947172;1000225\
    658877277139506480056907 -102 2947171;869720511280430680597590822487 -101 2947107;-1395236\
    92022652719363 -75 2943083;-2449103651890164973873 -77 2943081;-13131748877082435923869 -7\
    7 2943080;1880582767015560092111 -77 2943076;-509868774035030699957 -76 2943075;1242766020\
    87602823451 -77 2943011;154782664594871821745 -74 2619499;1260407473613755311133 -76 26194\
    96;-1294152949655909878487 -77 2619494;1623005666543868258411 -76 2619492;-553320443069688\
    391409 -73 2619491;2054389046114324696721 -77 2619435;1871573901277581217095 -76 2619432;2\
    706111491338413470491 -77 2619431;81040566368206591817 -72 2619430;2490758500053552069297 \
    -77 2619428;1705015022128061892607 -77 2619427;-2183397112973241425907 -77 2619426;1882757\
    56440214274273 -75 2619425;806298285339197609017 -77 2615403;-563432480467693911845 -74 26\
    15400;-4168318501581686045951 -76 2615399;1901024606649412238569 -77 2615398;-476061448312\
    385956337 -77 2615396;6254853395040138516393 -76 2615395;4714210015583616264895 -77 261533\
    9;599357370872164785959 -75 2615336;2094020112799355109437 -77 2615335;-286562552612257254\
    013 -77 2615334;96221047442210047253 -77 2615332;-1589474899836198329543 -75 2615331;70433\
    56649024668208049 -77 2615329;401919408134648017645 -77 2487371;727983841362449055965 -76 \
    2487368;-9640639915544284407645 -77 2487366;-1175882321236646044085 -75 2487364;-472169602\
    9858932862613 -76 2487363;417242725169980514663 -76 2487362;2578550754226075051569 -76 248\
    7307;-2987385254827761618631 -77 2487304;-1037517725059450577833 -77 2487302;-253793159380\
    5967842113 -77 2487300;1511203565251006245857 -76 2487299;-4787764297504732254435 -77 2487\
    298;3358061422744713054353 -77 2487296;-5015805930371977576963 -77 2479179;127387823863800\
    54730457 -76 2479176;3943139036240474830205 -77 2479174;-2330648318701105831683 -77 247917\
    2;-664433059301174974063 -74 2479170;-4876764104175995081349 -77 2479115;-9255510890098993\
    011119 -77 2479112;-1883685525436626560953 -76 2479110;-8383973827133582033437 -77 2479108\
    \x3b27576175688005762928967 -77 2479106;51786519145457370653 -70 2479104;14167429731262155\
    5637895564481 -101 522279;157330797071118129631658729079 -102 522278;320218032296402712083\
    130131247 -102 522276;-857303429828510428240335344377 -103 522274;-38097506281809207583907\
    869939 -103 522273;-5785952762806170765987 -75 514088;-1071109472644969858759 -74 514087;2\
    324239171545793323691 -77 514086;-18451624729204213137247 -77 514084;-89106629536990188306\
    83 -77 514082;5505435703257323043895 -77 514081;-192328145900040209834865838243 -103 26013\
    5;142658975666795603286907279979 -101 260134;249320626372550944744174167331 -102 260131;59\
    5079908392556219485781789259 -102 260129;1035993614805179724853 -76 27021868426887168;-153\
    2235022059933714337 -77 27021868426858496;71605650906905153279 -72 27021868426854912;10319\
    95857267462289867 -75 27021868426854464;-349978024458259777585 -77 27021868426854401;22737\
    54694815855156537 -76 27021868424790016;-4275654827574817142023 -77 27021868424761344;7905\
    8410474613948071 -77 27021868424757760;-2737569257596707818639 -77 27021868424757312;-3713\
    773575652392019187 -75 27021868424757249;370889168330000032681 -73 27021868420595712;27768\
    31076956868650293 -76 27021868420567040;-5135825695675342211515 -76 27021868420563456;6952\
    321199708941980001 -77 27021868420563008;-1080510148090532689037 -77 27021868420562952;-45\
    94528061331224078681 -77 27021868418469888;1671356655779338045995 -76 27021868418465856;-3\
    837325875932728214767 -77 27021868418465793;-800687093148989071253 -76 27021868416372736;-\
    4801452949443746535719 -77 27021868416369152;-3674495764317303148165 -76 27021868416368704\
    \x3b4751970687302962246847 -77 27021868416368641"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 8 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ)
    orbit (8 : Fin 265) 8 257 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (8 : Fin 265)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (8 : Fin 265) 8 64 193 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (8 : Fin
      265) 72 64 129 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (8 : Fin
      265) 136 64 65 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (8 : Fin
      265) 200 64 1 (by decide)]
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

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows008Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows009Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 9 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "252948311264173 -52 1198;-871\
    9716377548447245191 -77 1199;273603516445246133861 -74 1200;79453304480991 -51 1201;-45346\
    8108917019173473 -74 1202;9060513965565 -50 1201;-3608214255416564998373 -76 1202;-5639483\
    3609441 -51 1203;36753573952615 -51 1204;-4842062543539 -50 1203;4857324522613 -46 1204;11\
    288092528703 -49 1205;-320093046651751 -51 1206;-13585212635925 -50 1207;-46539252843921 -\
    50 1208;34963883728769 -51 1207;-10169108229099 -49 1208;17096085175245 -49 1209;-83754575\
    24381559231109 -77 1210;-1928094928704675063211 -77 1210;592553588937900934619 -76 1211;85\
    47281882014997676941 -77 1212;-111965776346805894483 -77 1213;576787716531830875213 -74 12\
    13;7562722249175483260021 -76 1214;82469634693033 -51 1215;-108137716917613 -51 1216;-1307\
    9935328193 -49 1217;-137743974267511 -51 1218;33536827318885 -51 1219;39688756167279 -51 1\
    220;33891193619801 -51 1221;34628208513679 -50 1222;-37886944130767 -50 1223;-206297761833\
    599 -51 1224;-163761688856133 -50 1225;-56929618746183 -51 1226;-60417924225535 -51 1227;2\
    3264363630529 -50 1228;-26629047577455 -50 1229;-38589822112075 -51 1230;24911245315881 -5\
    1 1231;-83388280260759 -51 1232;-16111167371437 -51 1233;46224803239143 -51 1234;693664095\
    905 -46 1235;-3963656794917 -49 1236;20272752391813 -51 1237;-19697596960209 -50 1238;-435\
    81709858469 -49 1239;-28816663849737 -51 1240;-27040861629829 -50 1241;17542863056167 -51 \
    1242;38754009701317 -51 1243;-3906544672481 -49 1244;34150020593177 -51 1245;1188059728396\
    7 -48 1246;736885489323 -48 1247;-495109865293 -50 1217;-128520923205427 -51 1218;-9174053\
    19231 -46 1215;-6099510480837 -47 1216;-46163515269685 -51 1219;46557596598261 -50 1220"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (9 : Fin 265) 9 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (9 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (9 : Fin 265)) 81129638414606681695789005144064 true 9
    64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "65964789227659 -51 1223;-1001\
    70604024999 -51 1224;-3775174116519 -51 1221;-6941419173511 -48 1222;-411912168161541 -51 \
    1225;-5547526151841 -49 1227;311642951593 -44 1226;15461452864087 -49 1228;-4743226943339\
    1 -51 1229;54347804372431 -50 1231;58538043675049 -51 1230;-19367868305877 -49 1232;-89543\
    00521885 -48 1234;53970079695225 -51 1233;72367277168411 -51 1235;20682651928307 -51 1237;\
    1322829045325 -46 1236;-23745455625319 -51 1238;10377772540607 -50 1239;18202698619237 -5\
    1 1241;-6298621597395 -50 1240;26931184791285 -51 1242;33901334823297 -51 1243;65111794213\
    003 -51 1245;33372935001751 -51 1244;19797232933435 -50 1246;-1635225553159 -50 1247;50139\
    70403327500320103 -77 1248;160794672916223377365 -76 1248;-8930680038743523887053 -77 1249\
    \x3b1309226908835850016645 -75 1250;5900626985043321973365 -77 1250;-647444044161055793359\
    7 -76 1251;-6799358226396361278213 -77 1251;21365695580001 -51 1252;7816334492369 -50 1252\
    \x3b-6983616480955 -50 1253;2632204579573 -48 1254;-12510473906241 -50 1255;2968918548961\
    9 -51 1255;931693512779 -50 1256;3964251307671 -51 1256;32112622658615 -50 1257;6206973755\
    239 -49 1257;5924491923025 -49 1258;1370940966393 -51 1259;4339543356305 -49 1259;72313373\
    58379 -50 1260;-61663893473779 -51 1261;-1919760285727 -49 1261;8706024061005 -50 1262;432\
    0721690303 -50 1262;12584731036555 -51 1263;12049673924499 -49 1264;10945555059867 -51 126\
    5;75374615585 -42 1265;53826395252555 -51 1266;3077333053319 -47 1267;5223095741273 -48 12\
    67;-86343336396963 -51 1268;61884164696555 -51 1269;-22927364808247 -50 1268;9294452616578\
    9 -51 1269;-12225044624801 -48 1270"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (9 : Fin 265) 73 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (9 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (9 : Fin 265)) 81129638414606681695789005144064 true 73
    64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "58938511820653 -51 1271;746546292\
    76697 -51 1272;38606268393933 -51 1273;2269246724655 -46 1272;65137187592649 -51 1273;-6427263\
    3300945 -51 1274;43137239854865 -51 1275;32507043337715 -50 1275;-92005185632085 -51 1276;2390\
    9142405489 -49 1277;-29427147926857 -51 1278;130011705494563 -51 1278;8308448995647 -50 1279;8\
    384191061196659997993 -77 1280;-5701938357052724707211 -77 1280;15620678287663619530439 -77 12\
    81;-2380469635221090067915 -76 1282;2867865108588713328681 -77 1282;-20575751185191575700885 -\
    77 1283;-14649214293824757718805 -76 1284;14643784481267 -50 1285;-71880477189895 -51 1285;-46\
    45086471701 -51 1286;-35394638461897 -51 1287;359781569997 -49 1288;29464126465841 -51 1288;-4\
    2175295845323 -50 1289;-43062606064141 -49 1290;-19524035867697 -50 1291;103249396078059 -51 1\
    292;-69820519873925 -51 1293;116555357109601 -51 1294;8196059347961 -48 1295;129145330431887 -\
    51 1296;33224714706917 -48 1297;-18298926750493 -51 1298;-16455202685083 -50 1299;237002710738\
    77 -51 1300;-10094651892419 -51 1301;11139142522653 -51 1302;24424880115725 -51 1303;-86706916\
    04887 -51 1304;16496171059151 -50 1305;1215163496441 -50 1306;39054748288669 -49 1307;77522429\
    253511 -50 1308;8136674712465 -50 1309;31422938645001 -49 1310;43859609186541 -50 1311;3771097\
    9642667 -50 1312;122310040375507 -51 1313;9952877148159 -51 1314;-5947792227925 -49 1315;-5095\
    832685975 -51 1316;-17855126194823 -49 1317;-10814122099251 -50 1318;-9220674059729 -51 1319;-\
    11347390871921 -51 1320;-1509550498987 -47 1321;-6655509531341 -50 1322;36234693739115 -51 129\
    2;9599104756477 -50 1291;117521801295511 -51 1293;20135567874577 -51 1295"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (9 : Fin 265) 137 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (9 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (9 : Fin 265)) 81129638414606681695789005144064 true
    137 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "65484698652323 -51 1294;293707726\
    7467 -45 1296;38842251138127 -50 1297;-48222930769735 -51 1299;-55268257120637 -51 1298;725446\
    7942907 -48 1300;-18345910920415 -50 1301;-4945528844345 -48 1303;28340785331845 -51 1302;-374\
    5819796483 -50 1304;38262804753759 -51 1305;-46934679531507 -51 1307;-12575345639463 -49 1306;\
    60022951416995 -51 1308;39948788095625 -50 1310;-28374614056555 -51 1309;70519466484683 -51 13\
    11;20154134968009 -50 1312;86258836180229 -51 1313;-30631851859415 -51 1315;-30937856172957 -5\
    1 1314;33112400788323 -51 1316;-15336116096053 -50 1317;-83070743105 -47 1319;21146243000231 -\
    51 1318;-5279059444479 -49 1320;-7213239412351 -51 1321;-5954624529833 -49 1322;-2127990048204\
    56977063 -76 1323;4030489764806321134971 -77 1323;-1181433129708503909031 -75 1324;-3316080742\
    505431242131 -76 1325;-5932464716789067262109 -76 1325;1581723001298896443035 -77 1326;7559696\
    4724076119163 -77 1326;6227483618336138230547 -75 1327;24708085869881 -51 1328;3386658093299 -\
    48 1328;5434242054193 -51 1329;-135675150371 -51 1330;32546910607725 -51 1331;80705887313573 -\
    51 1331;28183166643569 -51 1332;7337030391587 -49 1332;13948499350523 -50 1333;-2506280382173\
    3 -50 1334;-4046314082819 -48 1334;-16636619333481 -50 1335;868447215499 -50 1336;101471936329\
    79 -49 1336;-7474587756791 -50 1337;5460897872889 -50 1338;54674530821055 -51 1338;33884116951\
    35 -50 1339;-3416387880015 -49 1340;9670381789997 -51 1340;11365815230243 -51 1341;-6074857014\
    163 -50 1342;37172540274239 -51 1343;-234282905723 -45 1343;2520672497989 -51 1344;-2147840156\
    8415 -51 1345;6424915734313 -48 1345;13260517237565 -51 1346"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (9 : Fin 265) 201 64 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (9 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (9 : Fin 265)) 81129638414606681695789005144064 true
    201 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "13260517237565 -51 1346;2\
    9920924306089 -51 1345;2520672497989 -51 1344;22178434307967 -51 1343;-6074857014163 -50 1\
    342;11365815230243 -51 1341;-3995169730063 -51 1340;3388411695135 -50 1339;65596326566833 \
    -51 1338;-7474587756791 -50 1337;21162834481457 -50 1336;-16636619333481 -50 1335;-4124806\
    0153009 -50 1334;13948499350523 -50 1333;57531288209917 -51 1332;56626398960649 -50 1331;-\
    135675150371 -51 1330;5434242054193 -51 1329;51801350616273 -51 1328;622748361833613823054\
    7 -75 1327;828659983011486281099 -76 1326;-578034091205906156515 -72 1325;-118143312970850\
    3909031 -75 1324;3604891755165407180845 -77 1323;-18564758591007 -50 1322;-31366047396143 \
    -51 1321;-32463628649837 -51 1320;-10549805949409 -51 1319;-482001198271 -51 1318;-5104636\
    8485699 -50 1317;7004142025587 -49 1316;-54423020771115 -51 1315;-10492489512399 -50 1314;\
    26071109569467 -48 1313;14466278652669 -48 1312;158238684857765 -51 1311;102794665385627 -\
    50 1310;-12101264631625 -51 1309;215067809924017 -51 1308;109284313623169 -51 1307;-239355\
    27782485 -50 1306;71255146872061 -51 1305;-16162331197853 -51 1304;-15139350639035 -51 130\
    3;19739963927249 -50 1302;-46786473733249 -51 1301;81736014617133 -51 1300;-8113333613990\
    1 -51 1299;-36783591935565 -50 1298;171741109965795 -50 1297;317118275549775 -51 1296;8570\
    4042658265 -51 1295;45510013940481 -49 1294;23850640710793 -50 1293;69742044908587 -50 129\
    2;-2481232777805 -48 1291;-43062606064141 -49 1290;-42175295845323 -50 1289;3090325274582\
    9 -51 1288;-35394638461897 -51 1287;-4645086471701 -51 1286;-42592908227361 -51 1285;-1464\
    9214293824757718805 -76 1284;-20575751185191575700885 -77 1283;-1893074161853466807149 -7\
    7 1282;15620678287663619530439 -77 1281;1341126352071967645391 -76 1280;8308448995647 -50 \
    1279;50292278783853 -50 1278;23909142405489 -49 1277;-92005185632085 -51 1276;108151326530\
    295 -51 1275;-64272633300945 -51 1274;51871727993291 -50 1273;147270524465657 -51 1272;589\
    38511820653 -51 1271;-12225044624801 -48 1270;19353586357793 -48 1269;-132198066013457 -5\
    1 1268;11377761847911 -48 1267;53826395252555 -51 1266;49537358239387 -51 1265;12049673924\
    499 -49 1264;12584731036555 -51 1263;3256686437827 -48 1262;-69342934616687 -51 1261;72313\
    37358379 -50 1260;18729114391613 -51 1259;5924491923025 -49 1258;44526570169093 -50 1257;5\
    827638333229 -51 1256;4668237677137 -51 1255;2632204579573 -48 1254;-6983616480955 -50 125\
    3;36998364564739 -51 1252;-19748239109617477145407 -77 1251;11137534620386722039945 -77 12\
    50;-8930680038743523887053 -77 1249;5335559749159947074833 -77 1248;1312316404133 -50 1247\
    \x3b67319622069303 -50 1246;24815453701545 -49 1245;17746756311827 -51 1244;3632767226230\
    7 -50 1243;11118511961863 -49 1242;-35879024640421 -51 1241;-41413907044527 -51 1240;-7678\
    5647176331 -50 1239;-63140649545737 -51 1238;5119425540015 -48 1237;6618975567683 -49 1236\
    \x3b94564528237371 -51 1235;-25409600935937 -51 1234;9464728080947 -49 1233;-1608597534842\
    67 -51 1232;133606854060743 -51 1231;9974110781487 -50 1230;-100690364588301 -51 1229;5418\
    7269358703 -50 1228;-82608028832899 -51 1227;-17039320942279 -51 1226;-739435545873807 -5\
    1 1225;-153234182929299 -50 1224;-9809099033875 -51 1223;6862531819635 -50 1222;1505800975\
    1641 -50 1221;132803949363801 -51 1220;-789167996925 -47 1219;-133132448736469 -50 1218;-2\
    6654980521679 -50 1217;-205729884611005 -51 1216;53112664477641 -51 1215;75627222491754832\
    60021 -76 1214;4502335955907841107221 -77 1213;8547281882014997676941 -77 1212;59255358893\
    7900934619 -76 1211;-643972028317889643395 -73 1210;17096085175245 -49 1209;-6687746930211\
    9 -50 1208;7793458456919 -51 1207;-320093046651751 -51 1206;11288092528703 -49 1205;192187\
    958676231 -51 1204;-66078958696519 -51 1203;-5422086691084641692265 -76 1202;9757433241212\
    1 -51 1201;273603516445246133861 -74 1200;-8719716377548447245191 -77 1199;25294831126417\
    3 -52 1198"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "22178434307967 -51 27025925499523072;\
    11365815230243 -51 27025925497425920;-3995169730063 -51 27025925363208192;13260517237565 -\
    51 27025925228990464;29920924306089 -51 27025925094772736;2520672497989 -51 27025925027663\
    872;-6074857014163 -50 27025924960555008;21162834481457 -50 27025923352039424;-16636619333\
    481 -50 27025923349942272;-41248060153009 -50 27025923215724544;3388411695135 -50 27025923\
    081506816;65596326566833 -51 27025922947289088;-7474587756791 -50 27025922880180224;566263\
    98960649 -50 27025920936148992;13948499350523 -50 27025920934023168;5434242054193 -51 2702\
    5920925663232;57531288209917 -51 27025920799805440;51801350616273 -51 27025920791445504;-1\
    35675150371 -51 27025920657227776;-578034091205906156515 -72 27025918788632640;62274836183\
    36138230547 -75 27025918786539520;-1181433129708503909031 -75 27025918778179584;8286599830\
    11486281099 -76 27025918652321792;3604891755165407180845 -77 27025918643961856;-1054980594\
    9409 -51 27025714779815936;-482001198271 -51 27025714777718784;-18564758591007 -50 2702571\
    4775621632;-31366047396143 -51 27025714771427328;-32463628649837 -51 27025714769330176;700\
    4142025587 -49 27025714767233024;-54423020771115 -51 27025714700124160;-10492489512399 -5\
    0 27025714633015296;-51046368485699 -50 27025714498797568;26071109569467 -48 2702571256522\
    3424;14466278652669 -48 27025712563126272;102794665385627 -50 27025712561029120;-121012646\
    31625 -51 27025712556834816;158238684857765 -51 27025712554737664;109284313623169 -51 2702\
    5712552640512;215067809924017 -51 27025712550543360;-23935527782485 -50 27025712483434496;\
    -15139350639035 -51 27025646060339200;19739963927249 -50 27025646058242048;71255146872061 \
    -51 27025646056144896;-16162331197853 -51 27025646051950592;81736014617133 -51 27025646047\
    756288;-81133336139901 -51 27025645980647424;-36783591935565 -50 27025645913538560;-467864\
    73733249 -51 27025645779320832;171741109965795 -50 27025643845746688;317118275549775 -51 2\
    7025643843616832;85704042658265 -51 27025643841552384;45510013940481 -49 27025643837325376\
    \x3b69742044908587 -50 27025643833163776;23850640710793 -50 27025643831066624;-24812327778\
    05 -48 27025643763957760;49537358239387 -51 27025439899811840;11377761847911 -48 270254398\
    93520384;53826395252555 -51 27025439891423232;12584731036555 -51 27025439889326080;3256686\
    437827 -48 27025439755108352;12049673924499 -49 27025439620890624;-25306910112537 -50 2702\
    5437746036736;7231337358379 -50 27025437743939584;5924491923025 -49 27025437741842432;4452\
    6570169093 -50 27025437607624704;4668237677137 -51 27025358291238912;5827638333229 -51 270\
    25358289141760;-6983616480955 -50 27025358284947456;2632204579573 -48 27025358150729728;36\
    998364564739 -51 27025358016512000;-43062606064141 -49 27023655206682624;30903252745829 -5\
    1 27023655202488320;-42175295845323 -50 27023655198294016;-42592908227361 -51 270236551940\
    99712;-4645086471701 -51 27023655192002560;-35394638461897 -51 27023655124893696;-14649214\
    293824757718805 -76 27023650911715328;-1893074161853466807149 -77 27023650907521024;-20575\
    751185191575700885 -77 27023650903298048;1341126352071967645391 -76 27023650899132416;1562\
    0678287663619530439 -77 27023650897035264;-8930680038743523887053 -77 27023647086477824;-4\
    305352244615377552731 -76 27023646683824640;5335559749159947074833 -77 27023646549606912;8\
    308448995647 -50 27023586420097024;50292278783853 -50 27023586415902720;108151326530295 -5\
    1 27023586407514112;23909142405489 -49 27023586405416960;-92005185632085 -51 2702358640331\
    9808;-64272633300945 -51 27023577830162432;51871727993291 -50 27023577825968128;1935358635\
    7793 -48 27023577817579520;58938511820653 -51 27023577813385216;1312316404133 -50 27023243\
    024039936;24815453701545 -49 27023243019845632;152386000450433 -51 27023243015651328;11118\
    511961863 -49 27023243013554176;-35879024640421 -51 27023242946445312;31241437480087 -51 2\
    7023242812227584;-76785647176331 -50 27023234434105344;5119425540015 -48 27023234429911040\
    \x3b-63140649545737 -51 27023234427813888;6618975567683 -49 27023234425716736;945645282373\
    71 -51 27023234423619584;-25409600935937 -51 27023234356510720;9464728080947 -49 270232342\
    22292992;133606854060743 -51 27023103437602816;-160859753484267 -51 27023103433408512;9974\
    110781487 -50 27023103429214208;54187269358703 -50 27023103427117056;-100690364588301 -51 \
    27023103360008192;-82608028832899 -51 27023103292899328;-17039320942279 -51 27023103158681\
    600;-153234182929299 -50 27023086257733632;-739435545873807 -51 27023086253510656;13280394\
    9363801 -51 27023086247247872;6862531819635 -50 27023086119292928;-133132448736469 -50 270\
    23086113030144;-205729884611005 -51 27023085978812416;19627780454258807627263 -77 27022143\
    504023552;592553588937900934619 -76 27022143501926400;-1756270571071236617379 -77 27022143\
    300599808;17096085175245 -49 27022126328320000;-320093046651751 -51 27022126322057216;-668\
    77469302119 -50 27022126126993408;192187958676231 -51 27022126120730624;-54220866910846416\
    92265 -76 27021868559007744;273603516445246133861 -74 27021868556910592;-87197163775484472\
    45191 -77 27021868554813440;97574332412121 -51 22518131490562048;7793458456919 -51 2251813\
    1490558464;15058009751641 -50 22518131490558016;-9809099033875 -51 22518131490557960;14727\
    0524465657 -51 22518131490557953;252948311264173 -52 22518131488464896;11288092528703 -49 \
    22518131488461312;-789167996925 -47 22518131488460808;-12225044624801 -48 2251813148846080\
    1;-66078958696519 -51 22518131354243584;53112664477641 -51 22518131354243136;-266549805216\
    79 -50 22518131354243080;-132198066013457 -51 22518131354243073"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 9 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ)
    orbit (9 : Fin 265) 9 256 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (9 : Fin 265)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (9 : Fin 265) 9 64 192 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (9 : Fin
      265) 73 64 128 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (9 : Fin
      265) 137 64 64 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq]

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

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows009Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows012Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 12 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "170814206802213 -52 1642;4562\
    605255332541448059 -76 1643;-7093985951487 -50 1644;-3664999920044764605559 -77 1645;-2893\
    145594623 -47 1646;-86922771923699 -51 1647;-48047603449435 -51 1648;7400354171515 -49 164\
    9;-48998655124693 -50 1650;-46144311865775 -49 1651;13673784734999 -50 1652;-4668733889841\
    9 -51 1653;-32453174713847 -50 1654;-115355046294693 -51 1655;-113150964759279 -50 1656;64\
    4896783455961357361 -77 1657;151078587026216731293 -76 1658;-2173442812829441749797 -77 16\
    59;831024512324516844335 -76 1660;6519038283210994415453 -77 1661;-102963928166789783631 -\
    74 1662;-12779833984144286586891 -77 1663;25531899026825 -51 1664;-26718657222681 -50 1665\
    \x3b53600267793493 -51 1666;62336749527767 -51 1667;81904894993757 -51 1668;14433624351683\
    9 -51 1669;6298052466247 -50 1670;41992271209251 -50 1671;-17353136583437 -50 1672;4931260\
    948129 -50 1673;-100180879871305 -51 1674;-11874811497353 -49 1675;25793773324955 -51 1676\
    \x3b-1354889118883 -49 1677;-3982433565899 -50 1678;-1670530871775 -51 1679;-7807631990456\
    1 -51 1680;-64045535698727 -51 1681;14454420673145 -50 1682;113140677018719 -51 1683;90151\
    965048153 -51 1684;19705213765151 -50 1685;42868015895885 -51 1686;-42779061420595 -51 168\
    7;62150645208691 -51 1688;18834011653235 -51 1689;-8600753026739 -51 1690;5227949297523 -5\
    1 1691;36352700784771 -51 1692;24745203067695 -51 1693;13005602901809 -51 1694;-2447701981\
    6785 -51 1695;-2672391919153 -51 1696;-48248656549299 -51 1697;-25629760497511 -50 1698;-4\
    9888936565409 -51 1699;-21428548357783 -49 1700;-97828883745211 -51 1701;52348559929965 -5\
    1 1702;-1457112241719 -51 1703;-31262344726861 -50 1704;-18264628128593 -49 1705"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (12 : Fin 265) 12 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (12 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (12 : Fin 265)) 81129638414606681695789005144064 true
    12 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "28443311935475 -51 1706;-27837598\
    7142973 -51 1707;-24409662553945 -49 1708;-7354021478713 -49 1709;-52609012025061 -51 1710;-37\
    661012765801 -51 1711;21341340133705 -51 1712;-73853706882565 -51 1713;-27640881075795 -50 171\
    4;-33578838850365 -51 1715;60264876619939 -51 1716;432671286255 -47 1717;88288178407169 -51 17\
    18;12367035411741 -51 1719;-47221751771927 -51 1720;-60734845468205 -51 1721;6862897763865 -4\
    9 1722;-3193174693013 -50 1723;39891105621353 -50 1724;5919904675701 -51 1725;17816668987589 -\
    49 1726;4548581269117 -47 1727;-6546720191365 -50 1728;12187685370409 -51 1729;397000901703609\
    004301 -75 1730;710600416516311470301 -74 1731;-1907322918336944686389 -76 1732;18135397782751\
    62433785 -77 1733;-8894144024953840305837 -77 1734;1148766227837621923029 -76 1735;33977178555\
    91394144479 -76 1736;-141958937233 -51 1737;1830943943555 -50 1738;-19838384695327 -51 1739;67\
    20755948177 -50 1740;3617880216775 -49 1741;6139265905781 -50 1742;-592903315801 -50 1743;4322\
    656963839 -51 1744;22878962651185 -50 1745;6566637499731 -49 1746;12592801303605 -51 1747;8063\
    3447590609 -51 1748;-10625035813273 -51 1749;7239006042299 -50 1750;83296564499785 -51 1751;18\
    048837337865 -51 1752;26277920619813 -51 1753;761225648153 -50 1754;3564140796015 -49 1755;723\
    3266901049 -51 1756;2556813656053 -47 1757;12300149901215 -51 1758;-2488388031351 -51 1759;489\
    6333137799 -49 1760;28759337259167 -51 1761;-71982401375823 -51 1762;-66261789632825 -50 1763;\
    -34203248164623 -51 1764;96395234102313 -51 1765;-27231880240913 -49 1766;48347769496413 -51 1\
    767;126377627821 -47 1768;-22630848904925 -51 1769"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (12 : Fin 265) 76 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (12 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (12 : Fin 265)) 81129638414606681695789005144064 true
    76 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-9668910834613 -51 1770;225620865\
    63009 -51 1771;-33637458297283 -49 1772;97550005430485 -51 1773;15975902947809 -49 1774;242514\
    3579001 -48 1775;4938210310093 -46 1776;25942670522703 -50 1777;35134112197799 -50 1778;-93529\
    92380679 -51 1779;4633304554772454530657 -77 1780;-11576097843349000814283 -77 1781;-273574699\
    8556963726639 -77 1782;3877449015330260883877 -77 1783;-3701163094647186832821 -75 1784;-39276\
    48695085558243401 -76 1785;310072456392139148787 -76 1786;-25269993840673 -51 1787;-6257793787\
    141 -49 1788;231483535829 -46 1789;-41150046316975 -51 1790;-73379163736823 -51 1791;-71468168\
    27943 -49 1792;-12613631815677 -48 1793;-45086092826837 -51 1794;30495617877659 -51 1795;53010\
    631610583 -50 1796;-51944324001407 -51 1797;131931008947653 -51 1798;12780275759763 -47 1799;-\
    50764006857579 -50 1800;-62045793594875 -50 1801;25595040214289 -51 1802;-12255424818077 -50 1\
    803;3710240070857 -48 1804;12275739446095 -51 1805;3963129287913 -48 1806;-10368704368989 -51 \
    1807;3446955118133 -50 1808;9781204359519 -50 1809;-5082599353859 -50 1810;345856250153 -51 18\
    11;-39719269609027 -50 1812;64955538132133 -51 1813;-3569821818389 -47 1814;3539492505671 -49 \
    1815;-35165290530329 -51 1816;28221595254243 -51 1817;1945561577081 -51 1818;-16736892307659 -\
    51 1819;26655891525483 -51 1820;-3961176813571 -50 1821;15989351224391 -51 1822;3380957786685 \
    -49 1823;14251093850815 -51 1824;-1201592750521 -48 1825;-18300227100771 -51 1826;-61328454819\
    649 -51 1827;167146971775717 -51 1828;-16134336144753 -51 1829;50263726562825 -51 1830;-384004\
    01979055 -49 1831;44401474663353 -50 1832;-35439432031393 -49 1833"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (12 : Fin 265) 140 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (12 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (12 : Fin 265)) 81129638414606681695789005144064 true
    140 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-8154952985495 -50 1834;-11139036\
    526575 -50 1835;2163993987915 -48 1836;-18220972609561 -51 1837;7324070075259 -50 1838;-250717\
    56804945 -51 1839;-19386982711159 -51 1840;10446739737821 -51 1841;1504811013725 -46 1842;9476\
    0912580491 -51 1843;143259620274315 -51 1844;161372447487681 -51 1845;34712610495963 -50 1846;\
    -9160933291949 -49 1847;-4253202208481 -50 1848;-6607733393237 -51 1849;-4081163404331 -50 185\
    0;11491076521807 -50 1851;17646167839257 -50 1852;2643006629185 -51 1853;7633081299833 -51 185\
    4;22612919269615 -50 1855;-24841244842305 -51 1856;13329265705231 -51 1857;3416975864859 -51 1\
    858;1054961586979986501931 -77 1859;-3622463936168094529443 -76 1860;-1192743499231809418357 -\
    77 1861;7103096853224178291117 -77 1862;-6766617749827584231853 -76 1863;-29254056870088089131\
    03 -76 1864;-2282147027305171822901 -76 1865;-4275428646812893485775 -77 1866;36899300516155 -\
    51 1867;-24947000087971 -51 1868;7679016283179 -50 1869;-16143558719233 -51 1870;914362171892\
    1 -51 1871;-14039822004455 -51 1872;-40531800096213 -51 1873;-32520629915463 -51 1874;-3834119\
    4426923 -50 1875;-26366949146081 -51 1876;-34245009756467 -50 1877;2137276593311 -51 1878;2114\
    3030240869 -50 1879;31360996965851 -50 1880;8857407156895 -51 1881;-25601411895557 -50 1882;23\
    86752409263 -47 1883;-19994519034907 -51 1884;19113028420265 -51 1885;-3247222876715 -49 1886;\
    121787264103 -43 1887;8440107291701 -51 1888;16082625291169 -51 1889;3182157073681 -50 1890;15\
    446638845505 -51 1891;7649849081625 -51 1892;6488095385767 -51 1893;-7146326273373 -50 1894"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (12 : Fin 265) 204 61 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (12 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (12 : Fin 265)) 81129638414606681695789005144064 true
    204 61 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "3182157073681 -50 27025925568729088;1\
    6082625291169 -51 27025925566631936;121787264103 -43 27025925499523072;-3247222876715 -49 \
    27025925367402496;19113028420265 -51 27025925365305344;-7146326273373 -50 2702592523108761\
    6;6488095385767 -51 27025925098967040;7649849081625 -51 27025925096869888;15446638845505 -\
    51 27025925029761024;8440107291701 -51 27025924962652160;31360996965851 -50 27025923421245\
    440;21143030240869 -50 27025923419148288;2137276593311 -51 27025923352039424;-342450097564\
    67 -50 27025923219918848;-26366949146081 -51 27025923217821696;-19994519034907 -51 2702592\
    3083603968;2386752409263 -47 27025922951483392;-25601411895557 -50 27025922949386240;88574\
    07156895 -51 27025922882277376;-14039822004455 -51 27025921273761792;9143621718921 -51 270\
    25921271664640;7679016283179 -50 27025920936148992;-38341194426923 -50 27025920936120320;-\
    24947000087971 -51 27025920804028416;-32520629915463 -51 27025920803999744;36899300516155 \
    -51 27025920801931264;-40531800096213 -51 27025920801902592;-16143558719233 -51 2702592066\
    7684864;-1192743499231809418357 -77 27025918788632640;-4275428646812893485775 -77 27025918\
    788632584;-6766617749827584231853 -76 27025918786535432;7103096853224178291117 -77 2702591\
    8778146824;-3622463936168094529443 -76 27025918652317760;-2282147027305171822901 -76 27025\
    918652317704;1054961586979986501931 -77 27025918643929152;-2925405687008808913103 -76 2702\
    5918643929096;7633081299833 -51 27025715182469120;29374834842985 -50 27025715115360256;159\
    89351224391 -51 27025715113263104;3416975864859 -51 27025715048251392;-18300227100771 -51 \
    27025715046154240;13329265705231 -51 27025714914033664;-1201592750521 -48 2702571491193651\
    2;-24841244842305 -51 27025714846924800;14251093850815 -51 27025714844827648;1764616783925\
    7 -50 27025714779815936;26655891525483 -51 27025714777718784;-4081163404331 -50 2702571471\
    2707072;-16736892307659 -51 27025714710609920;11491076521807 -50 27025714645598208;1945561\
    577081 -51 27025714643501056;2643006629185 -51 27025714511380480;-3961176813571 -50 270257\
    14509283328;-6607733393237 -51 27025712900767744;161372447487681 -51 27025712896573440;197\
    15190837281 -51 27025712766550016;-35165290530329 -51 27025712764452864;6154035948851 -50 \
    27025712762355712;64955538132133 -51 27025712758161408;-9160933291949 -49 2702571269524684\
    8;3539492505671 -49 27025712691052544;1504811013725 -46 27025712565223424;345856250153 -5\
    1 27025712563126272;143259620274315 -51 27025712561029120;-39719269609027 -50 270257125568\
    34816;94760912580491 -51 27025712493920256;-5082599353859 -50 27025712489725952;7324070075\
    259 -50 27025646462992384;-17720230586967 -50 27025646395883520;3963129287913 -48 27025646\
    393786368;10446739737821 -51 27025646328774656;9781204359519 -50 27025646326677504;-193869\
    82711159 -51 27025646194556928;3446955118133 -50 27025646192459776;2163993987915 -48 27025\
    646060339200;3710240070857 -48 27025646058242048;-8154952985495 -50 27025645993230336;-122\
    55424818077 -50 27025645991133184;-11139036526575 -50 27025645926121472;25595040214289 -5\
    1 27025645924024320;-18220972609561 -51 27025645791903744;12275739446095 -51 2702564578980\
    6592;-35439432031393 -49 27025644181258304;50263726562825 -51 27025644177064000;-613284548\
    19649 -51 27025643845746688;12720701059997 -49 27025643845713984;53010631610583 -50 270256\
    43843616832;-16134336144753 -51 27025643841552384;-8822159465761 -49 27025643841519680;-51\
    944324001407 -51 27025643837325376;-50764006857579 -50 27025643833131072;131931008947653 -\
    51 27025643831033920;167146971775717 -51 27025643774410816;30495617877659 -51 270256437639\
    25056;12300149901215 -51 27025440237453312;2556813656053 -47 27025440235356160;28759337259\
    167 -51 27025440036126720;4896333137799 -49 27025440034029568;-2488388031351 -51 270254399\
    66920704;3564140796015 -49 27025439899811840;761225648153 -50 27025439767691264;2627792061\
    9813 -51 27025439765594112;7233266901049 -51 27025439631376384;18048837337865 -51 27025437\
    888643072;83296564499785 -51 27025437886545920;-10625035813273 -51 27025437882351616;80633\
    447590609 -51 27025437880254464;7239006042299 -50 27025437813145600;12592801303605 -51 270\
    25437746036736;6566637499731 -49 27025437613916160;22878962651185 -50 27025437611819008;61\
    39265905781 -50 27025358498856960;3617880216775 -49 27025358492565504;4322656963839 -51 27\
    025358431748096;-592903315801 -50 27025358425456640;-19838384695327 -51 27025358291238912;\
    6720755948177 -50 27025358157021184;1830943943555 -50 27025358029094912;-141958937233 -51 \
    27025358022803456;-45086092826837 -51 27023655542226944;-7146816827943 -49 270236555401297\
    92;-73379163736823 -51 27023655538032640;-12613631815677 -48 27023655403814912;-6257793787\
    141 -49 27023655271694336;-25269993840673 -51 27023655269597184;231483535829 -46 270236552\
    02488320;-41150046316975 -51 27023655135379456;310072456392139148787 -76 27023650978795520\
    \x3b-11576097843349000814283 -77 27023650976698368;4633304554772454530657 -77 270236509746\
    01216;-3701163094647186832821 -75 27023650968309760;3877449015330260883877 -77 27023650966\
    212608;-2735746998556963726639 -77 27023650907521024;-3927648695085558243401 -76 270236508\
    99103744;-1907322918336944686389 -76 27023646683824640;3397717855591394144479 -76 27023646\
    681727488;-8894144024953840305837 -77 27023646679630336;1148766227837621923029 -76 2702364\
    6673338880;1813539778275162433785 -77 27023646671241728;710600416516311470301 -74 27023646\
    545412608;397000901703609004301 -75 27023646537024000;-9352992380679 -51 27023586822750208\
    \x3b35134112197799 -50 27023586820653056;25942670522703 -50 27023586818555904;159759029478\
    09 -49 27023586552217600;97550005430485 -51 27023586550120448;22177984819373 -48 270235864\
    15902720;-33637458297283 -49 27023578232815616;22562086563009 -51 27023578230718464;-22630\
    848904925 -51 27023578228621312;96395234102313 -51 27023577962283008;-66261789632825 -50 2\
    7023577960185856;48347769496413 -51 27023577825968128;12187685370409 -51 27023243225366528\
    \x3b17816668987589 -49 27023243221172224;-2672391919153 -51 27023243091148800;726894628249\
    51 -51 27023243086954496;-24477019816785 -51 27023243084857344;24745203067695 -51 27023243\
    082760192;39891105621353 -50 27023243019845632;5227949297523 -51 27023243015651328;6862897\
    763865 -49 27023242952736768;-8600753026739 -51 27023242948542464;-466444710325 -51 270232\
    42818519040;36352700784771 -51 27023242816421888;18834011653235 -51 27023242814324736;-607\
    34845468205 -51 27023234635431936;88288178407169 -51 27023234631237632;-47221751771927 -5\
    1 27023234564128768;62150645208691 -51 27023234501214208;27617525653813 -50 27023234497019\
    904;-42779061420595 -51 27023234494922752;19705213765151 -50 27023234492825600;43267128625\
    5 -47 27023234429911040;90151965048153 -51 27023234425716736;-33578838850365 -51 270232343\
    62802176;113140677018719 -51 27023234358607872;60264876619939 -51 27023234228584448;144544\
    20673145 -50 27023234224390144;21341340133705 -51 27023103773147136;-27640881075795 -50 27\
    023103638929408;-75965013393563 -50 27023103504711680;-64045535698727 -51 2702310350051737\
    6;-1670530871775 -51 27023103496323072;-52609012025061 -51 27023103437602816;-135488911888\
    3 -49 27023103429214208;-37661012765801 -51 27023103370493952;-3982433565899 -50 270231033\
    62105344;-24409662553945 -49 27023103303385088;25793773324955 -51 27023103294996480;-73540\
    21478713 -49 27023103169167360;-11874811497353 -49 27023103160778752;-31262344726861 -50 2\
    7023086593249280;52348559929965 -51 27023086257733632;-278375987142973 -51 270230862577049\
    60;-25629760497511 -50 27023086123515904;38305833831733 -51 27023086123487232;144336243516\
    839 -51 27023086119292928;62336749527767 -51 27023086115098624;-100180879871305 -51 270230\
    86113001472;41992271209251 -50 27023086108807168;-21428548357783 -49 27023085989269504;-26\
    718657222681 -50 27023085974589440;-13603545409478604855939 -77 27022143573229568;65190382\
    83210994415453 -77 27022143571132416;-2173442812829441749797 -77 27022143504023552;2455257\
    74837683393907 -74 27022143304794112;644896783455961357361 -77 27022143302696960;-46144311\
    865775 -49 27022126126993408;7400354171515 -49 27022126124896256;-86922771923699 -51 27022\
    126122799104;-113150964759279 -50 27022126120701952;-115355046294693 -51 27022126116507648\
    \x3b-46687338898419 -51 27022126114410496;-3664999920044764605559 -77 27021868695322624;45\
    62605255332541448059 -76 27021868693225472;-7093985951487 -50 22518131559768064;-324531747\
    13847 -50 22518131559764480;-53882392840623 -50 22518131559763976;-9668910834613 -51 22518\
    131559763969;170814206802213 -52 22518131557670912;13673784734999 -50 22518131557667328;62\
    98052466247 -50 22518131557666880;-1457112241719 -51 22518131557666824;126377627821 -47 22\
    518131557666817;-48998655124693 -50 22518131490558464;81904894993757 -51 22518131490558016\
    \x3b-97828883745211 -51 22518131490557960;-27231880240913 -49 22518131490557953;-480476034\
    49435 -51 22518131358437888;-49888936565409 -51 22518131358437440;53600267793493 -51 22518\
    131358437384;-34203248164623 -51 22518131358437377;-2893145594623 -47 22518131356340736;25\
    531899026825 -51 22518131356340288;-48248656549299 -51 22518131356340232;-71982401375823 -\
    51 22518131356340225"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 12 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ)
    orbit (12 : Fin 265) 12 253 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (12 : Fin 265)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (12 : Fin 265) 12 64 189 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (12 : Fin
      265) 76 64 125 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (12 : Fin
      265) 140 64 61 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq]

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

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows012Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows013Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 13 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "27859217537740266216016154964\
    45 -104 1895;-2020688510128646370531 -77 1645;-241923393301568269484264772669 -103 1896;-2\
    63486802328606316503 -74 1897;-1937590403124014594109 -76 1898;-11361093615926127712253 -7\
    7 1899;11549169786932895862213 -77 1900;-11449707608364618703439 -77 1901;-457016760427209\
    6486771 -77 1902;-2401858973967154661341 -76 1903;6628666079101111274217 -76 1904;-1586001\
    728790464576939 -74 1905;-1941383203756722541969 -77 1906;36155228057970521044309 -77 1907\
    \x3b1022275680774348189177826799653 -103 1908;348246504158675126393932002821 -103 1909;800\
    10119330041326360106386781 -102 1910;-29780340264405107365200153241 -99 1911;-500567225428\
    342333101745378389 -102 1912;153753087304480204848470225359 -103 1913;-2289852142457578292\
    81112840933 -100 1914;-4384052990348172446531 -76 1915;990812492362128849679 -73 1916;-929\
    613982285223133077 -77 1917;10957431529530502273621 -76 1918;2342210989023287341705 -75 19\
    19;511724439261212241417 -73 1920;-5482405751520907270329 -76 1921;1475749739469050568269 \
    -77 1922;-1485840039653621259237 -77 1923;2982866179187792653547 -74 1924;-835164784485837\
    083319 -77 1925;841167583026663019841 -77 1926;10149652693478105616539 -77 1927;2638755279\
    348045005681 -76 1928;371002939915335250729 -77 1929;-1315192280766260597681 -76 1930;-846\
    5394287743701050507 -77 1931;-87956448396671390555 -74 1932;2379735731423262256493 -76 193\
    3;2326003321330783270855 -76 1934;7048444134503802159353 -77 1935;2283117489724237440283 -\
    76 1936;6164657240454791533813 -77 1937;689366821485028183833 -76 1938;4859793657307156110\
    65 -73 1939;-538416986073196171117 -77 1940;472838240506991146581 -74 1941;367020622020003\
    5633499 -77 1942;-1308440355365071155781 -76 1943;-5120437794241428477143 -77 1944;-573087\
    969358496517919 -75 1945;-422188440004417507125 -76 1946;-741137973890378560213 -76 1947;3\
    38688717800556428193 -77 1948;2097461887585346326865 -75 1949;-1476523193928927068207 -77 \
    1950;12452715831750222327733 -77 1951;-1494284799549083711805 -76 1952;1788940386881534638\
    0723 -77 1953;-4565940660149997550649 -76 1954;-276141221551429218513 -76 1955;-4374440148\
    870182553799 -75 1956;-1273445402129171315069 -77 1957"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (13 : Fin 265) 13 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (13 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (13 : Fin 265)) 81129638414606681695789005144064 true
    13 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "8745888411672242565379 -77 1958;-\
    2829363976434337626549 -77 1959;-1913725859511981096001 -76 1960;-1889872924864923600023 -76 1\
    961;-2129494680026473647021 -76 1962;-62408797469546897829 -73 1963;-6475127657931264424107 -7\
    7 1964;1772717664901952388267 -77 1965;1253288518746866697363 -76 1966;-145656843507270354574\
    9 -77 1967;-2361956259254386394383 -76 1968;4679098928006732270775 -77 1969;210306482564206381\
    3943 -77 1970;114308548414114252417 -75 1971;317014472408452793019 -77 1972;550600370862811251\
    923 -77 1973;-538934030825369291439 -77 1974;3951896154717959998861 -76 1975;-4625989504938921\
    366223 -77 1976;-7986966706382293582677 -77 1977;1681751264032071952237 -77 1978;-104942579328\
    64542394523 -77 1979;87061191806502210981 -75 1980;-111169300349240114287335647743 -102 1981;-\
    286106326559708432029214894439 -103 1982;-639787484477418345809444383811 -103 1983;-6521831544\
    21746060772301906395 -103 1984;-457152180389834499727911279473 -103 1985;-10771126342366771296\
    0521985541 -102 1986;-28546565693689042781780361333 -102 1987;-125520508342552995871 -76 1988;\
    67761250554257038423 -73 1989;1197307974189592169533 -76 1990;1339230433491254723435 -77 1991;\
    302482130460563203787 -74 1992;-168223473090559821385 -74 1993;1691147282674901339 -69 1994;-1\
    107878952883157167219 -77 1995;-2986480251994670198221 -77 1996;-8491167257651354932455 -77 19\
    97;-6307367726027185686601 -77 1998;2923482208803306571479 -77 1999;-4645740210123378946465 -7\
    7 2000;2239425626162384922341 -77 2001;4270968735415742176785 -76 2002;3105605261768111203537 \
    -76 2003;2123217646829033533 -70 2004;-1146159633382667884453 -77 2005;4024388480211826053205 \
    -77 2006;-4803825268903241635823 -77 2007;-110721632176795483725 -72 2008;-7146310435566712348\
    285 -77 2009;-1462449377438473841337 -76 2010;312580507164988602749 -76 2011;28298740945485708\
    51611 -77 2012;2382533079939015318345 -77 2013;-4728223516220525976551 -76 2014;70764985901392\
    94862121 -77 2015;-778020212845033607521 -77 2016;23237348944570211844513 -77 2017;-4063209259\
    485584065963 -77 2018;-18483986787770345271283 -77 2019;-2476684753359478094771 -76 2020;56682\
    71193610515945925 -77 2021"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (13 : Fin 265) 77 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (13 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (13 : Fin 265)) 81129638414606681695789005144064 true
    77 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-7994554431971491595689 -77 2022;\
    -4619665090342282976505 -77 2023;2025134188022051879187 -76 2024;4028677139119374449057 -77 20\
    25;-1306279299662502405529 -76 2026;-2573038858937330569953 -77 2027;9205437999784613542905 -7\
    7 2028;8714073674874278069083 -77 2029;-1250878068765986491893 -77 2030;-181169287179508904321\
    331869733 -103 2031;-1476533096035795579720565831 -94 2032;-103921802294857539789270230015 -10\
    1 2033;265170866298315782706600219809 -101 2034;-765128863968324009213139926199 -102 2035;6159\
    30594418190344451713564377 -102 2036;1546215754545765035357141140805 -103 2037;-44917875734993\
    24891987 -77 2038;32555414417267872439 -76 2039;-58648550460967217273 -72 2040;-37974701253832\
    5923357 -75 2041;-8375748325659821240657 -76 2042;-1280054579192656936717 -75 2043;-9864389584\
    41563988583 -74 2044;8349396098746615161383 -77 2045;1343225553838345115677 -76 2046;660225197\
    657711006667 -74 2047;-13847268761228860256447 -77 2048;213784753402280929651 -74 2049;4699010\
    511716315472227 -76 2050;-8343849966746212790185 -75 2051;-53831920227718570848219 -77 2052;15\
    98740188898683540183 -77 2053;-184179568387227697153 -73 2054;860883408899160274569 -75 2055;-\
    1457799718758756418561 -77 2056;-694505966712056885671 -77 2057;-795730765668027965971 -75 205\
    8;-163061124474031275579 -75 2059;-668658650986072991455 -75 2060;-7492550243557177106937 -77 \
    2061;-7527149442962454364143 -77 2062;-4091752762240298317911 -77 2063;-106743893619248680225\
    7 -74 2064;-13772154272960817261417 -77 2065;-4296392316142613148267 -76 2066;-238705477259230\
    5983251 -74 2067;-11851016495802062568487 -77 2068;3188337051860628214067 -77 2069;-1296114839\
    910570589699 -77 2070;3570576936300432143855 -76 2071;730815046812654137029 -77 2072;-56423403\
    85386379253537 -77 2073;-146444566733650007303 -74 2074;-4464493489390472949253 -77 2075;-1651\
    18115969491917021 -76 2076;-324833956629940274857 -75 2077;-3245865041775922718325 -75 2078;73\
    3292629995252066349 -74 2079;-6496141513716609308525 -77 2080;-80637481641172505687 -72 2081;-\
    12723504759844808413845 -77 2082;-6762044717417186651077 -75 2083;-47546789539611542578015 -7\
    7 2084;488096299865777387943 -75 2085"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (13 : Fin 265) 141 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (13 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (13 : Fin 265)) 81129638414606681695789005144064 true
    141 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "2840001016081234631783 -76 2086;1\
    025015525591279339125 -75 2087;-3701227953446292405577 -77 2088;-211097610386775106805 -77 208\
    9;-5241102387900154136091 -77 2090;-4182303540423107517115 -77 2091;-5460858295566360182857 -7\
    7 2092;2400505212955557706185 -76 2093;2171840539290069741647 -76 2094;9123797609962342165651 \
    -77 2095;1648155822477226358133 -77 2096;4340879639020680151091 -77 2097;-11736306996682532800\
    27 -74 2098;-2296764493891459006057 -77 2099;-258610520686727414885 -71 2100;11233970877317059\
    88575 -76 2101;1464930497439421146787 -77 2102;612899709566658250539 -74 2103;-245640643486220\
    544409 -77 2104;-2462948737850132154587 -76 2105;-91708086987584313057 -71 2106;12651755059638\
    49448651 -77 2107;-3700577803376557135683 -77 2108;-1889127911600541038949 -77 2109;-248332187\
    125869246601540385487 -103 2110;-13845027120587423488318988707 -98 2111;1772478568885208275152\
    895465463 -103 2112;358871265535644554300577332795 -102 2113;-1443906801563366140358722179 -9\
    7 2114;-861109434738622873539395866517 -103 2115;432036827844355495886727291131 -103 2116;-193\
    6869805323969394130584441177 -103 2117;150201245767946553135 -75 2118;-4907864487321143971681 \
    -77 2119;1019673753417420166363 -77 2120;-2765898303915186803099 -77 2121;-1752653301471005674\
    849 -75 2122;-6641553555243499566749 -77 2123;-1937040327768373359829 -75 2124;-30494610029674\
    6786005 -74 2125;-1482238158886468390497 -74 2126;1870327794586024843663 -77 2127;-31241311392\
    3057640023 -76 2128;10890807838110373060279 -77 2129;-8973012492974633605 -75 2130;-7507459615\
    15089277471 -76 2131;808695051528304802725 -74 2132;-1917208736624297662807 -76 2133;100662589\
    0290226465173 -75 2134;-1970479123847462602369 -77 2135;-1448635811378311032891 -77 2136;-3269\
    987168442393848315 -77 2137;576527278234005389907 -75 2138;274690645992663530971 -77 2139;-235\
    2812747441648524949 -77 2140;-1689060754093193481509 -76 2141;-741946308847809295401 -77 2142;\
    788063357539527205263 -75 2143;1444475555402590746987 -77 2144;853710213889412428009 -76 2145"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (13 : Fin 265) 205 60 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (13 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (13 : Fin 265)) 81129638414606681695789005144064 true
    205 60 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1689060754093193481509 -76 8322412;-\
    2352812747441648524949 -77 8322411;576527278234005389907 -75 8322347;-32699871684423938483\
    15 -77 8322284;-1448635811378311032891 -77 8322283;853710213889412428009 -76 8322187;14444\
    75555402590746987 -77 8322124;788063357539527205263 -75 8322123;-741946308847809295401 -7\
    7 8322091;274690645992663530971 -77 8322059;-750745961515089277471 -76 8321388;-8973012492\
    974633605 -75 8321387;10890807838110373060279 -77 8321323;-312413113923057640023 -76 83212\
    60;1870327794586024843663 -77 8321259;-1970479123847462602369 -77 8321163;1006625890290226\
    465173 -75 8321100;-1917208736624297662807 -76 8321099;808695051528304802725 -74 8321067;-\
    6641553555243499566749 -77 8320364;-1752653301471005674849 -75 8320363;-108382315176743269\
    57613 -77 8320139;-7347433289695118259721 -77 8320076;-893419541000213403347 -74 8320075;-\
    2765898303915186803099 -77 8320011;-1443906801563366140358722179 -97 8319340;3588712655356\
    44554300577332795 -102 8319339;-82195618219380559488844487857 -102 8319115;-11004040014442\
    055739480347493 -103 8319052;-277360405466123030035234063001 -101 8319051;-246294873785013\
    2154587 -76 8123788;-880109262634324511759 -74 8123756;-5642340385386379253537 -77 8123755\
    \x3b-1889127911600541038949 -77 8123692;-324833956629940274857 -75 8123691;-37005778033765\
    57135683 -77 8123628;-165118115969491917021 -76 8123627;1265175505963849448651 -77 8123596\
    \x3b-4464493489390472949253 -77 8123595;612899709566658250539 -74 8123532;3570576936300432\
    143855 -76 8123531;1123397087731705988575 -76 8123500;-1296114839910570589699 -77 8123499;\
    1464930497439421146787 -77 8123468;3188337051860628214067 -77 8123467;-2456406434862205444\
    09 -77 8123404;730815046812654137029 -77 8123403;1648155822477226358133 -77 8122764;-47156\
    37316970068555163 -76 8122732;-1067438936192486802257 -74 8122731;-258610520686727414885 -\
    71 8122668;-11851016495802062568487 -77 8122667;-2296764493891459006057 -77 8122604;-23870\
    54772592305983251 -74 8122603;-1173630699668253280027 -74 8122572;-4296392316142613148267 \
    -76 8122571;9123797609962342165651 -77 8122508;-4091752762240298317911 -77 8122507;2400505\
    212955557706185 -76 8122476;-7527149442962454364143 -77 8122475;2171840539290069741647 -7\
    6 8122444;-7492550243557177106937 -77 8122443;-211097610386775106805 -77 8058252;-84240254\
    50572265999975 -77 8058220;-694505966712056885671 -77 8058219;-5460858295566360182857 -77 \
    8058156;-668658650986072991455 -75 8058155;-4182303540423107517115 -77 8058092;-1630611244\
    74031275579 -75 8058091;1025015525591279339125 -75 8057996;860883408899160274569 -75 80579\
    95;488096299865777387943 -75 8057964;-184179568387227697153 -73 8057963;284000101608123463\
    1783 -76 8057932;1598740188898683540183 -77 8057931;-3701227953446292405577 -77 8057868;-1\
    457799718758756418561 -77 8057867;-80637481641172505687 -72 8057228;-332548373641217746939\
    1 -77 8057196;213784753402280929651 -74 8057195;-47546789539611542578015 -77 8057132;-5383\
    1920227718570848219 -77 8057131;-6762044717417186651077 -75 8057068;-834384996674621279018\
    5 -75 8057067;-6496141513716609308525 -77 8056972;-13847268761228860256447 -77 8056971;-32\
    45865041775922718325 -75 8056940;660225197657711006667 -74 8056939;733292629995252066349 -\
    74 8056908;1343225553838345115677 -76 8056907;-1280054579192656936717 -75 7992684;-8375748\
    325659821240657 -76 7992683;8349396098746615161383 -77 7992619;-986438958441563988583 -74 \
    7992523;-58648550460967217273 -72 7992459;32555414417267872439 -76 7992396;-44917875734993\
    24891987 -77 7992395;-379747012538325923357 -75 7992331;1546215754545765035357141140805 -1\
    03 7991595;-765128863968324009213139926199 -102 7991594;265170866298315782706600219809 -10\
    1 7991593;615930594418190344451713564377 -102 7991497;-1476533096035795579720565831 -94 79\
    91372;-181169287179508904321331869733 -103 7991371;-103921802294857539789270230015 -101 79\
    91369;8714073674874278069083 -77 7927148;9205437999784613542905 -77 7927147;-1250878068765\
    986491893 -77 7927083;-1306279299662502405529 -76 7926923;4028677139119374449057 -77 79268\
    60;2025134188022051879187 -76 7926859;-2573038858937330569953 -77 7926795;-461966509034228\
    2976505 -77 7926059;-7994554431971491595689 -77 7926058;-2476684753359478094771 -76 792605\
    7;-778020212845033607521 -77 7925836;-4728223516220525976551 -76 7925835;-4063209259485584\
    065963 -77 7925833;-10524431943753099311303 -77 7337324;-5895904977099104004149 -77 733732\
    3;853710213889412428009 -76 7337259;2137174824975580799299 -76 7337196;1888707222244043013\
    275 -76 7337195;-3666845063724756978075 -77 7337163;4024388480211826053205 -77 7337131;576\
    527278234005389907 -75 7337099;-138004587557033179149 -72 7337036;-1176863952584194740667 \
    -77 7337035;-1132283655727644526213 -75 7336971;-6147232133153557501407 -77 7336300;288759\
    0158831408037059 -77 7336299;-1970479123847462602369 -77 7336235;5118857042348564133883 -7\
    6 7336172;1176879999395722256989 -75 7336171;8708986038388823344141 -77 7336139;-630736772\
    6027185686601 -77 7336107;10890807838110373060279 -77 7336075;-9115993485497470212501 -77 \
    7336012;-558076228704322677279 -76 7336011;-7987341339967978137829 -77 7271788;-1147689040\
    549879267275 -75 7271787;-1482238158886468390497 -74 7271723;-3547447755257131455259 -77 7\
    271660;-1828806901677179674133 -75 7271659;1197307974189592169533 -76 7271595;101967375341\
    7420166363 -77 7271563;-3823684478453031356913 -77 7271500;174881983193340110399 -76 72714\
    99;-89166741901495754979 -73 7271435;-549562215689889932710869498929 -103 7270764;65559376\
    649543047828852759195 -103 7270763;-1936869805323969394130584441177 -103 7270699;374943696\
    456977410323166568465 -103 7270636;-1076531961585958299460439837599 -103 7270635;-63978748\
    4477418345809444383811 -103 7270571;1772478568885208275152895465463 -103 7270539;-72914719\
    4418505983655422533063 -103 7270476;-470670787824349475176211680973 -103 7270475;-12912864\
    182082557891851 -77 7075212;-7651474714476510213511 -77 7075180;-1345347272453475966335 -7\
    4 7075179;-1889127911600541038949 -77 7075116;-324833956629940274857 -75 7075115;-33523330\
    36150548291759 -77 7075052;-453128044929935238617 -75 7075051;-576817651681293309117 -73 7\
    075020;-5308870369399307963503 -77 7075019;3951896154717959998861 -76 7074988;367020622020\
    0035633499 -77 7074987;612899709566658250539 -74 7074956;3570576936300432143855 -76 707495\
    5;2797394546326223229073 -77 7074924;2486591084145358582949 -77 7074923;231499116653512963\
    837 -75 7074892;1324960032893716021475 -76 7074891;-608953768553142738829 -74 7074828;-188\
    6065663917488174533 -77 7074827;-258610520686727414885 -71 7074092;1581813687620989657227 \
    -75 7074089;-13830766517285068781525 -77 7074028;-1415096041130874761121 -74 7074027;-5817\
    76283921640881285 -76 7074025;-1986638255045709768745 -76 7074023;-2232952850922392307637 \
    -75 7073993;-1803512747328792482217 -75 7073991;-2361956259254386394383 -76 7073961;704844\
    4134503802159353 -77 7073959;913448432925606100887 -74 7073900;-2875142800300887822433 -7\
    7 7073899;9123797609962342165651 -77 7073897;-4091752762240298317911 -77 7073895;288711264\
    3507435937545 -77 7073865;-2733078780710652593951 -77 7073863;-1209638369899525472069 -77 \
    7009676;-23364547396247231474589 -77 7009644;-3324890528244578081033 -77 7009643;-54608582\
    95566360182857 -77 7009580;-668658650986072991455 -75 7009579;-150599117220072195553 -73 7\
    009516;-338974021267374056689 -75 7009515;-1889872924864923600023 -76 7009452;263875527934\
    8045005681 -76 7009451;1025015525591279339125 -75 7009420;860883408899160274569 -75 700941\
    9;-876978776971228074777 -77 7009388;7202779599282462462091 -77 7009387;463137578284626767\
    891 -75 7009356;304988471490668320003 -74 7009355;-7960217313499239699619 -77 7009292;-135\
    849597355427645979 -74 7009291;-47546789539611542578015 -77 7008556;-156634092781018930950\
    5 -76 7008553;-18033552671428768721787 -75 7008492;-34210564651470688244059 -77 7008491;48\
    16000073740248110979 -75 7008489;3186027766687298005477 -77 7008487;1788940386881534638072\
    3 -77 7008425;511724439261212241417 -73 7008423;-287100788547644097865 -73 7008364;1359833\
    2320161346300289 -76 7008363;-6496141513716609308525 -77 7008361;-13847268761228860256447 \
    -77 7008359;18319056871712238858525 -77 7008329;9269725492735375913109 -76 7008327;-714631\
    0435566712348285 -77 6813036;-110721632176795483725 -72 6813035;2829874094548570851611 -7\
    7 6812908;312580507164988602749 -76 6812907;-1462449377438473841337 -76 6812875;4024388480\
    211826053205 -77 6812811;-1146159633382667884453 -77 6812748;2123217646829033533 -70 68127\
    47;-4803825268903241635823 -77 6812683;3105605261768111203537 -76 6811884;4270968735415742\
    176785 -76 6811883;-4645740210123378946465 -77 6811880;2923482208803306571479 -77 6811879;\
    2239425626162384922341 -77 6811847;-6307367726027185686601 -77 6811783;-849116725765135493\
    2455 -77 6811720;-2986480251994670198221 -77 6811719;-168223473090559821385 -74 6741260;30\
    2482130460563203787 -74 6741256;-1107878952883157167219 -77 6741228;1691147282674901339 -6\
    9 6741224;1197307974189592169533 -76 6741128;1339230433491254723435 -77 6741064;6776125055\
    4257038423 -73 6741004;-125520508342552995871 -76 6741000;-28546565693689042781780361333 -\
    102 6737132;-457152180389834499727911279473 -103 6737131;-107711263423667712960521985541 -\
    102 6737128;-652183154421746060772301906395 -103 6737127;-639787484477418345809444383811 -\
    103 6737031;-286106326559708432029214894439 -103 6736907;-111169300349240114287335647743 -\
    102 6736903;8349396098746615161383 -77 3012875;-189858947365988771810720812593 -103 301287\
    3;-1062654180713274987005307262037 -102 3012872;-295184012152114398938226940645 -100 30128\
    08;80010119330041326360106386781 -102 3012776;352616017915859264200088401413 -103 3012713;\
    720836919387491990909656526885 -103 3012712;-58648550460967217273 -72 3012680;-36151437919\
    115309659759987353 -99 3012648;1546215754545765035357141140805 -103 3010827;-8302708746647\
    21100290505882807 -102 3010825;487591991500220642081747899553 -101 3010824;182909873573385\
    4250837548891865 -102 3010760;-4570167604272096486771 -77 3010728;372396862770729467314165\
    05 -94 3010665;-441228268881418245381484034085 -103 3010664;-10392180229485753978927023001\
    5 -101 3010632;-1250878068765986491893 -77 2947339;342868191831549874552008879043 -103 294\
    7337;4021454727349981940688355116285 -104 2947336;4028677139119374449057 -77 2947177;20251\
    34188022051879187 -76 2947176;-5185597458262335381011 -77 2947112;-4619665090342282976505 \
    -77 2943243;-7994554431971491595689 -77 2943241;-2476684753359478094771 -76 2943240;-77802\
    0212845033607521 -77 2943081;-4728223516220525976551 -76 2943080;-4063209259485584065963 -\
    77 2943016;87061191806502210981 -75 2619659;-7986966706382293582677 -77 2619656;-741137973\
    890378560213 -76 2619595;-5552429273133228256981 -76 2619592;-422188440004417507125 -76 26\
    19591;-5120437794241428477143 -77 2619590;3951896154717959998861 -76 2619528;3670206220200\
    035633499 -77 2619526;550600370862811251923 -77 2619496;472838240506991146581 -74 2619494;\
    -2582461767882145328831 -76 2619432;-1308440355365071155781 -76 2619431;-53841698607319617\
    1117 -77 2619430;317014472408452793019 -77 2615563;4679098928006732270775 -77 2615560;1143\
    08548414114252417 -75 2615528;485979365730715611065 -73 2615499;2066930516524213836939 -7\
    5 2615496;689366821485028183833 -76 2615495;2283117489724237440283 -76 2615494;-2361956259\
    254386394383 -76 2615432;7048444134503802159353 -77 2615430;1253288518746866697363 -76 261\
    5400;2326003321330783270855 -76 2615398;-1456568435072703545749 -77 2615336;23797357314232\
    62256493 -76 2615334;-62408797469546897829 -73 2487659;1772717664901952388267 -77 2487563;\
    -7470260972837482737307 -76 2487499;-87956448396671390555 -74 2487496;-1315192280766260597\
    681 -76 2487494;-1889872924864923600023 -76 2487435;2638755279348045005681 -76 2487430;-21\
    29494680026473647021 -76 2487403;371002939915335250729 -77 2487398;-282936397643433762654\
    9 -77 2487371;10149652693478105616539 -77 2487366;-1913725859511981096001 -76 2487307;8411\
    67583026663019841 -77 2487302;-276141221551429218513 -76 2479467;8745888411672242565379 -7\
    7 2479371;22589484031373169913307 -77 2479307;-835164784485837083319 -77 2479304;147574973\
    9469050568269 -77 2479302;17889403868815346380723 -77 2479243;511724439261212241417 -73 24\
    79238;2097461887585346326865 -75 2479179;10957431529530502273621 -76 2479174;1245271583175\
    0222327733 -77 2479115;990812492362128849679 -73 2479110;-1678128626661582429400432502105 \
    -103 522439;-500567225428342333101745378389 -102 522438;80010119330041326360106386781 -10\
    2 522374;-128238940071806591449270449035 -103 522279;1022275680774348189177826799653 -103 \
    522278;36155228057970521044309 -77 514248;-1941383203756722541969 -77 514247;6628666079101\
    111274217 -76 514246;-4570167604272096486771 -77 514182;11549169786932895862213 -77 514087\
    \x3b-1937590403124014594109 -76 514086;-241923393301568269484264772669 -103 260295;2785921\
    753774026621601615496445 -104 260294;-2020688510128646370531 -77 27021868695322624;-158600\
    1728790464576939 -74 27021868695293952;-18983600635134351474433 -77 27021868695289920;5668\
    271193610515945925 -77 27021868695289857;-2401858973967154661341 -76 27021868693196800;-54\
    82405751520907270329 -76 27021868693193216;-4565940660149997550649 -76 27021868693192768;-\
    18483986787770345271283 -77 27021868693192705;-11449707608364618703439 -77 270218685589790\
    72;2342210989023287341705 -75 27021868558975488;-1494284799549083711805 -76 27021868558975\
    040;23237348944570211844513 -77 27021868558974984;-11361093615926127712253 -77 27021868426\
    858496;-1476523193928927068207 -77 27021868426854912;-929613982285223133077 -77 2702186842\
    6854464;7076498590139294862121 -77 27021868426854401;-263486802328606316503 -74 2702186842\
    4761344;-4384052990348172446531 -76 27021868424757760;338688717800556428193 -77 2702186842\
    4757312;2382533079939015318345 -77 27021868424757249"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 13 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ)
    orbit (13 : Fin 265) 13 252 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (13 : Fin 265)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (13 : Fin 265) 13 64 188 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (13 : Fin
      265) 77 64 124 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (13 : Fin
      265) 141 64 60 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq]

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

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows013Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows014Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 14 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "12499580793903 -49 1642;131332011\
    6192782362635 -75 1643;-23319825601401 -50 1648;-25487776857667 -51 1649;25494773549017 -51 16\
    46;-49721911850259 -50 1647;-2636509350543 -49 1650;2229876063911 -50 1651;-285274992323 -44 1\
    654;-36936388634075 -50 1655;-1259069824115 -49 1652;-8289034022721 -49 1653;-149379129035273 \
    -51 1656;-927694312716122228153 -76 1658;253823246556481750389 -77 1657;-44567798853158673612\
    7 -77 1659;642747920232853055761 -75 1660;-195836274299363461641 -73 1662;13839081259230242307\
    65 -75 1661;-5174583599509349976085 -77 1663;30794768645937 -51 1699;192485950619 -49 1700;-11\
    761982264253 -50 1697;-44945185463249 -50 1698;-17271345651539 -50 1701;-43679306651 -43 1702;\
    -41729991829853 -51 1705;-23336003688977 -50 1706;11957679077307 -51 1703;-9951379698057 -51 1\
    704;3942931603591 -50 1707;-3415365532469 -49 1709;-13223805552303 -49 1708;-11276338037007 -5\
    0 1710;-55828721907431 -51 1711;-68000602410753 -51 1713;-540934705579 -50 1712;-620470593087\
    5 -50 1714;37491799357 -45 1716;2416254853251 -50 1715;-5121464239825 -50 1717;-264388882903 -\
    50 1719;2168195915963 -50 1718;-35729980123319 -51 1720;-56527570970225 -51 1721;201086865911 \
    -47 1723;3782716904537 -49 1722;1430659033189 -47 1724;-29806824713041 -51 1725;-46796228575 -\
    50 1727;30099931669519 -51 1726;11066462285753 -50 1728;4084974147497 -50 1729;-1422363335050\
    7 -51 1666;82197219988645 -51 1667;210072478993 -49 1664;7542367736371 -49 1665;1555514645951 \
    -50 1668;8025234894109 -49 1669;2380366553651 -50 1672;50617630968541 -51 1673;45342231340603 \
    -51 1670;-22370940403597 -50 1671;-25867630928643 -50 1674"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (14 : Fin 265) 14 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (14 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (14 : Fin 265)) 81129638414606681695789005144064 true
    14 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "15230082178401 -51 1676;-3885\
    197900789 -50 1675;3481237627699 -50 1677;40313311698263 -51 1678;-40499267474011 -51 1680\
    \x3b5553298338413 -49 1679;-27181062369103 -51 1681;51888030855 -43 1683;3094919561967 -5\
    0 1682;19079089650267 -51 1684;7730074873841 -51 1686;1537343782963 -46 1685;761458052959\
    5 -50 1687;43281418394153 -51 1688;28892104473863 -51 1690;421716521389 -46 1689;-17072137\
    426149 -51 1691;10395800814677 -50 1692;20475775126027 -51 1694;445535919887 -45 1693;4258\
    28267377 -51 1695;8338842405203 -51 1696;2845466613619280598579 -77 1731;58898174313843018\
    6979 -77 1730;-359426049679320147517 -76 1732;-4888582235300500200363 -77 1734;25080408705\
    31845002599 -77 1733;5775494506075965275241 -77 1736;28222267072566087563 -73 1735;-659082\
    7301147 -51 1738;9694919473207 -51 1737;-4100591042317 -49 1739;13572726519575 -51 1740;28\
    15327792281 -51 1742;7088538144923 -51 1741;17652015491271 -51 1744;-4755658727285 -48 174\
    3;8510181967285 -50 1746;22033949892575 -51 1745;17533896059041 -50 1747;9764252439433 -5\
    0 1749;16195739273257 -50 1748;18864030267169 -51 1750;-28049046424899 -51 1752;1164745388\
    4947 -51 1751;-2200213417707 -51 1754;-847590035231 -48 1753;-14846732687091 -51 1755;1225\
    0072521357 -50 1756;3619231990717 -49 1758;11010893515449 -51 1757;-17614676221561 -51 175\
    9;10758966003895 -50 1761;-6097495689197 -50 1760;-38382691334663 -51 1764;40817236074967 \
    -51 1765;3849962602943 -49 1762;-4281404167687 -49 1763;-27538249153175 -50 1766;184881527\
    88727 -50 1767;17390030489441 -51 1770;-460944203647 -51 1771;-24893237257121 -51 1768;-28\
    194059565689 -51 1769"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (14 : Fin 265) 78 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (14 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (14 : Fin 265)) 81129638414606681695789005144064 true
    78 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-14962937169237 -49 1772;44617698\
    218483 -51 1774;5786790601495 -51 1773;33728064225905 -51 1775;80321487776271 -51 1776;4686405\
    434015 -51 1778;31469049929389 -50 1777;6010570870149 -49 1779;-3228917205227419915339 -77 178\
    1;690811382585793725661 -77 1780;33345574141190827945 -75 1782;-3049245554650774673693 -75 178\
    4;1852438064498788991549 -76 1783;-381096411305151171639 -76 1785;4534488519887145738731 -77 1\
    786;912883154757 -46 1788;-8179288113635 -50 1787;-2291040772139 -51 1789;-2668624634719 -49 1\
    790;11923416972847 -51 1792;6799630364071 -50 1791;-4551299275271 -48 1793;-10255396031939 -5\
    1 1794;50082774359429 -51 1828;369157287837 -49 1827;-11631858483511 -48 1829;43141629575001 -\
    51 1831;-34408202977689 -51 1830;58482882477971 -51 1832;-8507858926017 -51 1833;-305884557632\
    1 -51 1835;12862305684205 -51 1834;3979619290729 -51 1836;1391513675359 -50 1837;204185310011 \
    -46 1839;13825480927159 -49 1838;10289321585231 -49 1840;-6125384375403 -51 1841;3404082058607\
    9 -51 1843;1363869275075 -46 1842;42407829415007 -51 1844;29924052031981 -51 1846;171742170165\
    15 -49 1845;-13567687198157 -51 1847;12496063262015 -50 1848;-15096733793215 -50 1849;37799058\
    685289 -51 1851;22428502021327 -51 1850;18132971941495 -51 1852;-3660187293075 -51 1853;349249\
    36665809 -51 1855;3881889935787 -51 1854;4746966138523 -51 1856;-5945602331955 -51 1857;541452\
    2008971 -51 1858;17740453467105 -51 1796;7250555387707 -51 1795;38909194341789 -50 1797;204673\
    70594231 -51 1799;92137085598605 -51 1798;-35658537316085 -51 1800;-72299020448283 -51 1801;-2\
    4334938616509 -51 1803;-683500535995 -47 1802"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (14 : Fin 265) 142 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (14 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (14 : Fin 265)) 81129638414606681695789005144064 true
    142 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "9451985430983 -51 1804;2318527852\
    3677 -51 1805;-131329165603 -44 1807;64351130452739 -51 1806;-4048469881811 -50 1808;-18747827\
    93827 -50 1809;-20054528691045 -51 1811;-15113706697315 -51 1810;-19261272420797 -49 1812;-473\
    9794806781 -49 1814;19623933740715 -51 1813;7476748352043 -48 1815;-16215706704805 -51 1816;16\
    962043228867 -50 1817;-13571408763755 -51 1819;-13481141570091 -51 1818;48792074839 -51 1820;1\
    290672095411 -48 1821;15313609702975 -51 1823;37315960337837 -51 1822;454394077527 -48 1824;30\
    496671789155 -51 1825;-9545653182831 -50 1826;-1318740537526878395793 -76 1860;250612762776960\
    9771251 -77 1859;-3783056118500534949221 -77 1861;-1437323171240507570701 -76 1863;39469458351\
    91279349757 -77 1862;-298948046854968403879 -75 1865;-474076081993510912491 -75 1864;-89630483\
    23336985397581 -77 1866;-6694223057797 -49 1868;-5364972757031 -50 1867;-10007620037033 -50 18\
    69;8127096805469 -51 1870;-14470589790369 -50 1872;1209481811373 -49 1871;-53130481356103 -51 \
    1874;-30688112228927 -51 1873;-30882444150467 -50 1875;-16923298476913 -50 1877;2757726592377 \
    -48 1876;-3142113989033 -49 1878;9378396076841 -50 1880;9443413002685 -49 1879;1337155257125 -\
    48 1881;3036553056067 -51 1883;-5158112333349 -50 1882;-35695070416599 -51 1884;-127958910722\
    5 -49 1886;-147513083297 -46 1885;2256953653423 -50 1887;-856997959853 -49 1888;4326166626855 \
    -49 1890;14707329012567 -51 1889;3723656457669 -51 1891;-5701419105311 -49 1893;806692890659 -\
    48 1892;-1930994326099 -50 1894"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (14 : Fin 265) 206 59 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (14 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (14 : Fin 265)) 81129638414606681695789005144064 true
    206 59 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "4326166626855 -49 27025925568729088;1\
    4707329012567 -51 27025925566631936;2256953653423 -50 27025925499523072;-1279589107225 -4\
    9 27025925367402496;-147513083297 -46 27025925365305344;-1930994326099 -50 270259252310876\
    16;-5701419105311 -49 27025925098967040;806692890659 -48 27025925096869888;3723656457669 -\
    51 27025925029761024;-856997959853 -49 27025924962652160;9378396076841 -50 270259234212454\
    40;9443413002685 -49 27025923419148288;-3142113989033 -49 27025923352039424;-1692329847691\
    3 -50 27025923219918848;2757726592377 -48 27025923217821696;-35695070416599 -51 2702592308\
    3603968;3036553056067 -51 27025922951483392;-5158112333349 -50 27025922949386240;133715525\
    7125 -48 27025922882277376;-14470589790369 -50 27025921273761792;1209481811373 -49 2702592\
    1271664640;-10007620037033 -50 27025920936148992;-30882444150467 -50 27025920936120320;-66\
    94223057797 -49 27025920804028416;-53130481356103 -51 27025920803999744;-5364972757031 -5\
    0 27025920801931264;-30688112228927 -51 27025920801902592;8127096805469 -51 27025920667684\
    864;-3783056118500534949221 -77 27025918788632640;-8963048323336985397581 -77 270259187886\
    32584;-1437323171240507570701 -76 27025918786535432;3946945835191279349757 -77 27025918778\
    146824;-1318740537526878395793 -76 27025918652317760;-298948046854968403879 -75 2702591865\
    2317704;2506127627769609771251 -77 27025918643929152;-474076081993510912491 -75 2702591864\
    3929096;3881889935787 -51 27025715182469120;3139909148049 -47 27025715115360256;3731596033\
    7837 -51 27025715113263104;5414522008971 -51 27025715048251392;-9545653182831 -50 27025715\
    046154240;-5945602331955 -51 27025714914033664;30496671789155 -51 27025714911936512;474696\
    6138523 -51 27025714846924800;454394077527 -48 27025714844827648;18132971941495 -51 270257\
    14779815936;48792074839 -51 27025714777718784;22428502021327 -51 27025714712707072;-135714\
    08763755 -51 27025714710609920;37799058685289 -51 27025714645598208;-13481141570091 -51 27\
    025714643501056;-3660187293075 -51 27025714511380480;1290672095411 -48 27025714509283328;-\
    15096733793215 -50 27025712900767744;17174217016515 -49 27025712896573440;14729053245441 -\
    49 27025712766550016;-16215706704805 -51 27025712764452864;10964872804857 -51 270257127623\
    55712;19623933740715 -51 27025712758161408;-13567687198157 -51 27025712695246848;747674835\
    2043 -48 27025712691052544;1363869275075 -46 27025712565223424;-20054528691045 -51 2702571\
    2563126272;42407829415007 -51 27025712561029120;-19261272420797 -49 27025712556834816;3404\
    0820586079 -51 27025712493920256;-15113706697315 -51 27025712489725952;13825480927159 -49 \
    27025646462992384;-321131352401 -46 27025646395883520;64351130452739 -51 27025646393786368\
    \x3b-6125384375403 -51 27025646328774656;-1874782793827 -50 27025646326677504;102893215852\
    31 -49 27025646194556928;-4048469881811 -50 27025646192459776;3979619290729 -51 2702564606\
    0339200;9451985430983 -51 27025646058242048;12862305684205 -51 27025645993230336;-24334938\
    616509 -51 27025645991133184;-3058845576321 -51 27025645926121472;-683500535995 -47 270256\
    45924024320;1391513675359 -50 27025645791903744;23185278523677 -51 27025645789806592;-8507\
    858926017 -51 27025644181258304;-34408202977689 -51 27025644177064000;369157287837 -49 270\
    25643845746688;3975562510577 -47 27025643845713984;17740453467105 -51 27025643843616832;-1\
    1631858483511 -48 27025643841552384;-1727017246289 -48 27025643841519680;38909194341789 -5\
    0 27025643837325376;-35658537316085 -51 27025643833131072;92137085598605 -51 2702564383103\
    3920;50082774359429 -51 27025643774410816;7250555387707 -51 27025643763925056;361923199071\
    7 -49 27025440237453312;11010893515449 -51 27025440235356160;10758966003895 -50 2702544003\
    6126720;-6097495689197 -50 27025440034029568;-17614676221561 -51 27025439966920704;-148467\
    32687091 -51 27025439899811840;-2200213417707 -51 27025439767691264;-847590035231 -48 2702\
    5439765594112;12250072521357 -50 27025439631376384;-28049046424899 -51 27025437888643072;1\
    1647453884947 -51 27025437886545920;9764252439433 -50 27025437882351616;16195739273257 -5\
    0 27025437880254464;18864030267169 -51 27025437813145600;17533896059041 -50 27025437746036\
    736;8510181967285 -50 27025437613916160;22033949892575 -51 27025437611819008;281532779228\
    1 -51 27025358498856960;7088538144923 -51 27025358492565504;17652015491271 -51 27025358431\
    748096;-4755658727285 -48 27025358425456640;-4100591042317 -49 27025358291238912;135727265\
    19575 -51 27025358157021184;-6590827301147 -51 27025358029094912;9694919473207 -51 2702535\
    8022803456;-10255396031939 -51 27023655542226944;11923416972847 -51 27023655540129792;6799\
    630364071 -50 27023655538032640;-4551299275271 -48 27023655403814912;912883154757 -46 2702\
    3655271694336;-8179288113635 -50 27023655269597184;-2291040772139 -51 27023655202488320;-2\
    668624634719 -49 27023655135379456;4534488519887145738731 -77 27023650978795520;-322891720\
    5227419915339 -77 27023650976698368;690811382585793725661 -77 27023650974601216;-304924555\
    4650774673693 -75 27023650968309760;1852438064498788991549 -76 27023650966212608;333455741\
    41190827945 -75 27023650907521024;-381096411305151171639 -76 27023650899103744;-3594260496\
    79320147517 -76 27023646683824640;5775494506075965275241 -77 27023646681727488;-4888582235\
    300500200363 -77 27023646679630336;28222267072566087563 -73 27023646673338880;250804087053\
    1845002599 -77 27023646671241728;2845466613619280598579 -77 27023646545412608;588981743138\
    430186979 -77 27023646537024000;6010570870149 -49 27023586822750208;4686405434015 -51 2702\
    3586820653056;31469049929389 -50 27023586818555904;44617698218483 -51 27023586552217600;57\
    86790601495 -51 27023586550120448;891012125017 -44 27023586415902720;-14962937169237 -49 2\
    7023578232815616;-460944203647 -51 27023578230718464;-28194059565689 -51 27023578228621312\
    \x3b40817236074967 -51 27023577962283008;-4281404167687 -49 27023577960185856;184881527887\
    27 -50 27023577825968128;4084974147497 -50 27023243225366528;30099931669519 -51 2702324322\
    1172224;8338842405203 -51 27023243091148800;42515107240383 -51 27023243086954496;425828267\
    377 -51 27023243084857344;445535919887 -45 27023243082760192;1430659033189 -47 27023243019\
    845632;-17072137426149 -51 27023243015651328;3782716904537 -49 27023242952736768;288921044\
    73863 -51 27023242948542464;-26589434858465 -51 27023242818519040;10395800814677 -50 27023\
    242816421888;421716521389 -46 27023242814324736;-56527570970225 -51 27023234635431936;2168\
    195915963 -50 27023234631237632;-35729980123319 -51 27023234564128768;43281418394153 -51 2\
    7023234501214208;7201297108035 -51 27023234497019904;7614580529595 -50 27023234494922752;1\
    537343782963 -46 27023234492825600;-5121464239825 -50 27023234429911040;19079089650267 -5\
    1 27023234425716736;2416254853251 -50 27023234362802176;51888030855 -43 27023234358607872;\
    37491799357 -45 27023234228584448;3094919561967 -50 27023234224390144;-540934705579 -50 27\
    023103773147136;-6204705930875 -50 27023103638929408;-27124967471191 -49 27023103504711680\
    \x3b-27181062369103 -51 27023103500517376;5553298338413 -49 27023103496323072;-11276338037\
    007 -50 27023103437602816;3481237627699 -50 27023103429214208;-55828721907431 -51 27023103\
    370493952;40313311698263 -51 27023103362105344;-13223805552303 -49 27023103303385088;15230\
    082178401 -51 27023103294996480;-3415365532469 -49 27023103169167360;-3885197900789 -50 27\
    023103160778752;-9951379698057 -51 27023086593249280;-43679306651 -43 27023086257733632;39\
    42931603591 -50 27023086257704960;-44945185463249 -50 27023086123515904;3945623590587 -51 \
    27023086123487232;8025234894109 -49 27023086119292928;82197219988645 -51 27023086115098624\
    \x3b-25867630928643 -50 27023086113001472;-22370940403597 -50 27023086108807168;1924859506\
    19 -49 27023085989269504;7542367736371 -49 27023085974589440;-8307963988299165362341 -77 2\
    7022143573229568;1383908125923024230765 -75 27022143571132416;-445677988531586736127 -77 2\
    7022143504023552;357801527749583883369 -76 27022143304794112;253823246556481750389 -77 270\
    22143302696960;2229876063911 -50 27022126126993408;-25487776857667 -51 27022126124896256;-\
    49721911850259 -50 27022126122799104;-149379129035273 -51 27022126120701952;-3693638863407\
    5 -50 27022126116507648;-8289034022721 -49 27022126114410496;1313320116192782362635 -75 27\
    021868693225472;-285274992323 -44 22518131559764480;-36969258722551 -51 22518131559763976;\
    17390030489441 -51 22518131559763969;12499580793903 -49 22518131557670912;-1259069824115 -\
    49 22518131557667328;45342231340603 -51 22518131557666880;11957679077307 -51 2251813155766\
    6824;-24893237257121 -51 22518131557666817;-2636509350543 -49 22518131490558464;1555514645\
    951 -50 22518131490558016;-17271345651539 -50 22518131490557960;-27538249153175 -50 225181\
    31490557953;-23319825601401 -50 22518131358437888;30794768645937 -51 22518131358437440;-14\
    223633350507 -51 22518131358437384;-38382691334663 -51 22518131358437377;25494773549017 -5\
    1 22518131356340736;210072478993 -49 22518131356340288;-11761982264253 -50 225181313563402\
    32;3849962602943 -49 22518131356340225"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 14 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ)
    orbit (14 : Fin 265) 14 251 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (14 : Fin 265)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (14 : Fin 265) 14 64 187 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (14 : Fin
      265) 78 64 123 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (14 : Fin
      265) 142 64 59 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq]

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

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows014Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows015Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 15 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "468464873786603387922301226797 -1\
    02 1895;-2134984985557924982829 -77 1899;-7907575121336036887899 -77 1900;-5399088720351144037\
    107 -77 1897;-2234080516724022733473 -75 1898;-1644496666992063284855 -75 1901;222019438330446\
    1724821 -77 1902;-208787901095915158815 -76 1905;-2120782503620230068567 -77 1906;-65424512956\
    45889686005 -77 1903;947357736528325028843 -74 1904;-3764964109797224611839 -77 1907;334968321\
    893681253746332067221 -103 1909;169799868706036158716501483319 -103 1908;637371842887353726078\
    83577721 -100 1910;-39557596865576573772983143503 -101 1911;-311812549093481687318320816627 -1\
    03 1913;-136168491392177539713477252857 -103 1912;-703736752594426265964489485409 -102 1914;44\
    6210621404537905301 -75 1950;13826614100420145226267 -77 1951;238385546535502968847 -76 1948;2\
    385711051855122562969 -76 1949;985449911771936867101 -75 1952;3404133256134412614195 -76 1953;\
    -8733778039536980538467 -77 1956;-6520158411300664305501 -77 1957;-1315325855105661793911 -76 \
    1954;86753290017604399535 -76 1955;13966525792974304743129 -77 1958;-1601042477958222723789 -7\
    6 1960;-1309370190332830123845 -76 1959;-183829180767825416631 -72 1961;-306031793908204849212\
    9 -77 1962;-7582677476882957641031 -77 1964;-467032824703041772917 -75 1963;-38371930646556009\
    3419 -75 1965;3195247952749414473475 -77 1967;557667842997962631529 -74 1966;-4334318387150660\
    147835 -77 1968;-40849147626055958079 -76 1970;513008566569622297285 -75 1969;-246189269504147\
    4485 -72 1971;68397593772709519759 -73 1972;1217151837720429140415 -76 1974;119345737073625899\
    6479 -77 1973;1564538946088725659993 -75 1975;-2208918399347034633693 -76 1976;-41394024265110\
    0516551 -76 1978;-2531646991896875887489 -77 1977;-4643829280976470109223 -77 1979;-5163766153\
    53558627451 -77 1980;-1439982310209378122369 -75 1917;9443388388206816512963 -77 1918;-5694285\
    91427536634277 -74 1915;5631346820320217182199 -76 1916;224679724924287383289 -77 1919;2994560\
    714676738907567 -77 1920;51463005713098941571 -77 1923;3341349625401265207659 -76 1924;-196733\
    4344885798970327 -77 1921;1119309890233255252695 -77 1922;527979991162559414287 -73 1925;14184\
    6464326945994305 -73 1927"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (15 : Fin 265) 15 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (15 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (15 : Fin 265)) 81129638414606681695789005144064 true
    15 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-540826149281443128053 -77 19\
    26;451572794260268845885 -74 1928;3207795670811717044267 -77 1929;-1223934999540679042116\
    5 -77 1931;-152394905227642908179 -74 1930;-2911024921796901320031 -77 1932;58291693607580\
    147027 -75 1934;-3351342190385620516829 -77 1933;130848438765018986127 -75 1935;-206744746\
    5194180642371 -77 1937;4663177228602710664897 -77 1936;1011856535142484749765 -75 1938;125\
    5639611681981379425 -76 1939;3270436729899908872637 -77 1941;1039855947375436455913 -77 19\
    40;1359522368957089578803 -77 1942;-1064530075309741164241 -77 1943;-11079390332090947656\
    7 -74 1945;-1491082223794644327601 -77 1944;-2566004897797111057037 -77 1946;-170859118636\
    8955119469 -77 1947;37315811873946513694841093163 -102 1982;-19205559491747507829134619219\
    1 -102 1981;-317060003882091535160970025429 -103 1983;-505771211980162009139465733509 -10\
    3 1985;-135913907589856838495318753153 -102 1984;565779473371616518260305288783 -102 1987;\
    7216566321701698510064007451 -97 1986;-2037976825284286483369 -77 1989;9350749696331878283\
    89 -77 1988;-272703897413546598359 -76 1990;272214197528119062795 -76 1991;341147469694786\
    03897 -71 1993;-428195554649691779407 -77 1992;120974410282808074253 -74 1995;451585216401\
    610543361 -77 1994;-2019029708279340999709 -77 1997;-17217242572238991807 -76 1996;-467275\
    611345726050815 -77 1998;213941470743203476297 -75 2000;814301158051132623183 -77 1999;200\
    502080949764091555 -77 2001;702284890797345147901 -74 2003;1765399083666274832065 -75 2002\
    \x3b-3337779873178286163061 -77 2005;-239586113361745418841 -74 2004;173915746098309765191\
    7 -77 2006;1617997098655389111139 -77 2007;-453282302411514222139 -77 2009;-61343917720518\
    5773131 -75 2008;-1573124113229502311083 -77 2010;-73515408000116595461 -74 2012;622578339\
    3129443853 -76 2011;-2555137345514218570849 -77 2015;4333913048292797018515 -77 2016;30338\
    9581361164714485 -74 2013;-3750854617459257087457 -76 2014;182054796888187433915 -72 2017;\
    -3170119280144687483275 -76 2018;907741201574809061129 -75 2021;-3312143240911910148989 -7\
    6 2022;-5014396152233979324895 -76 2019;-143384262640215569403 -73 2020;-26216201116711696\
    76929 -77 2023"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (15 : Fin 265) 79 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (15 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (15 : Fin 265)) 81129638414606681695789005144064 true
    79 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "4633672407140687175607 -77 2025;5\
    85417920787760400481 -76 2024;800007363633414461287 -76 2026;1989413793312273894561 -75 2027;4\
    804864913069676795595 -76 2029;-230790710558716009465 -77 2028;146334330368585375753 -75 2030;\
    -402301068830695570518593767495 -103 2032;-48620135289238724309490727203 -103 2031;-6692110752\
    08834918173458373561 -103 2033;-816650895906365643814161505155 -103 2035;-13011155044723932054\
    4674210567 -102 2034;320664940632545180373792463639 -102 2036;507938789559738100599019561421 -\
    101 2037;-1032876105667305245081 -75 2039;-285112359570072429375 -76 2038;-2055023288736179373\
    7 -76 2040;-46614396891176226797 -73 2041;-988039532171082068613 -76 2043;-1984329466029985410\
    239 -75 2042;-5987698937268516303971 -77 2044;1927206096550543881699 -76 2045;1964398151624419\
    539189 -76 2079;-3342944960531632149291 -77 2078;-1632534402415951781617 -75 2080;-99865753957\
    88200037917 -77 2082;1607683595427878990239 -75 2081;-5201351154026395592801 -76 2083;-8151319\
    705269614718503 -76 2084;2043953947292959361899 -76 2086;422576588293086313179 -77 2085;549478\
    594819455562287 -75 2087;-100798647466590232739 -74 2088;131534730136761648215 -77 2090;104365\
    9530839135245675 -76 2089;285522471648463929563 -76 2091;-994589960898357675125 -76 2092;-1835\
    657291449091077943 -77 2094;-4333654743627274484941 -77 2093;-1960346360659151836267 -77 2095;\
    699552379360895743769 -77 2097;1846200232993326030945 -76 2096;-3606965426280863748465 -76 209\
    8;1519231651756806954569 -76 2099;-6144832605258251465965 -77 2100;100420146990018554527 -73 2\
    102;-174164073549431332231 -76 2101;117125530677977641931 -74 2103;1523530482381709716415 -76 \
    2104;3189206663710472276085 -77 2106;530904255672736776775 -77 2105;-692512342950087865105 -7\
    7 2107;-1424723132060745298315 -77 2108;-1100071133757242405559 -77 2109;478795619077337941525\
    5 -77 2047;1876979050287930693141 -76 2046;-958909051251726957161 -77 2048;-738838294046924337\
    743 -75 2050;-13914153632518338513 -75 2049;-22756278822810492387181 -77 2051;-244666415425318\
    42789945 -77 2052;208085206915384512817 -77 2054;1377471579170729176657 -76 2053;1839197709683\
    065645285 -77 2055"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (15 : Fin 265) 143 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (15 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (15 : Fin 265)) 81129638414606681695789005144064 true
    143 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "683999523064808714745 -75 2056;45\
    2288874324971837639 -77 2058;4857277865187168356841 -77 2057;75183729324939948741 -74 2059;-68\
    644655985519612531 -75 2060;7117638995578480540637 -77 2062;4694748273511422565179 -77 2061;33\
    1133714537360784467 -75 2063;-1622635417335362253051 -75 2065;2623136034099494162435 -77 2064;\
    -81262919326867366605 -75 2066;-940260565020356679053 -75 2067;-3110952146442116780367 -77 206\
    8;43821052096524538861 -74 2070;1088750080209401315519 -76 2069;2995935136415873992011 -77 207\
    1;-323539764288300003489 -76 2072;2566585953613570228977 -77 2074;804201329165836417601 -77 20\
    73;1597220097211608393767 -77 2075;1544190940286540241059 -76 2076;-2985814057764667182815 -7\
    7 2077;-306083710770253233348163092525 -103 2111;-137750286904728936660205864201 -103 2110;962\
    10597475151033949185067065 -102 2112;142064947246118769192552813213 -102 2114;5499552352501795\
    15572161421611 -103 2113;131861473453335057905616622947 -103 2116;-464385944552592861573223289\
    89 -100 2115;-138008731369948084901539074705 -99 2117;-1085042745664696389719 -75 2119;-210217\
    9160039757781055 -76 2118;-1086161032723062820897 -77 2120;-415238580134211205387 -77 2121;-50\
    96857068048124278507 -77 2123;-3569499425938949324971 -77 2122;-7238836501849935929497 -77 212\
    5;-1308625607339396968559 -75 2124;-10428599484878007708817 -77 2126;-370255234162861951703 -7\
    7 2128;5861314227958836172765 -77 2127;1122653542356473202221 -74 2129;-168962544939148922560\
    5 -77 2131;-37181678678246577083 -74 2130;118974074251627374739 -73 2132;-9791782778088975741\
    9 -73 2134;-769098010447667746927 -76 2133;-1530916857294072355855 -77 2135;295593069601509863\
    407 -76 2137;566987093833276034481 -77 2136;730531216782163620341 -76 2138;8113418438300624791\
    1 -74 2139;-1709663182240726862321 -77 2141;3189453214792031201 -68 2140;72268027949608737191 \
    -77 2142;5888160368515547875 -74 2144;-1379142038845021043553 -76 2143;1274999640845456169837 \
    -77 2145"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (15 : Fin 265) 207 58 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (15 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (15 : Fin 265)) 81129638414606681695789005144064 true
    207 58 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1709663182240726862321 -77 8322412;3\
    189453214792031201 -68 8322411;730531216782163620341 -76 8322347;295593069601509863407 -7\
    6 8322284;566987093833276034481 -77 8322283;1274999640845456169837 -77 8322187;58881603685\
    15547875 -74 8322124;-1379142038845021043553 -76 8322123;72268027949608737191 -77 8322091;\
    81134184383006247911 -74 8322059;-1689625449391489225605 -77 8321388;-3718167867824657708\
    3 -74 8321387;1122653542356473202221 -74 8321323;-370255234162861951703 -77 8321260;586131\
    4227958836172765 -77 8321259;-1530916857294072355855 -77 8321163;-97917827780889757419 -7\
    3 8321100;-769098010447667746927 -76 8321099;118974074251627374739 -73 8321067;-5096857068\
    048124278507 -77 8320364;-3569499425938949324971 -77 8320363;-5757380258800535264857 -76 8\
    320139;-11579007484508721488373 -77 8320076;-4719430374718551718173 -76 8320075;-415238580\
    134211205387 -77 8320011;142064947246118769192552813213 -102 8319340;549955235250179515572\
    161421611 -103 8319339;-1007859253484433645263127530575 -102 8319115;-87111118658459087721\
    273234789 -102 8319052;-509259042546803225918784496113 -103 8319051;530904255672736776775 \
    -77 8123788;2877896308662021252531 -76 8123756;804201329165836417601 -77 8123755;-11000711\
    33757242405559 -77 8123692;-2985814057764667182815 -77 8123691;-1424723132060745298315 -7\
    7 8123628;1544190940286540241059 -76 8123627;-692512342950087865105 -77 8123596;1597220097\
    211608393767 -77 8123595;117125530677977641931 -74 8123532;2995935136415873992011 -77 8123\
    531;-174164073549431332231 -76 8123500;43821052096524538861 -74 8123499;100420146990018554\
    527 -73 8123468;1088750080209401315519 -76 8123467;1523530482381709716415 -76 8123404;-323\
    539764288300003489 -76 8123403;1846200232993326030945 -76 8122764;-5790989289980553268435 \
    -77 8122732;2623136034099494162435 -77 8122731;-6144832605258251465965 -77 8122668;-311095\
    2146442116780367 -77 8122667;1519231651756806954569 -76 8122604;-940260565020356679053 -7\
    5 8122603;-3606965426280863748465 -76 8122572;-81262919326867366605 -75 8122571;-196034636\
    0659151836267 -77 8122508;331133714537360784467 -75 8122507;-4333654743627274484941 -77 81\
    22476;7117638995578480540637 -77 8122475;-1835657291449091077943 -77 8122444;4694748273511\
    422565179 -77 8122443;1043659530839135245675 -76 8058252;291911802230866742927 -76 8058220\
    \x3b4857277865187168356841 -77 8058219;-994589960898357675125 -76 8058156;-686446559855196\
    12531 -75 8058155;285522471648463929563 -76 8058092;75183729324939948741 -74 8058091;54947\
    8594819455562287 -75 8057996;1839197709683065645285 -77 8057995;422576588293086313179 -77 \
    8057964;208085206915384512817 -77 8057963;2043953947292959361899 -76 8057932;1377471579170\
    729176657 -76 8057931;-100798647466590232739 -74 8057868;683999523064808714745 -75 8057867\
    \x3b1607683595427878990239 -75 8057228;-12941928571975897388889 -77 8057196;-1391415363251\
    8338513 -75 8057195;-8151319705269614718503 -76 8057132;-24466641542531842789945 -77 80571\
    31;-5201351154026395592801 -76 8057068;-22756278822810492387181 -77 8057067;-1632534402415\
    951781617 -75 8056972;-958909051251726957161 -77 8056971;-3342944960531632149291 -77 80569\
    40;4787956190773379415255 -77 8056939;1964398151624419539189 -76 8056908;18769790502879306\
    93141 -76 8056907;-988039532171082068613 -76 7992684;-1984329466029985410239 -75 7992683;1\
    927206096550543881699 -76 7992619;-5987698937268516303971 -77 7992523;-2055023288736179373\
    7 -76 7992459;-1032876105667305245081 -75 7992396;-285112359570072429375 -76 7992395;-4661\
    4396891176226797 -73 7992331;507938789559738100599019561421 -101 7991595;-8166508959063656\
    43814161505155 -103 7991594;-130111550447239320544674210567 -102 7991593;32066494063254518\
    0373792463639 -102 7991497;-402301068830695570518593767495 -103 7991372;-48620135289238724\
    309490727203 -103 7991371;-669211075208834918173458373561 -103 7991369;4804864913069676795\
    595 -76 7927148;-230790710558716009465 -77 7927147;146334330368585375753 -75 7927083;80000\
    7363633414461287 -76 7926923;4633672407140687175607 -77 7926860;585417920787760400481 -76 \
    7926859;1989413793312273894561 -75 7926795;-2621620111671169676929 -77 7926059;-3312143240\
    911910148989 -76 7926058;-143384262640215569403 -73 7926057;4333913048292797018515 -77 792\
    5836;-3750854617459257087457 -76 7925835;-3170119280144687483275 -76 7925833;-540736371163\
    060271115 -75 7337324;-205189165711805779403 -75 7337323;1274999640845456169837 -77 733725\
    9;-33813623815800523793 -73 7337196;-343229063862972899925 -74 7337195;-375214021319973393\
    473 -75 7337163;1739157460983097651917 -77 7337131;730531216782163620341 -76 7337099;-2746\
    593733975266436247 -77 7337036;-1349701813060687316247 -77 7337035;2267070573719439094427 \
    -77 7336971;-833859566418675320417 -77 7336300;516847728625160006519 -77 7336299;-15309168\
    57294072355855 -77 7336235;506449235235565633063 -74 7336172;2761700156884881917203 -76 73\
    36171;2104087268975802087379 -77 7336139;-467275611345726050815 -77 7336107;11226535423564\
    73202221 -74 7336075;-597321235610550737853 -75 7336012;5826879742814358189151 -77 7336011\
    \x3b-2913513262001493629099 -77 7271788;-1998847490294320552189 -76 7271787;-1042859948487\
    8007708817 -77 7271723;-6271041219587471335473 -77 7271660;-4782917212955977330875 -77 727\
    1659;-272703897413546598359 -76 7271595;-1086161032723062820897 -77 7271563;-6378147807943\
    072042245 -77 7271500;-3269283350446327733721 -77 7271499;129189814922026920203 -77 727143\
    5;-221641317487924470754360107083 -103 7270764;278127420070465838581523915305 -103 7270763\
    \x3b-138008731369948084901539074705 -99 7270699;1263420420196568094426227200513 -103 72706\
    36;11293936118354301923189730619 -100 7270635;-317060003882091535160970025429 -103 7270571\
    \x3b96210597475151033949185067065 -102 7270539;-231452087022360205958480906199 -103 727047\
    6;-521861476739679093242898248583 -103 7270475;-1000371368112069555357 -76 7075212;1262987\
    78295455176857 -72 7075180;-42930055914300494375 -73 7075179;-1100071133757242405559 -77 7\
    075116;-2985814057764667182815 -77 7075115;-970549873707151962883 -76 7075052;137979069420\
    4125362649 -77 7075051;-667042702990819746791 -74 7075020;-484392400292751331635 -76 70750\
    19;1564538946088725659993 -75 7074988;1359522368957089578803 -77 7074987;11712553067797764\
    1931 -74 7074956;2995935136415873992011 -77 7074955;845129223637396332017 -77 7074924;3621\
    005146672105183525 -77 7074923;2020513013640577576631 -76 7074892;3217356107794239086951 -\
    77 7074891;-342693958482662458639 -75 7074828;-1711609603886341171219 -77 7074827;-6144832\
    605258251465965 -77 7074092;2872217366132570625515 -76 7074089;1021872657434849444915 -77 \
    7074028;-624881518358731978681 -76 7074027;-1985033762606711456741 -75 7074025;18215783156\
    75551206833 -75 7074023;-3646355709401527340225 -76 7073993;116324201976952172895 -72 7073\
    991;-4334318387150660147835 -77 7073961;130848438765018986127 -75 7073959;1276880003564265\
    67291 -77 7073900;7350805770008801128745 -77 7073899;-1960346360659151836267 -77 7073897;3\
    31133714537360784467 -75 7073895;339897665325080848883 -75 7073865;671703041562901024175 -\
    76 7073863;109593881433051699841 -76 7009676;-9619101933914007288171 -76 7009644;363811862\
    3366025091409 -77 7009643;-994589960898357675125 -76 7009580;-68644655985519612531 -75 700\
    9579;-481916141282656257275 -76 7009516;-2309555087197381730103 -77 7009515;-1838291807678\
    25416631 -72 7009452;451572794260268845885 -74 7009451;549478594819455562287 -75 7009420;1\
    839197709683065645285 -77 7009419;-2196163792372573934511 -77 7009388;24776286361465204216\
    97 -77 7009387;221455734667368319055 -75 7009356;2214117009060015225261 -77 7009355;-38667\
    07118814770354041 -77 7009292;5943793763070951903247 -77 7009291;-8151319705269614718503 -\
    76 7008556;3302120480873362380013 -76 7008553;-10451409028805164616209 -76 7008492;-143085\
    98964209541758589 -77 7008491;-399355866639813477471 -72 7008489;1063653275703181898643 -7\
    7 7008487;3404133256134412614195 -76 7008425;2994560714676738907567 -77 7008423;1428477143\
    178612976647 -77 7008364;7115672289490097964109 -76 7008363;-1632534402415951781617 -75 70\
    08361;-958909051251726957161 -77 7008359;17755410403668984304645 -77 7008329;1877081467652\
    036968835 -74 7008327;-453282302411514222139 -77 6813036;-613439177205185773131 -75 681303\
    5;-73515408000116595461 -74 6812908;6225783393129443853 -76 6812907;-157312411322950231108\
    3 -77 6812875;1739157460983097651917 -77 6812811;-3337779873178286163061 -77 6812748;-2395\
    86113361745418841 -74 6812747;1617997098655389111139 -77 6812683;702284890797345147901 -7\
    4 6811884;1765399083666274832065 -75 6811883;213941470743203476297 -75 6811880;81430115805\
    1132623183 -77 6811879;200502080949764091555 -77 6811847;-467275611345726050815 -77 681178\
    3;-2019029708279340999709 -77 6811720;-17217242572238991807 -76 6811719;341147469694786038\
    97 -71 6741260;-428195554649691779407 -77 6741256;120974410282808074253 -74 6741228;451585\
    216401610543361 -77 6741224;-272703897413546598359 -76 6741128;272214197528119062795 -76 6\
    741064;-2037976825284286483369 -77 6741004;935074969633187828389 -77 6741000;5657794733716\
    16518260305288783 -102 6737132;-505771211980162009139465733509 -103 6737131;72165663217016\
    98510064007451 -97 6737128;-135913907589856838495318753153 -102 6737127;-31706000388209153\
    5160970025429 -103 6737031;37315811873946513694841093163 -102 6736907;-1920555949174750782\
    91346192191 -102 6736903;1927206096550543881699 -76 3012875;-44442497027566722986909778789\
    1 -103 3012873;-668832876460173182984330286841 -103 3012872;-90465058942147496202697573488\
    1 -102 3012808;63737184288735372607883577721 -100 3012776;57707753477373985991822075285 -1\
    03 3012713;131532735579821980450348523319 -103 3012712;-20550232887361793737 -76 3012680;-\
    52070553751224446589595257935 -101 3012648;507938789559738100599019561421 -101 3010827;-95\
    8974200515395171134334983043 -103 3010825;124192855552869465489009646841 -102 3010824;1943\
    33708427913673347114343191 -102 3010760;2220194383304461724821 -77 3010728;-93296945221821\
    9168327591004231 -103 3010665;-648326557536767392923681945891 -103 3010664;-66921107520883\
    4918173458373561 -103 3010632;146334330368585375753 -75 2947339;4804864913069676795595 -7\
    6 2947337;460720822582929269575396527917 -102 2947336;4633672407140687175607 -77 2947177;5\
    85417920787760400481 -76 2947176;4778834950257962250409 -76 2947112;-262162011167116967692\
    9 -77 2943243;-3312143240911910148989 -76 2943241;-143384262640215569403 -73 2943240;43339\
    13048292797018515 -77 2943081;-3750854617459257087457 -76 2943080;-3170119280144687483275 \
    -76 2943016;-516376615353558627451 -77 2619659;-2531646991896875887489 -77 2619656;-170859\
    1186368955119469 -77 2619595;-6358060992845946954861 -77 2619592;-2566004897797111057037 -\
    77 2619591;-1491082223794644327601 -77 2619590;1564538946088725659993 -75 2619528;13595223\
    68957089578803 -77 2619526;1193457370736258996479 -77 2619496;3270436729899908872637 -77 2\
    619494;-495883280813302746639 -75 2619432;-1064530075309741164241 -77 2619431;103985594737\
    5436455913 -77 2619430;68397593772709519759 -73 2615563;513008566569622297285 -75 2615560;\
    -2461892695041474485 -72 2615528;1255639611681981379425 -76 2615499;-214914576044629255852\
    9 -77 2615496;1011856535142484749765 -75 2615495;4663177228602710664897 -77 2615494;-43343\
    18387150660147835 -77 2615432;130848438765018986127 -75 2615430;557667842997962631529 -74 \
    2615400;58291693607580147027 -75 2615398;3195247952749414473475 -77 2615336;-3351342190385\
    620516829 -77 2615334;-467032824703041772917 -75 2487659;-383719306465560093419 -75 248756\
    3;-4955506868072437015549 -75 2487499;-2911024921796901320031 -77 2487496;-152394905227642\
    908179 -74 2487494;-183829180767825416631 -72 2487435;451572794260268845885 -74 2487430;-3\
    060317939082048492129 -77 2487403;3207795670811717044267 -77 2487398;-13093701903328301238\
    45 -76 2487371;141846464326945994305 -73 2487366;-1601042477958222723789 -76 2487307;-5408\
    26149281443128053 -77 2487302;86753290017604399535 -76 2479467;13966525792974304743129 -7\
    7 2479371;162540839501866109817 -77 2479307;527979991162559414287 -73 2479304;111930989023\
    3255252695 -77 2479302;3404133256134412614195 -76 2479243;2994560714676738907567 -77 24792\
    38;2385711051855122562969 -76 2479179;9443388388206816512963 -77 2479174;13826614100420145\
    226267 -77 2479115;5631346820320217182199 -76 2479110;-1719286054282334219247299787445 -10\
    3 522439;-136168491392177539713477252857 -103 522438;63737184288735372607883577721 -100 52\
    2374;176737934431374958654399493209 -103 522279;169799868706036158716501483319 -103 522278\
    \x3b-3764964109797224611839 -77 514248;-2120782503620230068567 -77 514247;9473577365283250\
    28843 -74 514246;2220194383304461724821 -77 514182;-7907575121336036887899 -77 514087;-223\
    4080516724022733473 -75 514086;468464873786603387922301226797 -102 260294;-208787901095915\
    158815 -76 27021868695293952;-271322344806996299903 -72 27021868695289920;9077412015748090\
    61129 -75 27021868695289857;-6542451295645889686005 -77 27021868693196800;-196733434488579\
    8970327 -77 27021868693193216;-1315325855105661793911 -76 27021868693192768;-5014396152233\
    979324895 -76 27021868693192705;-1644496666992063284855 -75 27021868558979072;224679724924\
    287383289 -77 27021868558975488;985449911771936867101 -75 27021868558975040;18205479688818\
    7433915 -72 27021868558974984;-2134984985557924982829 -77 27021868426858496;44621062140453\
    7905301 -75 27021868426854912;-1439982310209378122369 -75 27021868426854464;-2555137345514\
    218570849 -77 27021868426854401;-5399088720351144037107 -77 27021868424761344;-56942859142\
    7536634277 -74 27021868424757760;238385546535502968847 -76 27021868424757312;3033895813611\
    64714485 -74 27021868424757249"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 15 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ)
    orbit (15 : Fin 265) 15 250 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (15 : Fin 265)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (15 : Fin 265) 15 64 186 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (15 : Fin
      265) 79 64 122 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (15 : Fin
      265) 143 64 58 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq]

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

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows015Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows016Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 16 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "14676813995515 -49 2146;97719\
    97483165 -51 2147;-3036913783281 -50 2148;2981235857931 -47 2149;-2487460384441 -50 2150;1\
    30262842220971 -51 2151;36109549366939 -50 2152;20961318182641 -49 2153;5131716463451 -50 \
    2154;32509856562203 -50 2155;160842731558105 -51 2156;349719910829659189279 -75 2157;-5701\
    98554767610540719 -76 2158;322074027794952624627 -77 2159;174619508073629071327 -75 2160;1\
    62705207387250993721 -73 2161;-5970376021536012831523 -77 2162;11956433462080748944375 -7\
    7 2163;-7098863901847 -50 2164;-19286454603743 -50 2165;-5517168479101 -51 2166;-249866326\
    10517 -51 2167;544205881141 -46 2168;34669595689177 -50 2169;76165796565617 -51 2170;25494\
    998731067 -51 2171;11906260009525 -51 2172;-32862662184989 -51 2173;29156974150447 -50 217\
    4;38457165479259 -51 2175;29643086241211 -51 2176;14383870268153 -50 2177;63443849612717 -\
    51 2178;17651142964137 -49 2179;44581822108133 -51 2180;51179269408949 -51 2181;-530027388\
    2785 -49 2182;-49786690126015 -51 2183;4416886784623 -50 2184;-14768839516525 -51 2185;-40\
    36647759119 -48 2186;21881012497581 -50 2187;19312256904603 -51 2188;-1067446043315 -51 21\
    89;-7096565719739 -50 2190;-31123460613257 -51 2191;-193544987579 -49 2192;7550848815179 -\
    51 2193;-9133228578317 -50 2194;3825032478157 -49 2195;-371061697873 -51 2196;-2879172666\
    9 -43 2197;-108631553408481 -51 2198;-10470375696607 -51 2199;-59565228740713 -51 2200;746\
    30786128955 -51 2201;-38589001180337 -50 2202;-3448347667639 -48 2203;-24630533828383 -50 \
    2204;-225584903223 -45 2205;28851467516097 -50 2206;6972693029411 -47 2207;2684802272703 -\
    47 2208;42216343204993 -51 2209"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (16 : Fin 265) 16 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (16 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (16 : Fin 265)) 81129638414606681695789005144064 true
    16 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-5694861366907 -50 2210;-2746\
    487412929 -50 2211;9173457717115 -49 2212;-232450869235 -49 2213;1014938872105 -45 2214;-4\
    604076500129 -49 2215;-9822632295669 -50 2216;-44568735832075 -51 2217;-5652455267421 -48 \
    2218;-33165080522035 -51 2219;-10875420530275 -50 2220;-4632577476569 -49 2221;-4852561467\
    727 -48 2222;-11891532026797 -51 2223;-3844410385267 -51 2224;-1810673773425 -48 2225;-459\
    39316953211 -51 2226;-59018728147099 -51 2227;26987031674497 -51 2228;-1595985611605 -49 2\
    229;-436529191540358872379 -76 2230;-196303641697451204599 -75 2231;-153278254414149131952\
    3 -77 2232;2749286298099836897179 -76 2233;1704026397244872718377 -77 2234;-44841265124406\
    17023795 -76 2235;-1019578689358242604011 -76 2236;5665702400595 -51 2237;-2192948024961 -\
    48 2238;10666642271221 -51 2239;-3699042420555 -50 2240;-7807938334035 -51 2241;-231456967\
    997 -44 2242;-10471154330225 -51 2243;9030821762993 -49 2244;-10213085474223 -50 2245;-302\
    69593924227 -51 2246;-1482578995887 -46 2247;-24936824115663 -50 2248;-44173630201807 -51 \
    2249;-22871232943599 -51 2250;-22685258415401 -50 2251;-13456196918901 -49 2252;-780294354\
    855 -51 2253;323863922131 -47 2254;20949749138333 -51 2255;-5074285780597 -50 2256;-269618\
    65941989 -51 2257;-7595084157363 -49 2258;385761658273 -46 2259;-30496821571335 -51 2260;-\
    12377187814763 -51 2261;26539785648511 -50 2262;10620600856055 -49 2263;-7044397953311 -5\
    1 2264;10515924926603 -51 2265;6334956604319 -48 2266;-7816986028979 -48 2267;113386714449\
    57 -51 2268;13349492877633 -50 2269;1668293602343 -46 2270;31784788120083 -51 2271;5300356\
    6367237 -50 2272;-26574476274153 -50 2273"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (16 : Fin 265) 80 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (16 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (16 : Fin 265)) 81129638414606681695789005144064 true
    80 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-12602234484973 -49 2274;8882\
    21140811 -47 2275;-93088290096977 -51 2276;15878623385787 -51 2277;-42410317901631 -50 227\
    8;-1154908532225 -51 2279;1051117248572099163075 -76 2280;782761481734823972643 -76 2281;2\
    430452205779361357 -69 2282;2315032049396629741743 -75 2283;2789197254058704821751 -77 228\
    4;1453804354010052960443 -76 2285;-3732425814837105907755 -77 2286;-109539427705 -49 2287;\
    1793330545187 -49 2288;-34166651504159 -51 2289;32425741379731 -51 2290;-716118772071 -49 \
    2291;15703789611247 -51 2292;86853192134709 -51 2293;92385820877 -44 2294;-72272253998831 \
    -51 2295;-44016504172909 -51 2296;116280782643765 -51 2297;-12759427292759 -49 2298;305968\
    4648787 -49 2299;16220599688253 -51 2300;60098585849795 -50 2301;11028926658395 -51 2302;-\
    197041426691 -47 2303;-652751507841 -48 2304;4602414481 -46 2305;-1411707448793 -49 2306;-\
    2023607937427 -47 2307;9390569257685 -51 2308;154255537849 -46 2309;-11592536804421 -50 23\
    10;-2952485586453 -48 2311;-9243605200667 -51 2312;-30469099688629 -51 2313;-1850249366608\
    3 -50 2314;14958143112545 -51 2315;-2360230473387 -51 2316;10060624286257 -50 2317;-248534\
    30549463 -51 2318;-1886491715147 -48 2319;-24809499791665 -51 2320;14943545124147 -50 2321\
    \x3b-42706067626009 -51 2322;-24658325441745 -51 2323;13146705113489 -51 2324;118950093153\
    9 -49 2325;-98289179797 -50 2326;-19441094296433 -50 2327;-19948478505109 -49 2328;-187176\
    83761675 -50 2329;348087431387 -46 2330;-49679765212407 -51 2331;44220657831839 -51 2332;1\
    40770407499203 -51 2333;8438145183629 -51 2334;2152281707229 -48 2335;-15650976607281 -50 \
    2336;5027899285001 -50 2337"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (16 : Fin 265) 144 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (16 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (16 : Fin 265)) 81129638414606681695789005144064 true
    144 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "3777323681857 -51 2338;-128291979\
    31969 -50 2339;-1591985390705 -49 2340;-2891499890335 -51 2341;8962895275563 -50 2342;24000061\
    79287 -50 2343;36580940173361 -51 2344;29752879169499 -51 2345;-7425293509185 -49 2346;-144978\
    5031711 -50 2347;1906890552849 -50 2348;-332712183931 -46 2349;109916392151 -47 2350;-68441759\
    56339 -51 2351;-16727603810371 -51 2352;29244901867273 -51 2353;-2901133045795 -48 2354;-59197\
    185386599 -51 2355;-2888916680413 -49 2356;-13103463014831 -50 2357;516831368831 -49 2358;3547\
    43111861869626857 -77 2359;1069113954309335239435 -77 2360;3974021460402578216171 -77 2361;-25\
    5420221253021805761 -75 2362;-2071917532877117956985 -77 2363;2221859341974873118967 -76 2364;\
    3180646177835857486939 -76 2365;13923183852916856838815 -77 2366;5192398362685 -51 2367;194684\
    2948767 -48 2368;1093930384027 -51 2369;10502784625515 -51 2370;14797221360915 -51 2371;-17185\
    61455041 -48 2372;19712206096727 -50 2373;45269788422077 -51 2374;7949426881311 -48 2375;48364\
    864902481 -51 2376;-13528130556579 -51 2377;2174903617499 -50 2378;-12133641537631 -51 2379;-1\
    3526191192013 -50 2380;-23301508442637 -51 2381;4135376180413 -51 2382;3578177538919 -51 2383;\
    30694117427655 -51 2384;-16607881979967 -51 2385;5119882261821 -50 2386;-2098905871335 -47 238\
    7;-555551227979 -47 2388;1260150766035 -51 2389;-19481171921049 -50 2390;2684565295315 -51 239\
    1;1191454155279 -50 2392;-22031788755133 -51 2393;8556703641599 -50 2394"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (16 : Fin 265) 208 57 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (16 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (16 : Fin 265)) 81129638414606681695789005144064 true
    208 57 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-19481171921049 -50 27025925367398912\
    \x3b1260150766035 -51 27025925365301760;-2098905871335 -47 27025925363204608;511988226182\
    1 -50 27025925361107456;-16607881979967 -51 27025925359010304;8556703641599 -50 2702592522\
    4792576;-22031788755133 -51 27025925092672000;1191454155279 -50 27025925090574848;26845652\
    95315 -51 27025925023465984;-555551227979 -47 27025924956357120;-13526191192013 -50 270259\
    23219915264;-12133641537631 -51 27025923217818112;2174903617499 -50 27025923215720960;-135\
    28130556579 -51 27025923213623808;48364864902481 -51 27025923211526656;30694117427655 -51 \
    27025923077308928;3578177538919 -51 27025922945188352;4135376180413 -51 27025922943091200;\
    -23301508442637 -51 27025922875982336;-1718561455041 -48 27025920803996160;14797221360915 \
    -51 27025920801899008;7949426881311 -48 27025920799801856;45269788422077 -51 2702592079770\
    4704;19712206096727 -50 27025920795607552;1093930384027 -51 27025920791413248;194684294876\
    7 -48 27025920789316096;5192398362685 -51 27025920787218944;10502784625515 -51 27025920653\
    001216;13923183852916856838815 -77 27025918652318208;-2071917532877117956985 -77 270259186\
    52317697;3180646177835857486939 -76 27025918650220545;3974021460402578216171 -77 270259186\
    43929600;-255420221253021805761 -75 27025918643929089;1069113954309335239435 -77 270259186\
    41832448;2221859341974873118967 -76 27025918641831937;354743111861869626857 -77 2702591863\
    9734785;-2901133045795 -48 27025714712674816;-59197185386599 -51 27025714710577664;5168313\
    68831 -49 27025714708480512;-13103463014831 -50 27025714704286208;-2888916680413 -49 27025\
    714702189056;-16727603810371 -51 27025714700091904;109916392151 -47 27025714697994752;-246\
    58325441745 -51 27025714645565952;-42706067626009 -51 27025714643468800;-98289179797 -50 2\
    7025714641371648;1189500931539 -49 27025714637177344;13146705113489 -51 27025714635080192;\
    -24809499791665 -51 27025714632983040;-21936109677515 -51 27025714630885888;-2485343054946\
    3 -51 27025714628788736;29244901867273 -51 27025714496668160;14943545124147 -50 2702571449\
    4571008;29752879169499 -51 27025712565191168;-7425293509185 -49 27025712563094016;-3327121\
    83931 -46 27025712560996864;1906890552849 -50 27025712556802560;-1449785031711 -50 2702571\
    2554705408;36580940173361 -51 27025712552608256;8962895275563 -50 27025712550511104;-18502\
    493666083 -50 27025712493891584;10060624286257 -50 27025712493888000;-30469099688629 -51 2\
    7025712489697280;-2360230473387 -51 27025712489693696;14958143112545 -51 27025712487596544\
    \x3b-9243605200667 -51 27025712483405824;-9409936166525 -50 27025712483402240;-11592536804\
    421 -50 27025712481305088;3777323681857 -51 27025645993198080;-12829197931969 -50 27025645\
    991100928;-2891499890335 -51 27025645989003776;-1591985390705 -49 27025645984809472;-15650\
    976607281 -50 27025645980615168;8438145183629 -51 27025645978518016;-2023607937427 -47 270\
    25645926089216;-1411707448793 -49 27025645923992064;154255537849 -46 27025645921894912;939\
    0569257685 -51 27025645917700608;-652751507841 -48 27025645913506304;1758198853847 -48 270\
    25645911409152;11028926658395 -51 27025645909312000;5027899285001 -50 27025645777191424;46\
    02414481 -46 27025645775094272;348087431387 -46 27025643845714432;-49679765212407 -51 2702\
    5643843616776;140770407499203 -51 27025643841520128;44220657831839 -51 27025643837325313;-\
    18717683761675 -50 27025643833131520;-19441094296433 -50 27025643831034368;60098585849795 \
    -50 27025643774410760;3059684648787 -49 27025643774410753;116280782643765 -51 270256437639\
    29088;-123810418193345 -51 27025643763925504;-12759427292759 -49 27025643763925000;1622059\
    9688253 -51 27025643763924993;-72272253998831 -51 27025643761827841;-7595084157363 -49 270\
    25439767659008;-26961865941989 -51 27025439765561856;-12377187814763 -51 27025439761367552\
    \x3b-30496821571335 -51 27025439759270400;385761658273 -46 27025439757173248;2094974913833\
    3 -51 27025439755076096;323863922131 -47 27025439752978944;-780294354855 -51 2702543975088\
    1792;-5074285780597 -50 27025439616664064;-44173630201807 -51 27025437613887488;-134561969\
    18901 -49 27025437613883904;-24936824115663 -50 27025437611790336;-22685258415401 -50 2702\
    5437611786752;-22871232943599 -51 27025437609689600;-1482578995887 -46 27025437607592448;-\
    30269593924227 -51 27025437605495296;-10213085474223 -50 27025437603398144;-231456967997 -\
    44 27025358029062152;9030821762993 -49 27025358026965000;-7807938334035 -51 27025358022770\
    696;-10471154330225 -51 27025358020673544;10666642271221 -51 27025358016479240;-3699042420\
    555 -50 27025358012284936;-2192948024961 -48 27025358010187784;5665702400595 -51 270253580\
    08090632;92385820877 -44 27023655273762816;15703789611247 -51 27023655271665664;-716118772\
    071 -49 27023655269568512;86853192134709 -51 27023655265374208;1793330545187 -49 270236552\
    63277056;-109539427705 -49 27023655261179904;-34166651504159 -51 27023655194071040;3242574\
    1379731 -51 27023655126962176;-3732425814837105907755 -77 27023650978795520;27891972540587\
    04821751 -77 27023650976698368;2315032049396629741743 -75 27023650974601216;78276148173482\
    3972643 -76 27023650968309760;1051117248572099163075 -76 27023650966212608;145380435401005\
    2960443 -76 27023650907521024;2430452205779361357 -69 27023650899103744;-15327825441414913\
    19523 -77 27023646549606401;1704026397244872718377 -77 27023646545412104;-1019578689358242\
    604011 -76 27023646545412097;-196303641697451204599 -75 27023646541217793;2749286298099836\
    897179 -76 27023646537023496;-4484126512440617023795 -76 27023646537023489;-43652919154035\
    8872379 -76 27023646532829185;-1154908532225 -51 27023586554286080;-42410317901631 -50 270\
    23586552188928;15878623385787 -51 27023586550091776;-12602234484973 -49 27023586543800320;\
    -26574476274153 -50 27023586541703168;-78876751844001 -51 27023586407485440;5300356636723\
    7 -50 27023577964351488;31784788120083 -51 27023577962254336;13349492877633 -50 2702357796\
    0157184;10515924926603 -51 27023577953865728;10620600856055 -49 27023577951768576;-7816986\
    028979 -48 27023577817550848;-1595985611605 -49 27023242956902400;-45939316953211 -51 2702\
    3242952708096;-16015848236301 -50 27023242948513792;-3844410385267 -51 27023242946416640;-\
    4852561467727 -48 27023242944319488;-371061697873 -51 27023242822684672;-9133228578317 -5\
    0 27023242818490368;3825032478157 -49 27023242816393216;7550848815179 -51 2702324281429606\
    4;-31123460613257 -51 27023242812198912;-40570053653675 -51 27023242810101760;-19354498757\
    9 -49 27023242808004608;-1067446043315 -51 27023242805907456;-4632577476569 -49 2702323436\
    6967808;-5652455267421 -48 27023234362773504;-10875420530275 -50 27023234360676352;-331650\
    80522035 -51 27023234358579200;-44568735832075 -51 27023234356482048;-4604076500129 -49 27\
    023234354384896;19312256904603 -51 27023234232750080;-4036647759119 -48 27023234228555776;\
    21881012497581 -50 27023234226458624;-14768839516525 -51 27023234224361472;4416886784623 -\
    50 27023234222264320;-69431954717353 -51 27023234220167168;-5300273882785 -49 270232342159\
    72864;9173457717115 -49 27023103303352832;1014938872105 -45 27023103299158528;-23245086923\
    5 -49 27023103294964224;-5694861366907 -50 27023103292867072;-2746487412929 -50 2702310329\
    0769920;2684802272703 -47 27023103288672768;44581822108133 -51 27023103169135104;511792694\
    08949 -51 27023103164940800;17651142964137 -49 27023103160746496;14383870268153 -50 270231\
    03158649344;63443849612717 -51 27023103156552192;17964857361551 -49 27023103154455040;3845\
    7165479259 -51 27023103150260736;-24630533828383 -50 27023086123483648;6972693029411 -47 2\
    7023086119289344;28851467516097 -50 27023086115094592;-38589001180337 -50 2702308611299788\
    8;-108631553408481 -51 27023086108803584;-32862662184989 -51 27023085989265472;34669595689\
    177 -50 27023085978780160;29156974150447 -50 27023085978779712;-42275930675615 -50 2702308\
    5974585856;25494998731067 -51 27023085974585408;-19286454603743 -50 27023085970391104;1496\
    514360136184028213 -75 27022143304765440;162705207387250993721 -73 27022143302668288;32207\
    4027794952624627 -77 27022143300571136;-220959538620352398065 -76 27022143296376832;349719\
    910829659189279 -75 27022143294279680;160842731558105 -51 27022126126993408;3250985656220\
    3 -50 27022126124896256;20961318182641 -49 27022126122799104;130262842220971 -51 270221261\
    20701952;2981235857931 -47 27022126116507648;9771997483165 -51 27022126114410496;513171646\
    3451 -50 22518131358434304;11906260009525 -51 22518131358433856;-225584903223 -45 22518131\
    358433800;1668293602343 -46 22518131358433793;36109549366939 -50 22518131356337152;7616579\
    6565617 -51 22518131356336704;-3448347667639 -48 22518131356336648;11338671444957 -51 2251\
    8131356336641;-2487460384441 -50 22518131354240000;544205881141 -46 22518131354239552;7463\
    0786128955 -51 22518131354239496;6334956604319 -48 22518131354239489;-3036913783281 -50 22\
    518131352142848;-3996886043927 -49 22518131352142344;-7044397953311 -51 22518131352142337;\
    14676813995515 -49 22518131350045696;-7098863901847 -50 22518131350045248;-28791726669 -4\
    3 22518131350045192;26539785648511 -50 22518131350045185"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 16 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ)
    orbit (16 : Fin 265) 16 249 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (16 : Fin 265)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (16 : Fin 265) 16 64 185 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (16 : Fin
      265) 80 64 121 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (16 : Fin
      265) 144 64 57 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq]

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

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows016Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows017Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 17 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "49321439545577 -49 2395;145751727\
    47457 -49 2149;97480047101023 -51 2396;108105045327471 -51 2397;-5691787461139 -48 2398;-74422\
    813214839 -51 2399;110936010566679 -51 2400;179750701484159 -51 2401;93871392001935 -51 2402;6\
    62082492350465 -51 2403;-295116219446021231923 -73 2404;-331335389969928653015 -74 2405;248915\
    6622558728370419 -76 2406;6693624269522527731757 -77 2407;-14324502825206493024075 -77 2408;12\
    51551593146422824919 -77 2409;29140172228506773762097 -77 2410;-79535708687255 -51 2411;200434\
    40223795 -51 2412;-71020417341235 -51 2413;-77460718709309 -51 2414;-58892266376849 -50 2415;-\
    77861682479665 -50 2416;-50938358095215 -51 2417;-61448716246889 -51 2418;-7071419630773 -51 2\
    419;-171709226208637 -51 2420;-216375659572275 -51 2421;32388131192245 -50 2422;-254915768417\
    3 -50 2423;57799216189269 -51 2424;-27832691988185 -51 2425;20560138282103 -50 2426;1477935562\
    4287 -48 2427;12789965460527 -51 2428;29701595514603 -51 2429;-44040060708133 -49 2430;-424935\
    92483275 -51 2431;-50848626439981 -50 2432;-31061439404625 -51 2433;30209944711795 -50 2434;-2\
    7618177160165 -49 2435;-28937914480881 -51 2436;23539964636357 -51 2437;-5743993766689 -51 243\
    8;31027778636507 -51 2439;-2587859808325 -46 2440;-3020159879835 -51 2441;36847390431405 -50 2\
    442;-36263610245851 -51 2443;5339469129243 -47 2444;-11274032499437 -48 2445;115986765864181 -\
    51 2446;6723843105303 -49 2447;177050299130955 -51 2448;86413254289077 -51 2449;-1140983134570\
    3 -50 2450;-10256788555169 -51 2451;39862312148841 -50 2452;16312590205625 -50 2453;6422446687\
    57 -44 2454;56106526096767 -50 2455;26792798513593 -50 2456;55903205390185 -50 2457"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (17 : Fin 265) 17 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (17 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (17 : Fin 265)) 81129638414606681695789005144064 true
    17 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-5604946566481 -51 2458;299523680\
    88851 -50 2459;110919588080731 -51 2460;76221973804789 -51 2461;56294146634293 -51 2462;-29625\
    711463863 -49 2463;11406351489163 -51 2464;-124076854866001 -51 2465;-50730955987187 -51 2466;\
    83875600463573 -51 2467;13828140387693 -49 2468;-43093142392149 -50 2469;-1041201486221 -48 24\
    70;-11586026528735 -49 2471;13961612247527 -50 2472;-11344045175827 -48 2473;-46813938345861 -\
    50 2474;15725622416909 -50 2475;-3344662785747 -49 2476;-8308528899696681040939 -77 2477;-2431\
    583247776636490791 -75 2478;-3157679923555771297961 -77 2479;497836987330971541523 -74 2480;46\
    86093561843664839069 -75 2481;-9095514571477354978165 -76 2482;-17577567457938823524809 -77 24\
    83;2933903976555 -51 2484;16260097425311 -50 2485;25271900936409 -51 2486;-5454680821355 -50 2\
    487;-23654825260553 -50 2488;3946890433895 -48 2489;50106665736399 -51 2490;-1359399786939 -4\
    8 2491;-26408510581399 -50 2492;-75550390775985 -51 2493;-55597593815219 -51 2494;-47124306823\
    313 -50 2495;-15086162010011 -50 2496;22873324676413 -50 2497;-119538906647483 -51 2498;-34155\
    473741331 -51 2499;-48993693988613 -51 2500;358172192427 -50 2501;-12027104225293 -50 2502;-27\
    40477309245 -50 2503;-5234885874391 -48 2504;37922025710007 -51 2505;48021382261995 -51 2506;-\
    22317518189689 -51 2507;28775735263901 -51 2508;119187248834649 -51 2509;20842534315691 -49 25\
    10;-37842307914943 -51 2511;-6802424103343 -51 2512;184563547075827 -51 2513;-15583367284723 -\
    50 2514;-4981653604149 -50 2515;10328488665795 -49 2516;64073416531947 -50 2517;8697110249543\
    5 -51 2518;171340348370313 -51 2519;-108457958261477 -51 2520;-110709353324861 -51 2521"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (17 : Fin 265) 81 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (17 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (17 : Fin 265)) 81129638414606681695789005144064 true
    81 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-53753535026401 -49 2522;-682\
    82895848741 -49 2523;-12477164166397 -49 2524;-25715647221231 -49 2525;-35014447187319 -5\
    1 2526;-7418176519670658385837 -77 2527;18946875042214996441435 -77 2528;19087009901869128\
    139899 -77 2529;446411016141781768579 -73 2530;8615833440796798056373 -76 2531;-2492547697\
    655142699281 -77 2532;-34601732022477824898369 -77 2533;11286972442097 -51 2534;-343107321\
    09199 -51 2535;-22337972842141 -51 2536;18040370725823 -50 2537;47709903683881 -51 2538;33\
    791343572517 -50 2539;19143977779545 -51 2540;-34895770668881 -51 2541;-64081919031907 -5\
    0 2542;-167669147255381 -51 2543;444974396945 -50 2544;-157431215135697 -51 2545;-10507643\
    5692071 -50 2546;80005386646951 -50 2547;168169106073329 -50 2548;-16278281682855 -51 2549\
    \x3b-6166443346755 -49 2550;-13700616784677 -50 2551;2068487634957 -50 2552;-759260523218\
    3 -50 2553;-14362744382489 -49 2554;-28850020003999 -51 2555;9589186366405 -51 2556;-35336\
    714197247 -51 2557;-16551612319649 -50 2558;209917534719941 -51 2559;-117709486419219 -51 \
    2560;114155105281049 -51 2561;-15383889928475 -50 2562;22788455813049 -50 2563;47776957239\
    409 -51 2564;43042642134425 -51 2565;-47312220063105 -51 2566;6712397000761 -51 2567;24168\
    902287307 -51 2568;-47213349231273 -51 2569;-41837924006117 -51 2570;-56595090415397 -51 2\
    571;2083469317605 -48 2572;-2051156379445 -49 2573;133275907514667 -51 2574;-1809218867645\
    7 -48 2575;-407254173007 -44 2576;-54994455858883 -51 2577;12855564877359 -47 2578;2248621\
    0081203 -51 2579;105593404238889 -50 2580;2029008331923 -51 2581;4972259652117 -50 2582;21\
    018197757119 -51 2583;-13724060845477 -50 2584;-66424041896447 -51 2585"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (17 : Fin 265) 145 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (17 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (17 : Fin 265)) 81129638414606681695789005144064 true
    145 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-2129622349247 -50 2586;235929518\
    0779 -48 2587;20293755394163 -50 2588;-19349604960921 -51 2589;-44831298555869 -49 2590;-24928\
    983157959 -49 2591;-92465942930129 -51 2592;-116663361766013 -51 2593;6288871449945 -50 2594;9\
    976938901615 -51 2595;30674870738275 -51 2596;3424588174183 -50 2597;-80352466017259 -51 2598;\
    -26675117333537 -50 2599;-4729782616977 -48 2600;-6892038422831 -48 2601;-79876822689949 -51 2\
    602;17911466526705 -51 2603;-25176764659279 -51 2604;549993721261 -46 2605;3291765430663887605\
    49 -74 2606;1593098081631192399729 -77 2607;1906512322500307423007 -76 2608;-16806613448510984\
    926823 -77 2609;9978066916464745411097 -77 2610;12554354914255339759167 -77 2611;9444536042603\
    277836225 -77 2612;40659501339215868432173 -77 2613;15051817007965 -51 2614;60327255102727 -5\
    1 2615;13586223179457 -50 2616;-10588924921359 -51 2617;55924683361467 -51 2618;5040205213881\
    5 -51 2619;103070277985695 -51 2620;5736348788887 -47 2621;212235969749927 -51 2622;2275462382\
    7003 -50 2623;55164773448271 -51 2624;-2675518463557 -48 2625;-42229119930055 -51 2626;-573446\
    7826577 -47 2627;-34115434831479 -51 2628;71371150053093 -51 2629;-4992315249923 -49 2630;1372\
    1087967413 -49 2631;-4068611896357 -51 2632;3830132623933 -49 2633;-6993411184527 -50 2634;-20\
    99699490017 -47 2635;10851621349807 -51 2636;-6058805252457 -49 2637;-13494029012859 -50 2638;\
    1186243807753 -50 2639;27792824705259 -51 2640;8082891834589 -51 2641"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (17 : Fin 265) 209 56 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (17 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (17 : Fin 265)) 81129638414606681695789005144064 true
    209 56 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-6058805252457 -49 16186604;108516213\
    49807 -51 16186603;-6993411184527 -50 16186602;3830132623933 -49 16186600;-4068611896357 -\
    51 16186599;8082891834589 -51 16186507;27792824705259 -51 16186440;1186243807753 -50 16186\
    439;-13494029012859 -50 16186379;-2099699490017 -47 16186375;-2675518463557 -48 16184685;5\
    5164773448271 -51 16184684;22754623827003 -50 16184683;-41349433086417 -51 16184556;342389\
    0857853 -49 16184555;13586223179457 -50 16184554;60327255102727 -51 16184552;1505181700796\
    5 -51 16184551;212235969749927 -51 16184487;13721087967413 -49 16184459;-4992315249923 -4\
    9 16184396;71371150053093 -51 16184395;5736348788887 -47 16184392;103070277985695 -51 1618\
    4391;-34115434831479 -51 16184331;-10588924921359 -51 16184327;9978066916464745411097 -77 \
    16183532;-16806613448510984926823 -77 16183531;1906512322500307423007 -76 16183530;1593098\
    081631192399729 -77 16183528;329176543066388760549 -74 16183527;40659501339215868432173 -7\
    7 16183435;9444536042603277836225 -77 16183368;12554354914255339759167 -77 16183367;-68920\
    38422831 -48 16178444;-26675117333537 -50 16178442;3424588174183 -50 16178440;-60857373348\
    033 -50 16178412;-47213349231273 -51 16178411;6712397000761 -51 16178410;-31916171520091 -\
    49 16178408;43042642134425 -51 16178407;549993721261 -46 16178316;-2051156379445 -49 16178\
    315;-25176764659279 -51 16178248;2083469317605 -48 16178247;17911466526705 -51 16178188;-5\
    6595090415397 -51 16178187;-4729782616977 -48 16178184;24168902287307 -51 16178183;-249289\
    83157959 -49 16176525;-19349604960921 -51 16176524;-2510884142833 -51 16176492;-3533671419\
    7247 -51 16176491;-9930624051661 -47 16176269;30674870738275 -51 16176268;39418204455491 -\
    49 16176267;20293755394163 -50 16176266;21018197757119 -51 16176261;2029008331923 -51 1617\
    6260;-174114339295969 -51 16176205;9976938901615 -51 16176204;-87317785257487 -51 16176203\
    \x3b9589186366405 -51 16176202;2359295180779 -48 16176200;-28850020003999 -51 16176199;-13\
    700616784677 -50 16176197;-7360627041393 -50 16176196;-16278281682855 -51 16176194;6288871\
    449945 -50 16176140;-15383889928475 -50 16176139;-13724060845477 -50 16176132;206848763495\
    7 -50 16176130;-54994455858883 -51 16175245;105593404238889 -50 16175242;-407254173007 -4\
    4 16175237;133275907514667 -51 16175236;82968594700065 -49 16175178;22486210081203 -51 161\
    75176;2579558158205 -51 16175175;-311516707873147 -51 16175172;-64081919031907 -50 1617517\
    0;-6993411184527 -50 15709549;3830132623933 -49 15709548;-4068611896357 -51 15709547;80828\
    91834589 -51 15709483;27792824705259 -51 15709420;1186243807753 -50 15709419;-209969949001\
    7 -47 15709387;13686804700179 -51 15709260;-31027465645321 -51 15709259;28775735263901 -5\
    1 15709256;-22317518189689 -51 15709255;48021382261995 -51 15709254;-12027104225293 -50 15\
    709253;358172192427 -50 15709251;-48993693988613 -51 15709250;-13494029012859 -50 15709195\
    \x3b-2740477309245 -50 15709186;212235969749927 -51 15708397;5736348788887 -47 15708396;10\
    3070277985695 -51 15708395;13586223179457 -50 15708393;60327255102727 -51 15708392;1505181\
    7007965 -51 15708391;-10588924921359 -51 15708359;-6962872811269 -50 15708232;-78931418466\
    321 -50 15708231;22873324676413 -50 15708230;-55597593815219 -51 15708229;-75550390775985 \
    -51 15708227;-26408510581399 -50 15708226;-2675518463557 -48 15644013;55164773448271 -51 1\
    5644012;22754623827003 -50 15644011;13721087967413 -49 15643947;-4992315249923 -49 1564388\
    4;71371150053093 -51 15643883;-7522045219259 -48 15643724;-89538770451161 -51 15643723;-13\
    59399786939 -48 15643720;50106665736399 -51 15643719;25271900936409 -51 15643717;162600974\
    25311 -50 15643715;2933903976555 -51 15643714;-34115434831479 -51 15643659;-5454680821355 \
    -50 15643650;40659501339215868432173 -77 15642861;9444536042603277836225 -77 15642860;1255\
    4354914255339759167 -77 15642859;1906512322500307423007 -76 15642857;159309808163119239972\
    9 -77 15642856;329176543066388760549 -74 15642855;2786218426475145310641 -75 15642696;-310\
    14946692817922550969 -77 15642695;-3157679923555771297961 -77 15642693;-243158324777663649\
    0791 -75 15642691;-8308528899696681040939 -77 15642690;-34895770668881 -51 8120460;3379134\
    3572517 -50 8120458;47709903683881 -51 8120457;-34310732109199 -51 8120453;11286972442097 \
    -51 8120452;-22337972842141 -51 8120420;19143977779545 -51 8120361;18040370725823 -50 8120\
    356;-34601732022477824898369 -77 8055083;18946875042214996441435 -77 8055082;-741817651967\
    0658385837 -77 8055081;19087009901869128139899 -77 8055017;-35014447187319 -51 8054924;516\
    4337696713659873205 -76 8054922;237078937854679357827 -73 8054921;-110709353324861 -51 805\
    4917;-108457958261477 -51 8054916;-53753535026401 -49 8054884;-2492547697655142699281 -77 \
    8054825;-68282895848741 -49 8054820;171340348370313 -51 8052876;86971102495435 -51 8052874\
    \x3b10328488665795 -49 8052873;-6802424103343 -51 8052869;20842534315691 -49 8052868;-1558\
    3367284723 -50 8052836;549993721261 -46 7330092;-25176764659279 -51 7330091;3424588174183 \
    -50 7330089;-26675117333537 -50 7330057;-2051156379445 -49 7330028;2083469317605 -48 73300\
    27;-31916171520091 -49 7330025;6712397000761 -51 7330024;43042642134425 -51 7330023;-47297\
    82616977 -48 7329993;24168902287307 -51 7329991;-3344662785747 -49 7329931;-9118041799329 \
    -47 7329929;-135465800697839 -51 7329927;15725622416909 -50 7329926;-11586026528735 -49 73\
    29925;-43093142392149 -50 7329924;-36263610245851 -51 7329867;-10362122821223 -48 7329865;\
    -130024863097673 -51 7329863;36847390431405 -50 7329862;-5743993766689 -51 7329861;1521035\
    2746589 -51 7329860;-28937914480881 -51 7329858;17911466526705 -51 7329833;-5659509041539\
    7 -51 7329831;13961612247527 -50 7329828;31027778636507 -51 7329826;20293755394163 -50 732\
    8044;2359295180779 -48 7328043;2029008331923 -51 7328041;21018197757119 -51 7328009;958918\
    6366405 -51 7327980;-28850020003999 -51 7327979;-7360627041393 -50 7327977;-1370061678467\
    7 -50 7327976;-16278281682855 -51 7327975;-13724060845477 -50 7327945;2068487634957 -50 73\
    27943;13828140387693 -49 7327883;-11906306047653 -47 7327881;-108181933517143 -51 7327879;\
    83875600463573 -51 7327878;11406351489163 -51 7327877;56294146634293 -51 7327876;-27618177\
    160165 -49 7327819;-35320684103119 -51 7327817;-14610307918041 -48 7327815;30209944711795 \
    -50 7327814;-42493592483275 -51 7327813;-18416443042999 -47 7327812;29701595514603 -51 732\
    7810;28775735263901 -51 7321676;-22317518189689 -51 7321675;37922025710007 -51 7321672;-52\
    34885874391 -48 7321671;-12027104225293 -50 7321669;358172192427 -50 7321667;-489936939886\
    13 -51 7321666;48021382261995 -51 7321639;-2740477309245 -50 7321634;30674870738275 -51 72\
    64556;9976938901615 -51 7264555;-19349604960921 -51 7264553;-24928983157959 -49 7264521;47\
    776957239409 -51 7264492;22788455813049 -50 7264491;-106214209431387 -50 7264489;209917534\
    719941 -51 7264488;-35336714197247 -51 7264487;76221973804789 -51 7264395;-32561206752427 \
    -51 7264393;56268673340445 -49 7264391;55903205390185 -50 7264389;56106526096767 -50 72643\
    88;12789965460527 -51 7264331;1571483228283 -51 7264329;-76589209855013 -51 7264327;577992\
    16189269 -51 7264325;6060910207355 -48 7264324;32388131192245 -50 7264322;6288871449945 -5\
    0 7264297;-15383889928475 -50 7264295;-5604946566481 -51 7264292;-27832691988185 -51 72642\
    90;105593404238889 -50 7262508;22486210081203 -51 7262507;133275907514667 -51 7262505;-407\
    254173007 -44 7262473;168169106073329 -50 7262444;80005386646951 -50 7262443;-312406656667\
    037 -51 7262441;444974396945 -50 7262440;-64081919031907 -50 7262439;642244668757 -44 7262\
    347;-16312811103513 -49 7262345;-44381922743223 -49 7262343;86413254289077 -51 7262341;-11\
    274032499437 -48 7262340;-216375659572275 -51 7262283;33979811829107 -51 7262281;-10943996\
    5691293 -50 7262279;-77861682479665 -50 7262277;-50565346288097 -51 7262276;2004344022379\
    5 -51 7262274;-34155473741331 -51 7256300;-119538906647483 -51 7256299;-55597593815219 -5\
    1 7256297;-75550390775985 -51 7256296;-26408510581399 -50 7256295;-1359399786939 -48 72561\
    40;50106665736399 -51 7256139;701399725569 -50 7256136;-35389566041933 -49 7256135;2527190\
    0936409 -51 7256133;16260097425311 -50 7256131;2933903976555 -51 7256130;22873324676413 -5\
    0 7256103;-5454680821355 -50 7256098;-17577567457938823524809 -77 7254092;-909551457147735\
    4978165 -76 7254091;4686093561843664839069 -75 7254088;497836987330971541523 -74 7254087;-\
    3157679923555771297961 -77 7254085;-2431583247776636490791 -75 7254083;-830852889969668104\
    0939 -77 7254082;-34895770668881 -51 3139851;-34310732109199 -51 3139849;11286972442097 -5\
    1 3139848;-22337972842141 -51 3139816;18040370725823 -50 3139784;5786948953517057806295 -7\
    7 3139689;-11122745387431824002891 -77 3139688;29140172228506773762097 -77 3139686;2489156\
    622558728370419 -76 3139685;-331335389969928653015 -74 3139684;-295116219446021231923 -73 \
    3139683;19143977779545 -51 3139624;6693624269522527731757 -77 3139619;-35014447187319 -51 \
    3137803;-110709353324861 -51 3137801;-108457958261477 -51 3137800;-61018215437571 -48 3137\
    736;-8991196882989 -51 3137641;61027353901091 -51 3137640;662082492350465 -51 3137638;-569\
    1787461139 -48 3137637;97480047101023 -51 3137636;49321439545577 -49 3137635;-334466278574\
    7 -49 3127403;-11344045175827 -48 3127400;-11586026528735 -49 3127397;-43093142392149 -50 \
    3127395;-36263610245851 -51 3127339;-65196791737739 -51 3127336;36847390431405 -50 3127335\
    \x3b-2587859808325 -46 3127334;-5743993766689 -51 3127333;43133577241643 -51 3127331;31027\
    778636507 -51 3127330;-28937914480881 -51 3127329;-34601732022477824898369 -77 3010827;189\
    46875042214996441435 -77 3010825;-7418176519670658385837 -77 3010824;190870099018691281398\
    99 -77 3010760;8615833440796798056373 -76 3010665;446411016141781768579 -73 3010664;-24925\
    47697655142699281 -77 3010632;171340348370313 -51 3006731;-6802424103343 -51 3006729;20842\
    534315691 -49 3006728;-15583367284723 -50 3006664;86971102495435 -51 3006569;1032848866579\
    5 -49 3006568;13828140387693 -49 2996491;11406351489163 -51 2996489;56294146634293 -51 299\
    6488;-27618177160165 -49 2996427;-42493592483275 -51 2996425;-18416443042999 -47 2996424;2\
    9701595514603 -51 2996422;76221973804789 -51 2996331;-64172118688299 -51 2996328;399290743\
    38053 -50 2996326;55903205390185 -50 2996325;56106526096767 -50 2996323;83875600463573 -5\
    1 2996296;30209944711795 -50 2996294;-5604946566481 -51 2996291;12789965460527 -51 2996267\
    \x3b67503889007109 -51 2996264;-15144244078939 -49 2996262;57799216189269 -51 2996261;6060\
    910207355 -48 2996259;-27832691988185 -51 2996258;32388131192245 -50 2996257;642244668757 \
    -44 2992235;-10256788555169 -51 2992232;86413254289077 -51 2992229;-11274032499437 -48 299\
    2227;-216375659572275 -51 2992171;-139084045797387 -51 2992168;-61448716246889 -51 2992166\
    \x3b-77861682479665 -50 2992165;-50565346288097 -51 2992163;20043440223795 -51 2992161;379\
    8965477706649573377 -74 1030183;-14324502825206493024075 -77 1030182;248915662255872837041\
    9 -76 1030181;4042941149763098507637 -77 1030178;-295116219446021231923 -73 1030177;-56917\
    87461139 -48 514248;97480047101023 -51 514247;49321439545577 -49 514246;662082492350465 -5\
    1 514182;93871392001935 -51 514087;110936010566679 -51 514086;179750701484159 -51 27022126\
    124896256;72653204666909 -51 27022126124892224;64073416531947 -50 27022126124892161;-74422\
    813214839 -51 27022126122799104;-50938358095215 -51 27022126122795520;-11409831345703 -50 \
    27022126122795072;-4981653604149 -50 27022126122795009;108105045327471 -51 270221261207019\
    52;-58892266376849 -50 27022126120698368;177050299130955 -51 27022126120697920;18456354707\
    5827 -51 27022126120697857;14575172747457 -49 27022126116507648;22483174261473 -50 2702212\
    6116503616;-37842307914943 -51 27022126116503553;-79535708687255 -51 27022126114406912;533\
    9469129243 -47 27022126114406464;119187248834649 -51 27022126114406401"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 17 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ)
    orbit (17 : Fin 265) 17 248 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (17 : Fin 265)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (17 : Fin 265) 17 64 184 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (17 : Fin
      265) 81 64 120 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (17 : Fin
      265) 145 64 56 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq]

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

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows017Count001
end
end

/- ENReplay.Coefficients.BlockSource330UpperRows018Count001 -/
section
section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows018Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 18 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "29086441467763 -49 2146;-67923820\
    930551 -50 2147;9762625338971 -48 2150;33821487225571 -49 2151;-72488638301 -49 2154;-22143209\
    67223 -49 2155;138774958054917 -51 2152;-59880980445197 -51 2153;-519893623162947 -51 2156;-29\
    90995488231259442651 -76 2158;-48673531953390853415 -77 2157;-409772482828716449487 -77 2159;4\
    16692189955763005105 -73 2160;608305977899801625719 -74 2162;3918868980245896311231 -77 2161;8\
    685532489636329708255 -77 2163;2945537449335 -46 2199;-181094264868839 -51 2200;3588968469925 \
    -51 2197;-192680902007 -41 2198;-27523766228719 -51 2201;-47183145408091 -50 2202;539162496461\
    55 -50 2205;-55355309836537 -51 2206;62374784682099 -51 2203;-25405586373149 -50 2204;18655108\
    9732745 -51 2207;503504800431 -47 2209;2441276200109 -51 2208;-4278603846901 -49 2210;-2154100\
    5263433 -51 2211;14504899343505 -49 2213;60965650146495 -51 2212;88194343589971 -51 2214;-5326\
    4019147923 -51 2216;-49529090954207 -51 2215;-35673048556823 -51 2217;20934302359287 -51 2219;\
    -36667174462139 -50 2218;-13167157856487 -49 2220;-1933311404991 -49 2221;2590734609867 -49 22\
    23;-9675889821083 -49 2222;-29594967522639 -50 2224;7798214949473 -50 2225;14831458348187 -50 \
    2227;11057969606971 -51 2226;-3776568879461 -47 2228;9457433054587 -49 2229;-3083336413553 -5\
    1 2166;1107942220501 -46 2167;39509491390651 -50 2164;-57682104881159 -50 2165;38503428165193 \
    -50 2168;-41789484595543 -50 2169;-75831487269239 -51 2172;-21572208169543 -51 2173;1499326832\
    54855 -51 2170;-66117091378871 -51 2171;-60362981388953 -51 2174;5149091234433 -50 2176;287228\
    1591237 -50 2175;-36033511497681 -51 2177;93829072451467 -51 2178"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (18 : Fin 265) 18 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (18 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (18 : Fin 265)) 81129638414606681695789005144064 true
    18 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "62680794675003 -51 2180;254316854\
    17819 -50 2179;14418557665703 -50 2181;-11448062647503 -51 2183;40970993828375 -51 2182;115863\
    79283007 -50 2184;3057062311629 -47 2186;-25103333967003 -50 2185;-5245735072207 -51 2187;-332\
    68845581087 -50 2188;-6284769274053 -50 2190;12720070356729 -51 2189;-87555620778007 -51 2191;\
    23295573273827 -51 2192;50072289519241 -51 2194;35495580825587 -51 2193;77006705124907 -51 219\
    5;39836662693535 -51 2196;1760759349774208172233 -76 2231;10701740118610660239553 -77 2230;156\
    2194793398389846361 -76 2232;2001908025529347714349 -76 2234;473886107835617400913 -73 2233;40\
    49372003613967132093 -76 2236;-192897391653253778637 -75 2235;3870262217251 -49 2238;306616980\
    44347 -51 2237;-19456429198459 -51 2239;7460942485099 -50 2240;-3400104177549 -50 2242;6116345\
    634105 -51 2241;5338599296987 -49 2244;-358199915715 -46 2243;12039095383661 -50 2246;43194128\
    784923 -50 2245;24774488754377 -51 2247;-19942165598877 -51 2249;4402870708857 -51 2248;128901\
    0283725 -51 2250;-3453209242091 -50 2252;-38995580441585 -50 2251;-1078996811165 -51 2254;-138\
    38195506331 -51 2253;-26501839662675 -51 2255;-1782475300627 -51 2256;58800267053927 -51 2258;\
    5943154828263 -49 2257;2740596433813 -49 2259;17209131756813 -51 2261;-1397789568119 -48 2260;\
    26151011821257 -51 2264;-9302109412165 -50 2265;-18420688012385 -51 2262;107369479736001 -51 2\
    263;-114264184598867 -50 2266;66600355808689 -51 2267;14499936573591 -50 2270;101686958220079 \
    -51 2271;-52735590294619 -51 2268;18724025116311 -51 2269;-73582262255481 -51 2272;-1286873562\
    5829 -51 2274;-333905218645 -46 2273;74388702595029 -51 2275"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (18 : Fin 265) 82 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (18 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (18 : Fin 265)) 81129638414606681695789005144064 true
    82 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "9696946332047 -51 2276;-19866\
    882316893 -49 2278;29486400276963 -51 2277;17582080984249 -51 2279;-598213862618614179377 \
    -75 2281;375435099719202823423 -76 2280;365297067693453965313 -76 2282;-121762055399121098\
    49959 -77 2284;10693468096399828040631 -77 2283;-1202500301295187006977 -76 2285;352274218\
    0528164217139 -77 2286;28426031905927 -51 2288;12894564282815 -50 2287;-8645424043541 -51 \
    2289;3662887421561 -48 2290;94762766380281 -51 2292;31800048036023 -50 2291;5021081805732\
    9 -50 2293;17961401080731 -50 2294;5207386973265 -49 2328;-14925516514035 -50 2327;8214755\
    0895443 -50 2329;48901394153685 -50 2331;-186752643637597 -51 2330;229171047610985 -51 233\
    2;90916203301591 -49 2333;-38688782622391 -51 2335;29035708810679 -51 2334;-1019122696223\
    5 -49 2336;48941534102293 -51 2337;-145009215875 -47 2339;51950534861711 -51 2338;69337312\
    42567 -51 2340;21713981538145 -51 2341;109911677125509 -51 2343;59781012708853 -50 2342;10\
    001552419755 -51 2344;41331229690917 -50 2346;6837605387321 -51 2345;104099173360111 -51 2\
    347;72098679247503 -51 2348;47067840307299 -51 2349;1979942881081 -50 2351;8545874564503 -\
    50 2350;-27369036981529 -51 2352;-12044622381561 -51 2353;322854867439 -50 2355;2884320125\
    5831 -51 2354;4542162909305 -47 2356;5947209597595 -50 2357;37136008852561 -51 2358;-26746\
    931775639 -50 2296;-40642560537379 -50 2295;17318096765375 -48 2297;74327833017133 -51 229\
    9;90007512176287 -51 2298;59368114748427 -49 2300;441176556511641 -51 2301;-1686630461083\
    3 -50 2303;-27056420091157 -50 2302;-21148981004765 -50 2304;36152665247335 -51 2305;-2165\
    0365448347 -51 2307;4058749688031 -49 2306"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (18 : Fin 265) 146 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (18 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (18 : Fin 265)) 81129638414606681695789005144064 true
    146 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "14402949270321 -50 2308;12520\
    64390299 -49 2309;-26448617100089 -51 2311;17084315017 -51 2310;-60900983813069 -51 2312;5\
    9541872706115 -51 2314;11845523578741 -50 2313;119130826312329 -51 2315;78155770885667 -5\
    1 2316;4212012214933 -46 2317;4259905291739 -51 2319;-944141070955 -45 2318;-195953251115\
    1 -46 2320;2297457842781 -49 2321;40271105853713 -51 2323;79131949300533 -51 2322;19048452\
    06809 -50 2324;44857431131329 -51 2325;24008845330461 -50 2326;252630578677394028923 -74 2\
    360;3404314468240348132555 -76 2359;-4644432913267236396001 -75 2361;-4996956627099218548\
    7 -73 2363;-4510262080421438386753 -77 2362;8108290796194243626961 -77 2365;17776264089681\
    04832919 -76 2364;5148746343719358811809 -77 2366;-12196040818951 -50 2368;-1296758970748\
    1 -50 2367;-39747303754493 -51 2369;-5874107676851 -51 2370;23894806543491 -50 2372;862430\
    8885873 -51 2371;63060974646269 -51 2374;2628932836159 -50 2373;89135062187709 -51 2375;-2\
    3400845786581 -50 2377;5568991076839 -50 2376;-91485161433257 -51 2378;9007287942269 -51 2\
    380;38893409643927 -51 2379;-6572581887375 -49 2381;7931176431957 -49 2383;11895614946451 \
    -51 2382;-590830313529 -51 2384;4896646170871 -49 2386;424612256025 -47 2385;-179905682086\
    75 -51 2387;-572976315173 -51 2388;363593258261 -49 2390;56971872147855 -51 2389;266932588\
    59481 -51 2391;1024187028027 -51 2393;426615932485 -45 2392;-36680644128653 -51 2394"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (18 : Fin 265) 210 55 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (18 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (18 : Fin 265)) 81129638414606681695789005144064 true
    210 55 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "363593258261 -49 27025925367398912;56\
    971872147855 -51 27025925365301760;-17990568208675 -51 27025925363204608;4896646170871 -4\
    9 27025925361107456;424612256025 -47 27025925359010304;-36680644128653 -51 270259252247925\
    76;1024187028027 -51 27025925092672000;426615932485 -45 27025925090574848;26693258859481 -\
    51 27025925023465984;-572976315173 -51 27025924956357120;9007287942269 -51 270259232199152\
    64;38893409643927 -51 27025923217818112;-91485161433257 -51 27025923215720960;-23400845786\
    581 -50 27025923213623808;5568991076839 -50 27025923211526656;-590830313529 -51 2702592307\
    7308928;7931176431957 -49 27025922945188352;11895614946451 -51 27025922943091200;-65725818\
    87375 -49 27025922875982336;23894806543491 -50 27025920803996160;8624308885873 -51 2702592\
    0801899008;89135062187709 -51 27025920799801856;63060974646269 -51 27025920797704704;26289\
    32836159 -50 27025920795607552;-39747303754493 -51 27025920791413248;-12196040818951 -50 2\
    7025920789316096;-12967589707481 -50 27025920787218944;-5874107676851 -51 2702592065300121\
    6;5148746343719358811809 -77 27025918652318208;-49969566270992185487 -73 27025918652317697\
    \x3b8108290796194243626961 -77 27025918650220545;-4644432913267236396001 -75 2702591864392\
    9600;-4510262080421438386753 -77 27025918643929089;252630578677394028923 -74 2702591864183\
    2448;1777626408968104832919 -76 27025918641831937;3404314468240348132555 -76 2702591863973\
    4785;28843201255831 -51 27025714712674816;322854867439 -50 27025714710577664;3713600885256\
    1 -51 27025714708480512;5947209597595 -50 27025714704286208;4542162909305 -47 270257147021\
    89056;-27369036981529 -51 27025714700091904;8545874564503 -50 27025714697994752;4027110585\
    3713 -51 27025714645565952;79131949300533 -51 27025714643468800;24008845330461 -50 2702571\
    4641371648;44857431131329 -51 27025714637177344;1904845206809 -50 27025714635080192;-19595\
    32511151 -46 27025714632983040;8219791053901 -51 27025714630885888;-944141070955 -45 27025\
    714628788736;-12044622381561 -51 27025714496668160;2297457842781 -49 27025714494571008;683\
    7605387321 -51 27025712565191168;41331229690917 -50 27025712563094016;47067840307299 -51 2\
    7025712560996864;72098679247503 -51 27025712556802560;104099173360111 -51 2702571255470540\
    8;10001552419755 -51 27025712552608256;59781012708853 -50 27025712550511104;5954187270611\
    5 -51 27025712493891584;4212012214933 -46 27025712493888000;11845523578741 -50 27025712489\
    697280;78155770885667 -51 27025712489693696;119130826312329 -51 27025712487596544;-6090098\
    3813069 -51 27025712483405824;20865765006355 -49 27025712483402240;17084315017 -51 2702571\
    2481305088;51950534861711 -51 27025645993198080;-145009215875 -47 27025645991100928;217139\
    81538145 -51 27025645989003776;6933731242567 -51 27025645984809472;-10191226962235 -49 270\
    25645980615168;29035708810679 -51 27025645978518016;-21650365448347 -51 27025645926089216;\
    4058749688031 -49 27025645923992064;1252064390299 -49 27025645921894912;14402949270321 -5\
    0 27025645917700608;-21148981004765 -50 27025645913506304;-72421391844057 -51 270256459114\
    09152;-27056420091157 -50 27025645909312000;48941534102293 -51 27025645777191424;361526652\
    47335 -51 27025645775094272;-186752643637597 -51 27025643845714432;48901394153685 -50 2702\
    5643843616776;90916203301591 -49 27025643841520128;229171047610985 -51 27025643837325313;8\
    2147550895443 -50 27025643833131520;-14925516514035 -50 27025643831034368;441176556511641 \
    -51 27025643774410760;74327833017133 -51 27025643774410753;17318096765375 -48 270256437639\
    29088;-16332157829109 -50 27025643763925504;90007512176287 -51 27025643763925000;593681147\
    48427 -49 27025643763924993;-40642560537379 -50 27025643761827841;58800267053927 -51 27025\
    439767659008;5943154828263 -49 27025439765561856;17209131756813 -51 27025439761367552;-139\
    7789568119 -48 27025439759270400;2740596433813 -49 27025439757173248;-26501839662675 -51 2\
    7025439755076096;-1078996811165 -51 27025439752978944;-13838195506331 -51 2702543975088179\
    2;-1782475300627 -51 27025439616664064;-19942165598877 -51 27025437613887488;-345320924209\
    1 -50 27025437613883904;4402870708857 -51 27025437611790336;-38995580441585 -50 2702543761\
    1786752;1289010283725 -51 27025437609689600;24774488754377 -51 27025437607592448;120390953\
    83661 -50 27025437605495296;43194128784923 -50 27025437603398144;-3400104177549 -50 270253\
    58029062152;5338599296987 -49 27025358026965000;6116345634105 -51 27025358022770696;-35819\
    9915715 -46 27025358020673544;-19456429198459 -51 27025358016479240;7460942485099 -50 2702\
    5358012284936;3870262217251 -49 27025358010187784;30661698044347 -51 27025358008090632;179\
    61401080731 -50 27023655273762816;94762766380281 -51 27023655271665664;31800048036023 -50 \
    27023655269568512;50210818057329 -50 27023655265374208;28426031905927 -51 2702365526327705\
    6;12894564282815 -50 27023655261179904;-8645424043541 -51 27023655194071040;3662887421561 \
    -48 27023655126962176;3522742180528164217139 -77 27023650978795520;-1217620553991210984995\
    9 -77 27023650976698368;10693468096399828040631 -77 27023650974601216;-5982138626186141793\
    77 -75 27023650968309760;375435099719202823423 -76 27023650966212608;-12025003012951870069\
    77 -76 27023650907521024;365297067693453965313 -76 27023650899103744;156219479339838984636\
    1 -76 27023646549606401;2001908025529347714349 -76 27023646545412104;404937200361396713209\
    3 -76 27023646545412097;1760759349774208172233 -76 27023646541217793;47388610783561740091\
    3 -73 27023646537023496;-192897391653253778637 -75 27023646537023489;107017401186106602395\
    53 -77 27023646532829185;17582080984249 -51 27023586554286080;-19866882316893 -49 27023586\
    552188928;29486400276963 -51 27023586550091776;-12868735625829 -51 27023586543800320;-3339\
    05218645 -46 27023586541703168;21021412231769 -49 27023586407485440;-73582262255481 -51 27\
    023577964351488;101686958220079 -51 27023577962254336;18724025116311 -51 27023577960157184\
    \x3b-9302109412165 -50 27023577953865728;107369479736001 -51 27023577951768576;66600355808\
    689 -51 27023577817550848;9457433054587 -49 27023242956902400;11057969606971 -51 270232429\
    52708096;-15381092687501 -50 27023242948513792;-29594967522639 -50 27023242946416640;-9675\
    889821083 -49 27023242944319488;39836662693535 -51 27023242822684672;50072289519241 -51 27\
    023242818490368;77006705124907 -51 27023242816393216;35495580825587 -51 27023242814296064;\
    -87555620778007 -51 27023242812198912;3347457447577 -49 27023242810101760;23295573273827 -\
    51 27023242808004608;12720070356729 -51 27023242805907456;-1933311404991 -49 2702323436696\
    7808;-36667174462139 -50 27023234362773504;-13167157856487 -49 27023234360676352;209343023\
    59287 -51 27023234358579200;-35673048556823 -51 27023234356482048;-49529090954207 -51 2702\
    3234354384896;-33268845581087 -50 27023234232750080;3057062311629 -47 27023234228555776;-5\
    245735072207 -51 27023234226458624;-25103333967003 -50 27023234224361472;11586379283007 -5\
    0 27023234222264320;-32356040897713 -50 27023234220167168;40970993828375 -51 2702323421597\
    2864;60965650146495 -51 27023103303352832;88194343589971 -51 27023103299158528;14504899343\
    505 -49 27023103294964224;-4278603846901 -49 27023103292867072;-21541005263433 -51 2702310\
    3290769920;2441276200109 -51 27023103288672768;62680794675003 -51 27023103169135104;144185\
    57665703 -50 27023103164940800;25431685417819 -50 27023103160746496;-36033511497681 -51 27\
    023103158649344;93829072451467 -51 27023103156552192;9177129637881 -50 27023103154455040;2\
    872281591237 -50 27023103150260736;-25405586373149 -50 27023086123483648;186551089732745 -\
    51 27023086119289344;-55355309836537 -51 27023086115094592;-47183145408091 -50 27023086112\
    997888;-192680902007 -41 27023086108803584;-21572208169543 -51 27023085989265472;-41789484\
    595543 -50 27023085978780160;-60362981388953 -51 27023085978779712;-145640113812807 -51 27\
    023085974585856;-66117091378871 -51 27023085974585408;-57682104881159 -50 2702308597039110\
    4;13551980312834742714007 -77 27022143304765440;3918868980245896311231 -77 270221433026682\
    88;-409772482828716449487 -77 27022143300571136;342542031414844598189 -76 2702214329637683\
    2;-48673531953390853415 -77 27022143294279680;-519893623162947 -51 27022126126993408;-2214\
    320967223 -49 27022126124896256;-59880980445197 -51 27022126122799104;33821487225571 -49 2\
    7022126120701952;-67923820930551 -50 27022126114410496;-72488638301 -49 22518131358434304;\
    -75831487269239 -51 22518131358433856;53916249646155 -50 22518131358433800;14499936573591 \
    -50 22518131358433793;138774958054917 -51 22518131356337152;149932683254855 -51 2251813135\
    6336704;62374784682099 -51 22518131356336648;-52735590294619 -51 22518131356336641;9762625\
    338971 -48 22518131354240000;38503428165193 -50 22518131354239552;-27523766228719 -51 2251\
    8131354239496;-114264184598867 -50 22518131354239489;91173861965167 -51 22518131352142344;\
    26151011821257 -51 22518131352142337;29086441467763 -49 22518131350045696;39509491390651 -\
    50 22518131350045248;3588968469925 -51 22518131350045192;-18420688012385 -51 2251813135004\
    5185"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 18 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ)
    orbit (18 : Fin 265) 18 247 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (18 : Fin 265)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (18 : Fin 265) 18 64 183 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (18 : Fin
      265) 82 64 119 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (18 : Fin
      265) 146 64 55 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq]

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

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows018Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows019Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 19 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "18596748978161 -47 2395;19078\
    203073309 -50 2397;-116250460089431 -49 2398;-71669543979 -49 2401;3360217259071 -46 2402;\
    -96430368839623 -51 2399;42829772738193 -49 2400;220163426258375 -49 2403;-647340744730272\
    74671 -76 2405;234141811676872216961 -76 2404;10743731359794199554115 -77 2406;-1545562092\
    676999861051 -77 2407;-10209055645229129787029 -77 2409;-586068373447928174269 -76 2408;20\
    594797647874682432353 -77 2410;-596401187293 -51 2446;78168000702493 -51 2447;-55794601752\
    953 -50 2444;100673976606573 -51 2445;74253514356737 -50 2448;-19556737675947 -50 2449;-74\
    31918137441 -51 2452;202605549867375 -51 2453;-69493428859757 -50 2450;-34148590989115 -5\
    1 2451;-127530666970175 -50 2454;3756549987539 -51 2456;989829544305 -45 2455;140726065538\
    569 -51 2457;-21532983109881 -51 2458;-14371722654513 -51 2460;7008991916093 -51 2459;-172\
    8298570291 -48 2461;-41816139544073 -51 2463;652866648041 -47 2462;20467049958357 -50 2464\
    \x3b-13268942664651 -50 2466;37200809786263 -50 2465;1757867857669 -48 2467;-3514627833261\
    5 -49 2468;-52460234792431 -51 2470;-21974969037515 -49 2469;35946645976023 -50 2471;-1910\
    968957445 -49 2472;-2929449826741 -46 2474;-6563743592929 -49 2473;121919878676071 -51 247\
    5;-15028789564921 -49 2476;37885232237407 -50 2413;-24047104829811 -50 2414;-3865697847579\
    3 -50 2411;9407468782223 -48 2412;-17812079368543 -51 2415;159911193252473 -51 2416;427298\
    2379925 -50 2419;-70964501294809 -50 2420;-191249492019389 -51 2417;6453984234217 -50 2418\
    \x3b-97789199972661 -50 2421;41554474771771 -51 2423;70242632594345 -51 2422;747326845509\
    7 -48 2424;-67114825564397 -50 2425;106659267921173 -50 2427"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (19 : Fin 265) 19 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (19 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (19 : Fin 265)) 81129638414606681695789005144064 true
    19 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "35914319656393 -50 2426;217895401\
    03661 -51 2428;-30174520326253 -50 2430;16543921813985 -51 2429;50627289552923 -51 2431;-28065\
    107611143 -51 2433;-8366365432699 -51 2432;-2087595688863 -48 2434;38624526821083 -50 2435;-19\
    800705606537 -51 2437;-58321597512489 -51 2436;50279263683291 -50 2438;-33468150885939 -51 243\
    9;-112865301090797 -51 2441;-12570177147977 -49 2440;-51792670662289 -51 2442;909990163317 -5\
    1 2443;1528503702403976396985 -77 2478;-151937479845052303053 -72 2477;-100889953352551678972\
    7 -73 2479;4330735577500560756809 -77 2481;1448231448834703645771 -75 2480;-255018649813102727\
    47883 -77 2483;-14496087475889792646165 -77 2482;10335550931393 -49 2485;21394441829805 -51 24\
    84;12698442793091 -49 2486;26008256697 -42 2487;-15397751723455 -50 2489;9613624508453 -51 248\
    8;44649466270031 -51 2491;30364094932071 -51 2490;-19113687856389 -51 2493;-11092480421369 -4\
    8 2492;-11795240431811 -48 2494;-18021774987109 -49 2496;-18811382167659 -51 2495;-60275969157\
    09 -51 2497;-33000718838735 -50 2499;-15954413755161 -50 2498;14808915517323 -51 2501;10781304\
    148995 -51 2500;110624731496271 -51 2502;-1266578483327 -48 2503;-68371553906055 -51 2505;-127\
    10675664649 -49 2504;18227104424149 -49 2506;7713001022005 -49 2508;5276212960821 -49 2507;333\
    3082424401 -50 2511;52778737025269 -50 2512;97956717830483 -51 2509;-51435309009507 -51 2510;2\
    97139037067919 -51 2513;-12909523186375 -48 2514;-86071214881211 -51 2517;27643070377021 -50 2\
    518;52067537180941 -50 2515;-791188989073 -48 2516;109261410347567 -51 2519;-16082970729473 -5\
    0 2521;99779048369443 -51 2520;-77467992048615 -49 2522;-23724214252033 -49 2523"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (19 : Fin 265) 83 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (19 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (19 : Fin 265)) 81129638414606681695789005144064 true
    83 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-2681875511415 -49 2525;944813525\
    3463 -48 2524;6023180001787 -50 2526;2808533973258159428919 -75 2528;-6903283516676510717171 -\
    77 2527;4099162170947849971413 -75 2529;13076669599451122978059 -77 2531;195790560810778238154\
    5 -77 2530;-3204721711456633755421 -76 2532;-23648880363802227113905 -77 2533;9291599619471 -5\
    1 2535;-29200019762211 -50 2534;-50824895293217 -51 2536;3072374422809 -50 2537;-9071828709544\
    9 -51 2539;17301296926283 -51 2538;-46930463993619 -51 2540;-50717700801747 -51 2541;-50503492\
    629687 -51 2575;11977457236061 -48 2574;-78910563494601 -51 2576;-23091401782231 -51 2578;4884\
    6229517177 -51 2577;-19051107483301 -48 2579;-73936521999043 -51 2580;8239384263591 -51 2582;-\
    20389331623751 -51 2581;2434535638191 -48 2583;-76417279456031 -51 2584;-30324416606181 -51 25\
    86;-68459805284963 -51 2585;-15988874074429 -49 2587;-4770963774817 -51 2588;-66715165397443 -\
    51 2590;70802826331783 -51 2589;233309808999643 -51 2591;-129825087686075 -51 2593;13978599633\
    183 -51 2592;20757545807381 -51 2594;-42374834309125 -51 2595;22962041872201 -51 2596;-4651468\
    036183 -49 2598;-101406012146117 -51 2597;-18611976385935 -50 2599;-22964506127771 -51 2600;-1\
    84255589959765 -51 2602;-14290149394437 -50 2601;-53057607218491 -51 2603;-18076450905609 -50 \
    2604;-28101433522919 -50 2605;-57157507428297 -50 2543;-30461577920297 -51 2542;3956379808228\
    9 -50 2544;-70139409141039 -51 2546;-31017686665941 -49 2545;-88941930052151 -51 2547;-3003148\
    7372795 -49 2548;-1926448081675 -47 2550;-29869172369 -50 2549;54523478829721 -50 2551;-493806\
    17058447 -50 2552;-41967285782091 -51 2554;-58854763031329 -51 2553;-6894800065147 -49 2555"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (19 : Fin 265) 147 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (19 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (19 : Fin 265)) 81129638414606681695789005144064 true
    147 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-19680856054885 -51 2556;-4818275\
    1322933 -51 2558;-34725633248205 -50 2557;38069230533325 -49 2559;-29023526360115 -51 2561;-11\
    0364573477389 -51 2560;-40930558845605 -51 2562;-1020978254891 -49 2563;-59201272309797 -50 25\
    64;8259952153273 -51 2566;-34536308336287 -50 2565;87331535964915 -51 2567;-12830731976779 -5\
    1 2568;-72572940416285 -51 2570;-80896301159125 -51 2569;493509371909 -51 2571;-9645836119792\
    1 -51 2572;-16126572622203 -50 2573;-3892846967490446006227 -77 2607;5350265527710520881865 -7\
    7 2606;19763311495730265390707 -77 2608;-2654808752980561192781 -76 2610;-61921333779993582710\
    01 -77 2609;861401144864107377635 -75 2612;7907548615543368922295 -77 2611;6759969785871106354\
    917 -75 2613;17325334028997 -50 2615;46165824826775 -51 2614;72494289808719 -51 2616;-20836669\
    38897 -50 2617;-4035157939819 -48 2619;36356638621611 -51 2618;57544677456885 -51 2621;7165850\
    8705695 -51 2620;49589257201659 -51 2622;7050522161765 -51 2624;-3443297798647 -51 2623;732337\
    96461283 -51 2625;-83044089562633 -51 2627;-21050230750937 -50 2626;46586248535971 -51 2628;71\
    918446574083 -51 2630;13595372890923 -49 2629;3418003027861 -47 2631;-4977787921477 -48 2633;3\
    2009083730091 -51 2632;7239647882325 -50 2634;-44204950681879 -51 2635;-22123984118381 -51 263\
    7;-12168435352715 -48 2636;-1758286744167 -48 2638;3621709084855 -51 2640;44542373621459 -51 2\
    639;54939681475363 -51 2641"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (19 : Fin 265) 211 54 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (19 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (19 : Fin 265)) 81129638414606681695789005144064 true
    211 54 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-22123984118381 -51 16186604;-1216843\
    5352715 -48 16186603;7239647882325 -50 16186602;-4977787921477 -48 16186600;3200908373009\
    1 -51 16186599;54939681475363 -51 16186507;3621709084855 -51 16186440;44542373621459 -51 1\
    6186439;-1758286744167 -48 16186379;-44204950681879 -51 16186375;73233796461283 -51 161846\
    85;7050522161765 -51 16184684;-3443297798647 -51 16184683;-115325353081185 -51 16184556;-5\
    743822880263 -51 16184555;72494289808719 -51 16184554;17325334028997 -50 16184552;46165824\
    826775 -51 16184551;49589257201659 -51 16184487;3418003027861 -47 16184459;71918446574083 \
    -51 16184396;13595372890923 -49 16184395;57544677456885 -51 16184392;71658508705695 -51 16\
    184391;46586248535971 -51 16184331;-2083666938897 -50 16184327;-2654808752980561192781 -7\
    6 16183532;-6192133377999358271001 -77 16183531;19763311495730265390707 -77 16183530;-3892\
    846967490446006227 -77 16183528;5350265527710520881865 -77 16183527;675996978587110635491\
    7 -75 16183435;861401144864107377635 -75 16183368;7907548615543368922295 -77 16183367;-142\
    90149394437 -50 16178444;-18611976385935 -50 16178442;-101406012146117 -51 16178440;-12841\
    4265188025 -50 16178412;-80896301159125 -51 16178411;87331535964915 -51 16178410;-10345919\
    991459 -51 16178408;-34536308336287 -50 16178407;-28101433522919 -50 16178316;-16126572622\
    203 -50 16178315;-18076450905609 -50 16178248;-96458361197921 -51 16178247;-5305760721849\
    1 -51 16178188;493509371909 -51 16178187;-22964506127771 -51 16178184;-12830731976779 -51 \
    16178183;233309808999643 -51 16176525;70802826331783 -51 16176524;9344751353231 -49 161764\
    92;-34725633248205 -50 16176491;-13620301412945 -49 16176269;22962041872201 -51 16176268;-\
    88875243792945 -50 16176267;-4770963774817 -51 16176266;2434535638191 -48 16176261;-203893\
    31623751 -51 16176260;-85896186734083 -50 16176205;-42374834309125 -51 16176204;-866516247\
    64141 -50 16176203;-19680856054885 -51 16176202;-15988874074429 -49 16176200;-689480006514\
    7 -49 16176199;54523478829721 -50 16176197;-22583785043209 -51 16176196;-29869172369 -50 1\
    6176194;20757545807381 -51 16176140;-40930558845605 -51 16176139;-76417279456031 -51 16176\
    132;-49380617058447 -50 16176130;48846229517177 -51 16175245;-73936521999043 -51 16175242;\
    -78910563494601 -51 16175237;11977457236061 -48 16175236;-106678380207225 -50 16175178;-19\
    051107483301 -48 16175176;-213012676715915 -51 16175175;-85690911321703 -51 16175172;-3046\
    1577920297 -51 16175170;7239647882325 -50 15709549;-4977787921477 -48 15709548;32009083730\
    091 -51 15709547;54939681475363 -51 15709483;3621709084855 -51 15709420;44542373621459 -5\
    1 15709419;-44204950681879 -51 15709387;-22623884506109 -49 15709260;-37047546370079 -49 1\
    5709259;7713001022005 -49 15709256;5276212960821 -49 15709255;18227104424149 -49 15709254;\
    110624731496271 -51 15709253;14808915517323 -51 15709251;10781304148995 -51 15709250;-1758\
    286744167 -48 15709195;-1266578483327 -48 15709186;49589257201659 -51 15708397;57544677456\
    885 -51 15708396;71658508705695 -51 15708395;72494289808719 -51 15708393;17325334028997 -5\
    0 15708392;46165824826775 -51 15708391;-2083666938897 -50 15708359;-85184900572229 -50 157\
    08232;-7181785528185 -50 15708231;-6027596915709 -51 15708230;-11795240431811 -48 15708229\
    \x3b-19113687856389 -51 15708227;-11092480421369 -48 15708226;73233796461283 -51 15644013;\
    7050522161765 -51 15644012;-3443297798647 -51 15644011;3418003027861 -47 15643947;71918446\
    574083 -51 15643884;13595372890923 -49 15643883;-113839593009543 -51 15643724;-32486836993\
    421 -51 15643723;44649466270031 -51 15643720;30364094932071 -51 15643719;12698442793091 -4\
    9 15643717;10335550931393 -49 15643715;21394441829805 -51 15643714;46586248535971 -51 1564\
    3659;26008256697 -42 15643650;6759969785871106354917 -75 15642861;861401144864107377635 -7\
    5 15642860;7907548615543368922295 -77 15642859;19763311495730265390707 -77 15642857;-38928\
    46967490446006227 -77 15642856;5350265527710520881865 -77 15642855;-662018672744270859415\
    9 -75 15642696;-7447647529275168167041 -76 15642695;-1008899533525516789727 -73 15642693;1\
    528503702403976396985 -77 15642691;-151937479845052303053 -72 15642690;-50717700801747 -5\
    1 8120460;-90718287095449 -51 8120458;17301296926283 -51 8120457;9291599619471 -51 8120453\
    \x3b-29200019762211 -50 8120452;-50824895293217 -51 8120420;-46930463993619 -51 8120361;30\
    72374422809 -50 8120356;-23648880363802227113905 -77 8055083;2808533973258159428919 -75 80\
    55082;-6903283516676510717171 -77 8055081;4099162170947849971413 -75 8055017;602318000178\
    7 -50 8054924;12356759123609204247819 -77 8054922;7030334598333814349801 -77 8054921;-1608\
    2970729473 -50 8054917;99779048369443 -51 8054916;-77467992048615 -49 8054884;-32047217114\
    56633755421 -76 8054825;-23724214252033 -49 8054820;109261410347567 -51 8052876;2764307037\
    7021 -50 8052874;-791188989073 -48 8052873;52778737025269 -50 8052869;-51435309009507 -51 \
    8052868;-12909523186375 -48 8052836;-28101433522919 -50 7330092;-18076450905609 -50 733009\
    1;-101406012146117 -51 7330089;-18611976385935 -50 7330057;-16126572622203 -50 7330028;-96\
    458361197921 -51 7330027;-10345919991459 -51 7330025;87331535964915 -51 7330024;-345363083\
    36287 -50 7330023;-22964506127771 -51 7329993;-12830731976779 -51 7329991;-15028789564921 \
    -49 7329931;-27417636580295 -50 7329929;-166315334871997 -51 7329927;121919878676071 -51 7\
    329926;35946645976023 -50 7329925;-21974969037515 -49 7329924;909990163317 -51 7329867;-14\
    8560445525281 -50 7329865;-131177009751033 -51 7329863;-51792670662289 -51 7329862;5027926\
    3683291 -50 7329861;-9032617549871 -48 7329860;-58321597512489 -51 7329858;-5305760721849\
    1 -51 7329833;493509371909 -51 7329831;-1910968957445 -49 7329828;-33468150885939 -51 7329\
    826;-4770963774817 -51 7328044;-15988874074429 -49 7328043;-20389331623751 -51 7328041;243\
    4535638191 -48 7328009;-19680856054885 -51 7327980;-6894800065147 -49 7327979;-22583785043\
    209 -51 7327977;54523478829721 -50 7327976;-29869172369 -50 7327975;-76417279456031 -51 73\
    27945;-49380617058447 -50 7327943;-35146278332615 -49 7327883;5941814287563 -51 7327881;-6\
    8505171111393 -51 7327879;1757867857669 -48 7327878;20467049958357 -50 7327877;65286664804\
    1 -47 7327876;38624526821083 -50 7327819;-14597381054331 -49 7327817;-16805282116007 -49 7\
    327815;-2087595688863 -48 7327814;50627289552923 -51 7327813;-102165180196579 -51 7327812;\
    16543921813985 -51 7327810;7713001022005 -49 7321676;5276212960821 -49 7321675;-6837155390\
    6055 -51 7321672;-12710675664649 -49 7321671;110624731496271 -51 7321669;14808915517323 -5\
    1 7321667;10781304148995 -51 7321666;18227104424149 -49 7321639;-1266578483327 -48 7321634\
    \x3b22962041872201 -51 7264556;-42374834309125 -51 7264555;70802826331783 -51 7264553;2333\
    09808999643 -51 7264521;-59201272309797 -50 7264492;-1020978254891 -49 7264491;-1436223959\
    0047 -48 7264489;38069230533325 -49 7264488;-34725633248205 -50 7264487;-1728298570291 -4\
    8 7264395;5246897887319 -49 7264393;-10848812253657 -49 7264391;140726065538569 -51 726438\
    9;989829544305 -45 7264388;21789540103661 -51 7264331;83493448156271 -51 7264329;-38535934\
    164603 -51 7264327;7473268455097 -48 7264325;22655512379655 -50 7264324;70242632594345 -5\
    1 7264322;20757545807381 -51 7264297;-40930558845605 -51 7264295;-21532983109881 -51 72642\
    92;-67114825564397 -50 7264290;-73936521999043 -51 7262508;-19051107483301 -48 7262507;119\
    77457236061 -48 7262505;-78910563494601 -51 7262473;-30031487372795 -49 7262444;-889419300\
    52151 -51 7262443;-164818507486281 -51 7262441;39563798082289 -50 7262440;-30461577920297 \
    -51 7262439;-127530666970175 -50 7262347;7348819264031 -50 7262345;2069783448849 -45 72623\
    43;-19556737675947 -50 7262341;100673976606573 -51 7262340;-97789199972661 -50 7262283;-16\
    5020404371849 -51 7262281;-55581389097665 -50 7262279;159911193252473 -51 7262277;30073791\
    042871 -51 7262276;9407468782223 -48 7262274;-33000718838735 -50 7256300;-15954413755161 -\
    50 7256299;-11795240431811 -48 7256297;-19113687856389 -51 7256296;-11092480421369 -48 725\
    6295;44649466270031 -51 7256140;30364094932071 -51 7256139;-51441301697673 -50 7256136;-45\
    98878829603 -50 7256135;12698442793091 -49 7256133;10335550931393 -49 7256131;213944418298\
    05 -51 7256130;-6027596915709 -51 7256103;26008256697 -42 7256098;-2550186498131027274788\
    3 -77 7254092;-14496087475889792646165 -77 7254091;4330735577500560756809 -77 7254088;1448\
    231448834703645771 -75 7254087;-1008899533525516789727 -73 7254085;1528503702403976396985 \
    -77 7254083;-151937479845052303053 -72 7254082;-50717700801747 -51 3139851;9291599619471 -\
    51 3139849;-29200019762211 -50 3139848;-50824895293217 -51 3139816;3072374422809 -50 31397\
    84;-16297056836230571746965 -77 3139689;-5533182223156238013 -76 3139688;20594797647874682\
    432353 -77 3139686;10743731359794199554115 -77 3139685;-64734074473027274671 -76 3139684;2\
    34141811676872216961 -76 3139683;-46930463993619 -51 3139624;-1545562092676999861051 -77 3\
    139619;6023180001787 -50 3137803;-16082970729473 -50 3137801;99779048369443 -51 3137800;-1\
    2649025787581 -46 3137736;24199862561153 -49 3137641;61726043245119 -49 3137640;2201634262\
    58375 -49 3137638;-116250460089431 -49 3137637;18596748978161 -47 3137635;-15028789564921 \
    -49 3127403;-6563743592929 -49 3127400;35946645976023 -50 3127397;-21974969037515 -49 3127\
    395;909990163317 -51 3127339;-42343908435219 -50 3127336;-51792670662289 -51 3127335;-1257\
    0177147977 -49 3127334;50279263683291 -50 3127333;-19976204057187 -49 3127331;-33468150885\
    939 -51 3127330;-58321597512489 -51 3127329;-23648880363802227113905 -77 3010827;280853397\
    3258159428919 -75 3010825;-6903283516676510717171 -77 3010824;4099162170947849971413 -75 3\
    010760;13076669599451122978059 -77 3010665;1957905608107782381545 -77 3010664;-32047217114\
    56633755421 -76 3010632;109261410347567 -51 3006731;52778737025269 -50 3006729;-5143530900\
    9507 -51 3006728;-12909523186375 -48 3006664;27643070377021 -50 3006569;-791188989073 -48 \
    3006568;-35146278332615 -49 2996491;20467049958357 -50 2996489;652866648041 -47 2996488;38\
    624526821083 -50 2996427;50627289552923 -51 2996425;-102165180196579 -51 2996424;165439218\
    13985 -51 2996422;-1728298570291 -48 2996331;81410611488619 -51 2996328;-5304603783207 -4\
    8 2996326;140726065538569 -51 2996325;989829544305 -45 2996323;1757867857669 -48 2996296;-\
    2087595688863 -48 2996294;-21532983109881 -51 2996291;21789540103661 -51 2996267;466951626\
    28261 -49 2996264;63462273880087 -51 2996262;7473268455097 -48 2996261;22655512379655 -50 \
    2996259;-67114825564397 -50 2996258;70242632594345 -51 2996257;-127530666970175 -50 299223\
    5;-34148590989115 -51 2992232;-19556737675947 -50 2992229;100673976606573 -51 2992227;-977\
    89199972661 -50 2992171;60676547277757 -51 2992168;6453984234217 -50 2992166;1599111932524\
    73 -51 2992165;30073791042871 -51 2992163;9407468782223 -48 2992161;259643550066138816133\
    1 -75 1030183;-586068373447928174269 -76 1030182;10743731359794199554115 -77 1030181;-1675\
    030241623054410393 -77 1030178;234141811676872216961 -76 1030177;-116250460089431 -49 5142\
    48;18596748978161 -47 514246;220163426258375 -49 514182;3360217259071 -46 514087;428297727\
    38193 -49 514086;-71669543979 -49 27022126124896256;1114046622409 -51 27022126124892224;-8\
    6071214881211 -51 27022126124892161;-96430368839623 -51 27022126122799104;-19124949201938\
    9 -51 27022126122795520;-69493428859757 -50 27022126122795072;52067537180941 -50 270221261\
    22795009;19078203073309 -50 27022126120701952;-17812079368543 -51 27022126120698368;742535\
    14356737 -50 27022126120697920;297139037067919 -51 27022126120697857;75174063287521 -51 27\
    022126116503616;3333082424401 -50 27022126116503553;-38656978475793 -50 27022126114406912;\
    -55794601752953 -50 27022126114406464;97956717830483 -51 27022126114406401"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 19 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ)
    orbit (19 : Fin 265) 19 246 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (19 : Fin 265)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (19 : Fin 265) 19 64 182 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (19 : Fin
      265) 83 64 118 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (19 : Fin
      265) 147 64 54 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq]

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

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows019Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows022Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 22 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "215752075899203 -52 2925;-365\
    9455945917 -50 2926;51284620259083 -51 2927;-21471457902561 -49 2928;-218611636320101 -50 \
    2929;-2315671502257439320487 -77 2930;-2554880382665371682571 -76 2931;1384590541142777889\
    823 -76 2932;4361608648134999415473 -77 2933;11909368144868748107939 -77 2934;-82305088769\
    03555703955 -77 2935;690479006376655225893 -74 2936;41182893292141 -51 2937;-1565391394186\
    09 -51 2938;8316971186641 -49 2939;-18696633650259 -50 2940;18289359509539 -49 2941;181225\
    09516933 -49 2942;116422097683827 -51 2943;-10091896278715 -51 2944;-3258968025233 -51 294\
    5;-104408573268371 -51 2946;168060226670571 -51 2947;15369053839113 -51 2948;312245149087\
    5 -51 2949;-5690286430323 -51 2950;5685474265005 -47 2951;3959549273469 -47 2952;-37512407\
    9825 -45 2953;4182373725779 -51 2954;822092028115 -47 2955;-35133676095315 -51 2956;280680\
    84239049 -51 2957;31932369816245 -51 2958;-14495429589439 -50 2959;-22491106713997 -51 296\
    0;23277170166587 -49 2961;14364080056839 -51 2962;-8023217640879 -50 2963;-57099800879239 \
    -51 2964;45205390630811 -51 2965;15486958678095 -49 2966;8477858696901 -49 2967;-116563550\
    76443 -50 2968;-3164435326911 -51 2969;-39905082954341 -51 2970;-8174552982687 -47 2971;10\
    867925955299 -51 2972;-75076313800799 -50 2973;-9657080540287 -51 2974;-40393132532399 -5\
    1 2975;-7055083716533 -51 2976;-18311559068677 -48 2977;34327812609739 -50 2978;-423379275\
    4697 -50 2979;-10988008642109 -49 2980;-37867286811203 -50 2981;49404381749343 -51 2982;-7\
    973237018209 -48 2983;-33057101368001 -51 2984;14512727240515 -50 2985;-63632985459 -41 29\
    86;16931018616067 -51 2987;-49095557072453 -51 2988"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (22 : Fin 265) 22 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (22 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (22 : Fin 265)) 81129638414606681695789005144064 true
    22 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "31623089691453 -51 2989;-19784487\
    16223 -48 2990;-737546427023 -51 2991;-1096497187083 -46 2992;-21147661451521 -50 2993;-785463\
    71631363 -51 2994;2085412931785 -49 2995;-3860021370493 -49 2996;11204259267715 -50 2997;44100\
    63242167 -50 2998;40092519184443 -51 2999;479829856605 -47 3000;41784015277761 -51 3001;217819\
    4284611 -50 3002;-2412112761741435376323 -77 3003;5888189519820149104917 -77 3004;138435525285\
    6722897333 -77 3005;2618020495878420282801 -75 3006;-5006311237321329466823 -77 3007;507157979\
    5942846230855 -77 3008;1143190772099112599115 -74 3009;17321745087799 -51 3010;-2679224362639 \
    -50 3011;24723273938579 -51 3012;-8584693262537 -51 3013;23364260433209 -51 3014;3202253920848\
    1 -51 3015;-5138725777235 -51 3016;1521443070791 -47 3017;31209912414963 -51 3018;136049317989\
    09 -50 3019;-14784089021607 -51 3020;1077991345759 -48 3021;-1989176345099 -48 3022;-180755080\
    73257 -51 3023;36364760593077 -51 3024;-8562552840873 -51 3025;6216147309665 -49 3026;45477429\
    39719 -49 3027;-8851614574353 -51 3028;2678373004951 -51 3029;2716398778547 -48 3030;720026414\
    8801 -51 3031;18993635755705 -51 3032;-4725059046845 -49 3033;-1088954306687 -48 3034;-3841640\
    3125455 -51 3035;-17789730116359 -50 3036;-90080512649071 -51 3037;56443772796081 -51 3038;-13\
    8229857083889 -51 3039;10925867276757 -50 3040;6160139988895 -50 3041;17741835723787 -50 3042;\
    -22160787704683 -51 3043;36140033478373 -51 3044;-11295964053771 -49 3045;12350744080543 -51 3\
    046;-16871556952665 -51 3047;20633104663983 -51 3048;17023632409791 -49 3049;29844413423631 -5\
    1 3050;-36640270336583 -50 3051;-3260793748069 -49 3052"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (22 : Fin 265) 86 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (22 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (22 : Fin 265)) 81129638414606681695789005144064 true
    86 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "623727651013449065711 -77 3053;-2\
    045147380164512541919 -77 3054;-2138650343239931827711 -77 3055;1228560202593697996867 -77 305\
    6;-8413047807869046422157 -77 3057;-4541514754562395704241 -77 3058;951865005633624744381 -77 \
    3059;-4584776677195 -50 3060;-9822124780637 -50 3061;3138591404735 -50 3062;-6858114765845 -5\
    1 3063;11328095935993 -50 3064;2673881851435 -51 3065;45124068530409 -51 3066;-15968605588341 \
    -51 3067;72964411265 -47 3068;25184531793895 -50 3069;51092972207039 -50 3070;24957003599353 -\
    50 3071;61774627503495 -51 3072;5441775102457 -47 3073;3397927010057 -45 3074;6896965654111 -5\
    0 3075;3152677261099 -51 3076;7326034846981 -51 3077;4985559542853 -48 3078;41820643496779 -5\
    1 3079;-12737487080531 -51 3080;14856628087593 -49 3081;11612696880619 -49 3082;3129021205915\
    3 -51 3083;-10065301095811 -51 3084;-23486472951289 -49 3085;31590391350103 -50 3086;-31965047\
    810303 -51 3087;35118692139957 -51 3088;106135315822427 -51 3089;41385700432803 -50 3090;-2733\
    8495755525 -51 3091;-215615469327 -49 3092;-35863299302103 -50 3093;43245416647861 -51 3094;81\
    24358605947 -49 3095;2397704423819 -51 3096;17144282031159 -50 3097;6024527429147 -51 3098;189\
    42293794567 -51 3099;-35857082095103 -51 3100;-13177734762683 -50 3101;-23418220314845 -49 310\
    2;40560484902867 -50 3103;-95697345038819 -51 3104;239021528962319 -51 3105;178663844362177 -5\
    0 3106;-161275663967 -45 3107;-30709075505905 -51 3108;-2312553234269 -48 3109;7020748664985 -\
    49 3110;64047172016565 -51 3111;-6424176536395 -50 3112;40321098311963 -51 3113;3806136527923\
    3 -51 3114;35430352567473 -50 3115;8317099032681 -49 3116"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (22 : Fin 265) 150 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (22 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (22 : Fin 265)) 81129638414606681695789005144064 true
    150 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "17495751851449 -49 3117;796357578\
    16479 -50 3118;33031354985501 -51 3119;-824540740713 -50 3120;11995255263067 -50 3121;74685725\
    516451 -51 3122;5331429573827 -51 3123;4729053581301 -51 3124;-7033561410011 -49 3125;15856345\
    981141 -50 3126;11179717884425 -50 3127;15675746776639 -51 3128;-9848052862601 -50 3129;595871\
    6960593 -51 3130;10507940315337 -50 3131;1543841138551249602713 -77 3132;-62197034998922967984\
    5 -74 3133;-13471932989374798398187 -77 3134;3528771786044167843351 -77 3135;-7372125480913501\
    931277 -77 3136;2829711887003764844719 -76 3137;-1548558754867390667737 -77 3138;2092394856103\
    73566171 -72 3139;22067513854051 -51 3140;11131191157907 -51 3141;3029507926181 -49 3142;18274\
    93483519 -49 3143;8682826647173 -48 3144;-7154133281223 -49 3145;3835950096283 -51 3146;351109\
    2720401 -51 3147;2271580980289 -47 3148;18615582253809 -51 3149;-34135581184247 -50 3150;-5520\
    4786187793 -51 3151;26631364840689 -51 3152;17077176598295 -51 3153;-16478113374159 -51 3154;-\
    4570096981127 -48 3155;-12446739812457 -51 3156;10147995955915 -50 3157;-3114919360941 -51 315\
    8;-176867210379 -47 3159;-19850247076243 -51 3160;4182620486507 -50 3161;17079292361373 -51 31\
    62;9220518204469 -51 3163;-9697028290273 -50 3164;16062419674093 -51 3165;-25172103002677 -51 \
    3166;-12009964477147 -51 3167"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (22 : Fin 265) 214 51 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (22 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (22 : Fin 265)) 81129638414606681695789005144064 true
    214 51 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "9220518204469 -51 27025925568725504;1\
    7079292361373 -51 27025925566628352;-19850247076243 -51 27025925499519488;-176867210379 -4\
    7 27025925367398912;-3114919360941 -51 27025925365301760;-12009964477147 -51 2702592523108\
    4032;-25172103002677 -51 27025925098963456;16062419674093 -51 27025925096866304;-969702829\
    0273 -50 27025925029757440;4182620486507 -50 27025924962648576;17077176598295 -51 27025923\
    421241856;26631364840689 -51 27025923419144704;-55204786187793 -51 27025923352035840;-3413\
    5581184247 -50 27025923219915264;18615582253809 -51 27025923217818112;10147995955915 -50 2\
    7025923083600384;-12446739812457 -51 27025922951479808;-4570096981127 -48 2702592294938265\
    6;-16478113374159 -51 27025922882273792;-7154133281223 -49 27025921273758208;868282664717\
    3 -48 27025921271661056;12115831847337 -49 27025920936116736;3660570969577 -49 27025920803\
    996160;12951731975167 -50 27025920801899008;1827493483519 -49 27025920667681280;-677626944\
    9842844280715 -77 27025918788632577;-7372125480913501931277 -77 27025918786535425;35287717\
    86044167843351 -77 27025918778146817;-6524321554781228106497 -77 27025918652317697;7203264\
    912558779292151 -77 27025918643929089;11179717884425 -50 27025715182436864;9036725600229 -\
    50 27025715115328000;8124358605947 -49 27025715113230848;10507940315337 -50 27025715048219\
    136;18942293794567 -51 27025715046121984;5958716960593 -51 27025714914001408;602452742914\
    7 -51 27025714911904256;-9848052862601 -50 27025714846892544;17144282031159 -50 2702571484\
    4795392;-7033561410011 -49 27025714779783680;-35863299302103 -50 27025714777686528;5331429\
    573827 -51 27025714712674816;-215615469327 -49 27025714710577664;4729053581301 -51 2702571\
    4645565952;-27338495755525 -51 27025714643468800;15856345981141 -50 27025714511348224;4324\
    5416647861 -51 27025714509251072;74685725516451 -51 27025712900735488;79635757816479 -50 2\
    7025712896544768;41385700432803 -50 27025712766521344;11995255263067 -50 27025712766517760\
    \x3b106135315822427 -51 27025712764420608;533153587599 -50 27025712762327040;3159039135010\
    3 -50 27025712758132736;-824540740713 -50 27025712695218176;35118692139957 -51 27025712691\
    023872;35430352567473 -50 27025712565191168;-10065301095811 -51 27025712563094016;17495751\
    851449 -49 27025712561000448;-23486472951289 -49 27025712556806144;8317099032681 -49 27025\
    712493891584;31290212059153 -51 27025712489697280;64047172016565 -51 27025646462960128;-25\
    585840153321 -51 27025646395851264;41820643496779 -51 27025646393754112;38061365279233 -5\
    1 27025646328742400;11612696880619 -49 27025646326645248;40321098311963 -51 27025646194524\
    672;14856628087593 -49 27025646192427520;-2312553234269 -48 27025646060306944;732603484698\
    1 -51 27025646058209792;-161275663967 -45 27025645993198080;3152677261099 -51 270256459911\
    00928;-30709075505905 -51 27025645926089216;6896965654111 -50 27025645923992064;7020748664\
    985 -49 27025645791871488;4985559542853 -48 27025645789774336;178663844362177 -50 27025644\
    181258241;40560484902867 -50 27025644177063937;-35857082095103 -51 27025643845714432;-8480\
    679383831 -49 27025643845713928;25184531793895 -50 27025643843616776;-23418220314845 -49 2\
    7025643841523712;3397927010057 -45 27025643841519624;239021528962319 -51 27025643841519617\
    \x3b51092972207039 -50 27025643837325320;5441775102457 -47 27025643833131009;2495700359935\
    3 -50 27025643831033864;-13177734762683 -50 27025643774410753;72964411265 -47 270256437639\
    25000;7200264148801 -51 27025440237421056;2716398778547 -48 27025440235323904;-10889543066\
    87 -48 27025440036094464;-4725059046845 -49 27025440033997312;18993635755705 -51 270254399\
    66888448;-8851614574353 -51 27025439899779584;4547742939719 -49 27025439767659008;62161473\
    09665 -49 27025439765561856;2678373004951 -51 27025439631344128;-8562552840873 -51 2702543\
    7888610816;36364760593077 -51 27025437886513664;-1989176345099 -48 27025437882322944;10779\
    91345759 -48 27025437880225792;-18075508073257 -51 27025437813116928;-14784089021607 -51 2\
    7025437746008064;13604931798909 -50 27025437613887488;31209912414963 -51 27025437611790336\
    \x3b32022539208481 -51 27025358498824200;23364260433209 -51 27025358492532744;152144307079\
    1 -47 27025358431715336;-5138725777235 -51 27025358425423880;24723273938579 -51 2702535829\
    1206152;-8584693262537 -51 27025358156988424;-2679224362639 -50 27025358029062152;17321745\
    087799 -51 27025358022770696;-15968605588341 -51 27023655542198272;2673881851435 -51 27023\
    655540101120;11328095935993 -50 27023655538003968;45124068530409 -51 27023655403786240;-98\
    22124780637 -50 27023655271665664;-4584776677195 -50 27023655269568512;3138591404735 -50 2\
    7023655202459648;-6858114765845 -51 27023655135350784;951865005633624744381 -77 2702365097\
    8824192;-2045147380164512541919 -77 27023650976698368;623727651013449065711 -77 2702365097\
    4601216;-8413047807869046422157 -77 27023650968338432;1228560202593697996867 -77 270236509\
    66241280;-2138650343239931827711 -77 27023650907492352;-4541514754562395704241 -77 2702365\
    0899132416;1384355252856722897333 -77 27023646683824136;1143190772099112599115 -74 2702364\
    6681726977;-5006311237321329466823 -77 27023646679629832;5071579795942846230855 -77 270236\
    46673338369;2618020495878420282801 -75 27023646671241224;5888189519820149104917 -77 270236\
    46545412104;-2412112761741435376323 -77 27023646537023496;-3260793748069 -49 2702358682272\
    1536;-36640270336583 -50 27023586820624384;29844413423631 -51 27023586818527232;-168715569\
    52665 -51 27023586552188928;12350744080543 -51 27023586550091776;88727634303147 -51 270235\
    86415874048;-11295964053771 -49 27023578232786944;36140033478373 -51 27023578230689792;177\
    41835723787 -50 27023578228592640;56443772796081 -51 27023577962254336;-17789730116359 -5\
    0 27023577960157184;10925867276757 -50 27023577825939456;2178194284611 -50 270232432253378\
    56;40092519184443 -51 27023243221143552;-3164435326911 -51 27023243091120128;8337272777104\
    5 -51 27023243086925824;-11656355076443 -50 27023243084828672;15486958678095 -49 270232430\
    82731520;11204259267715 -50 27023243019816960;-57099800879239 -51 27023243015622656;208541\
    2931785 -49 27023242952708096;-8023217640879 -50 27023242948513792;-3309979498819 -50 2702\
    3242818490368;45205390630811 -51 27023242816393216;14364080056839 -51 27023242814296064;-7\
    8546371631363 -51 27023234635403264;-737546427023 -51 27023234631208960;-21147661451521 -5\
    0 27023234564100096;23277170166587 -49 27023234501185536;-32039384582767 -50 2702323449699\
    1232;-22491106713997 -51 27023234494894080;31932369816245 -51 27023234492796928;-197844871\
    6223 -48 27023234429882368;28068084239049 -51 27023234425688064;-49095557072453 -51 270232\
    34362773504;-35133676095315 -51 27023234358579200;31623089691453 -51 27023234228555776;822\
    092028115 -47 27023234224361472;14512727240515 -50 27023103773114880;16931018616067 -51 27\
    023103638897152;-1393251847169 -45 27023103504679424;4182373725779 -51 27023103500485120;3\
    959549273469 -47 27023103496290816;-7973237018209 -48 27023103437570560;-5690286430323 -5\
    1 27023103429181952;-33057101368001 -51 27023103370461696;5685474265005 -47 27023103362073\
    088;-37867286811203 -50 27023103303352832;3122451490875 -51 27023103294964224;494043817493\
    43 -51 27023103169135104;15369053839113 -51 27023103160746496;-18311559068677 -48 27023086\
    593245248;-40393132532399 -51 27023086257701376;-10988008642109 -49 27023086257700928;-817\
    4552982687 -47 27023086123483648;-112876158777765 -51 27023086123483200;18122509516933 -4\
    9 27023086119288896;-18696633650259 -50 27023086115094592;168060226670571 -51 270230861129\
    97440;-10091896278715 -51 27023086108803136;-75076313800799 -50 27023085989265472;-1565391\
    39418609 -51 27023085974585408;-2706676825890313896811 -77 27022143573200896;1190936814486\
    8748107939 -77 27022143571103744;1384590541142777889823 -76 27022143503994880;-74815211719\
    5743949669 -77 27022143304765440;-2315671502257439320487 -77 27022143302668288;-2186116363\
    20101 -50 27022126120730624;-21471457902561 -49 27022126116536320;-3659455945917 -50 27022\
    126114439168;51284620259083 -51 22518131559760896;65396657194245 -51 22518131559760392;-22\
    160787704683 -51 22518131559760385;215752075899203 -52 22518131557663744;116422097683827 -\
    51 22518131557663296;-7055083716533 -51 22518131557663240;6160139988895 -50 22518131557663\
    233;18289359509539 -49 22518131490554432;-9657080540287 -51 22518131490554376;-13822985708\
    3889 -51 22518131490554369;10867925955299 -51 22518131358433856;8316971186641 -49 22518131\
    358433800;-90080512649071 -51 22518131358433793;41182893292141 -51 22518131356336704;-3990\
    5082954341 -51 22518131356336648;-38416403125455 -51 22518131356336641"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 22 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ)
    orbit (22 : Fin 265) 22 243 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (22 : Fin 265)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (22 : Fin 265) 22 64 179 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (22 : Fin
      265) 86 64 115 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (22 : Fin
      265) 150 64 51 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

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

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows022Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows023Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 23 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "97810958787107 -50 3168;-10106825\
    024167 -49 2928;102015180785211 -51 3169;136958232621251 -49 3170;1060140188819390028361 -73 3\
    171;2096785353023629825277 -77 3172;38949070108918451423 -72 3173;1532682448358855692923 -77 3\
    174;-5989362875388309642763 -77 3175;-6812990401728549143207 -77 3176;362887838516557789643 -7\
    6 3177;-113691676870441 -51 3178;21107299053757 -49 3179;24659707757591 -51 3180;8094880728506\
    9 -51 3181;49731845862391 -50 3182;5106759771883 -50 3183;-60609600892211 -50 3184;92573054922\
    725 -51 3185;-71426919535141 -51 3186;35342034378321 -49 3187;7908772066795 -50 3188;868815609\
    98505 -51 3189;203063147516471 -51 3190;80081224034591 -51 3191;95227140892243 -51 3192;627881\
    71035737 -50 3193;-3047366538195 -47 3194;131236399001285 -51 3195;3922551238457 -49 3196;-409\
    76359883649 -50 3197;4640274864203 -51 3198;13780086460559 -50 3199;-16778799283897 -49 3200;2\
    0385800955779 -50 3201;9501029950971 -49 3202;-1906775280513 -50 3203;-8954618460991 -51 3204;\
    11922696212313 -50 3205;-1021069929671 -48 3206;-27546899338925 -50 3207;-15696910666743 -49 3\
    208;-52325453342605 -50 3209;-29827652937237 -51 3210;2631737114551 -48 3211;-5646455175751 -5\
    0 3212;64970492153553 -51 3213;128432132423083 -51 3214;156198171325381 -51 3215;9501865402825\
    1 -51 3216;-41587093394653 -50 3217;42613766131473 -50 3218;-89014496876105 -51 3219;-12497564\
    230141 -48 3220;128471347791325 -50 3221;28209642802247 -51 3222;-7149064658943 -50 3223;79472\
    85617645 -49 3224;-15458855499333 -50 3225;84134724469621 -51 3226;20028104690591 -51 3227;440\
    75489885665 -50 3228;-5282726594347 -50 3229;-5409694624045 -47 3230"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (23 : Fin 265) 23 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (23 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (23 : Fin 265)) 81129638414606681695789005144064 true
    23 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-6007109294827 -48 3231;-3151\
    562410649 -49 3232;-39361894426365 -51 3233;1523279340017 -46 3234;-6788344268405 -48 3235\
    \x3b-43697093775913 -51 3236;-2883798874893 -50 3237;9796656971683 -51 3238;-2628088923365\
    7 -50 3239;-76684767478915 -50 3240;-49603792302475 -51 3241;-25198845866295 -51 3242;-546\
    6833387145 -50 3243;-1752372764514634239751 -75 3244;-2458099987238332695353 -77 3245;-741\
    6994588245743602739 -77 3246;3799489809845402294441 -77 3247;4968967868280666833021 -77 32\
    48;-12778978154630606044385 -77 3249;-3902305639536412391095 -76 3250;-173850474289 -48 32\
    51;1028104096489 -51 3252;17778909496151 -50 3253;6892357279827 -50 3254;-254852347389 -4\
    9 3255;-46534153348835 -51 3256;-11897391784465 -51 3257;21878586929581 -51 3258;-13942892\
    8538489 -51 3259;-97150316833681 -51 3260;-89465281149491 -51 3261;-64864842125903 -51 326\
    2;-50535988467635 -50 3263;12522406617925 -50 3264;10062912877341 -50 3265;3515183482475 -\
    51 3266;-28107652708411 -51 3267;-9716879949657 -49 3268;42861112303497 -50 3269;-26758518\
    52573 -47 3270;-7480297877875 -48 3271;-43785977714813 -50 3272;-9429790487789 -50 3273;-2\
    9025273955387 -51 3274;3257002215219 -50 3275;141432412868261 -51 3276;-391352183065 -44 3\
    277;24672306763041 -50 3278;18624765412101 -50 3279;282819537473265 -51 3280;-132251319630\
    971 -51 3281;-106431530360675 -51 3282;88616407429115 -51 3283;19969732901595 -51 3284;-97\
    9639529519 -50 3285;7586998886677 -51 3286;-64583456400247 -51 3287;-11150243897675 -49 32\
    88;-9388040661307 -50 3289;-230357791366663 -51 3290;77761840009777 -51 3291;-425748424403\
    19 -51 3292;-15905732696635 -51 3293;-3099087715466553583477 -75 3294"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (23 : Fin 265) 87 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (23 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (23 : Fin 265)) 81129638414606681695789005144064 true
    87 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "51137751299229305809 -74 3295\
    \x3b3350338084169018712201 -76 3296;8482072894823820986781 -76 3297;-39096678621526349120\
    9 -75 3298;16664804648378722300919 -77 3299;8315287974583407797605 -77 3300;-6651487949995\
    3 -51 3301;52821378995241 -51 3302;-28293191411745 -51 3303;88546401409789 -51 3304;-69154\
    0951869 -44 3305;-8898288477549 -51 3306;20683083526361 -50 3307;60455266141881 -51 3308;-\
    72780064387249 -51 3309;-183215274129281 -51 3310;43290720169993 -49 3311;-13483209199454\
    5 -50 3312;-1954409052295 -46 3313;-286605335948869 -51 3314;-99963074016691 -51 3315;3984\
    2600370399 -51 3316;-13009130432405 -50 3317;2778798743511 -50 3318;-743473317711 -50 3319\
    \x3b-39373738501005 -51 3320;-39515408513263 -50 3321;-18349161421949 -50 3322;-1218589975\
    809 -47 3323;-30803583557541 -51 3324;-5899909804543 -50 3325;111882516511 -44 3326;-10119\
    7698679123 -51 3327;-33032908030989 -49 3328;28942865449953 -51 3329;-45657884773249 -50 3\
    330;7356969836891 -51 3331;20516156935295 -51 3332;-30506710485621 -50 3333;3805606807217 \
    -49 3334;11319348854725 -51 3335;-109139359798411 -51 3336;-40856435475471 -51 3337;-27349\
    870913781 -51 3338;7904955476599 -50 3339;-6226663727501 -51 3340;-123707611741481 -51 334\
    1;-108809719777741 -51 3342;-31021755203953 -51 3343;17738934540323 -50 3344;-146285031579\
    73 -49 3345;-84902420237273 -50 3346;-49656449022629 -49 3347;24315408675293 -50 3348;3342\
    9915525515 -50 3349;-1880024247075 -51 3350;-46971844931045 -51 3351;-19486683077733 -51 3\
    352;-12901258460105 -49 3353;4628819521767 -50 3354;-2449216542115 -47 3355;5715516024739\
    5 -51 3356;-62134832993559 -51 3357;19455140648713 -50 3358"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (23 : Fin 265) 151 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (23 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (23 : Fin 265)) 81129638414606681695789005144064 true
    151 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-80604499785999 -51 3359;-182\
    82575699507 -49 3360;-37994927559729 -50 3361;-13917168530357 -51 3362;-19248694153835 -4\
    8 3363;29144916030689 -51 3364;-28306806398143 -51 3365;-10725240313113 -51 3366;-19808135\
    176901 -51 3367;-82501073945547 -51 3368;-157492926972161 -51 3369;-148519368031 -50 3370;\
    -72743527345513 -51 3371;18352261164301 -51 3372;2929266654931063781457 -77 3373;682705389\
    68719775099 -74 3374;11042569390278100094737 -77 3375;858424937565297232833 -76 3376;39787\
    4702634887319507 -77 3377;13045292721520633366513 -77 3378;14147344158913697474179 -77 337\
    9;125358096362629470209 -75 3380;18828388698671 -51 3381;-36375793296203 -51 3382;-2935472\
    136049 -48 3383;-28145702144575 -51 3384;5634213136203 -51 3385;-14892632358897 -49 3386;1\
    3450306066943 -51 3387;5065450982295 -50 3388;45577937582935 -50 3389;21393817524237 -49 3\
    390;28637770286189 -51 3391;128341894657937 -51 3392;-4621982225671 -51 3393;-479240523356\
    49 -50 3394;7553797296631 -51 3395;18097806908459 -51 3396;70226353103039 -51 3397;2959657\
    2453701 -51 3398;-18847795459609 -50 3399;-25638993597173 -51 3400;-372866917757 -49 3401;\
    -9379452096521 -51 3402;-31966403849285 -51 3403;-42704539429853 -51 3404;-12120516751211 \
    -51 3405;71729324896175 -51 3406;-4236718555073 -51 3407;-1218644357901 -51 3408"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (23 : Fin 265) 215 50 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (23 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (23 : Fin 265)) 81129638414606681695789005144064 true
    215 50 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-372866917757 -49 16186605;-256389935\
    97173 -51 16186604;-18847795459609 -50 16186603;-42704539429853 -51 16186600;-319664038492\
    85 -51 16186599;-1218644357901 -51 16186503;-4236718555073 -51 16186440;71729324896175 -5\
    1 16186439;-9379452096521 -51 16186379;-12120516751211 -51 16186375;-14892632358897 -49 16\
    184684;5634213136203 -51 16184683;-2935472136049 -48 16184651;128341894657937 -51 16184557\
    \x3b-3869011505007 -50 16184556;104403658795619 -51 16184555;-47924052335649 -50 16184552;\
    -4621982225671 -51 16184551;45577937582935 -50 16184491;29596572453701 -51 16184455;506545\
    0982295 -50 16184396;13450306066943 -51 16184395;70226353103039 -51 16184392;1809780690845\
    9 -51 16184391;-28145702144575 -51 16184331;7553797296631 -51 16184327;1104256939027810009\
    4737 -77 16183533;68270538968719775099 -74 16183532;2929266654931063781457 -77 16183531;39\
    7874702634887319507 -77 16183528;858424937565297232833 -76 16183527;125358096362629470209 \
    -75 16183431;14147344158913697474179 -77 16183368;13045292721520633366513 -77 16183367;-10\
    725240313113 -51 16178445;29144916030689 -51 16178444;-82501073945547 -51 16178440;3805606\
    807217 -49 16178413;-89320227369385 -51 16178412;20516156935295 -51 16178411;-123968351529\
    77 -47 16178408;-109139359798411 -51 16178407;18352261164301 -51 16178312;-6226663727501 -\
    51 16178311;-72743527345513 -51 16178248;7904955476599 -50 16178247;-19808135176901 -51 16\
    178188;11319348854725 -51 16178187;-148519368031 -50 16178184;-27349870913781 -51 16178183\
    \x3b-19486683077733 -51 16176524;-65317925433473 -50 16176492;-39373738501005 -51 16176491\
    \x3b-1880024247075 -51 16176301;-2449216542115 -47 16176300;-6969921062961 -50 16176299;10\
    5785977597981 -51 16176269;19455140648713 -50 16176268;-88153093858369 -51 16176267;-19248\
    694153835 -48 16176264;-80604499785999 -51 16176260;6882501430243 -48 16176205;11789300578\
    471 -50 16176204;-432176656735 -45 16176203;-3280099346733 -50 16176200;-45657884773249 -5\
    0 16176199;-801804433289 -43 16176196;-101197698679123 -51 16176194;-46971844931045 -51 16\
    176140;-743473317711 -50 16176139;-37994927559729 -50 16176132;28942865449953 -51 16176130\
    \x3b-123707611741481 -51 16175245;-31021755203953 -51 16175242;-49656449022629 -49 1617524\
    0;17738934540323 -50 16175236;-146012496953511 -50 16175178;-96605033811265 -51 16175176;-\
    179692700168059 -50 16175175;-30263775576333 -49 16175172;-134832091994545 -50 16175170;-4\
    3785977714813 -50 15709548;-7480297877875 -48 15709547;3257002215219 -50 15709420;-2902527\
    3955387 -51 15709419;-9429790487789 -50 15709387;42861112303497 -50 15709355;-37286691775\
    7 -49 15709261;-64506513395801 -51 15709260;-65803243627629 -51 15709259;-1218644357901 -5\
    1 15709257;-4236718555073 -51 15709256;71729324896175 -51 15709255;-9379452096521 -51 1570\
    9254;-42704539429853 -51 15709251;-31966403849285 -51 15709250;-2675851852573 -47 15709195\
    \x3b-12120516751211 -51 15709186;3515183482475 -51 15708396;10062912877341 -50 15708395;-5\
    0535988467635 -50 15708392;-64864842125903 -51 15708391;12522406617925 -50 15708359;-89465\
    281149491 -51 15708327;33836049038739 -50 15708233;-61697604082647 -50 15708232;-107150233\
    772875 -51 15708231;-28145702144575 -51 15708230;-14892632358897 -49 15708227;563421313620\
    3 -51 15708226;-46534153348835 -51 15644012;-254852347389 -49 15644011;21878586929581 -51 \
    15643884;-11897391784465 -51 15643883;17778909496151 -50 15643819;128341894657937 -51 1564\
    3725;14832937191339 -50 15643724;21046116575659 -49 15643723;29596572453701 -51 15643721;7\
    0226353103039 -51 15643720;18097806908459 -51 15643719;-47924052335649 -50 15643715;-46219\
    82225671 -51 15643714;6892357279827 -50 15643659;7553797296631 -51 15643650;-3902305639536\
    412391095 -76 15642860;-12778978154630606044385 -77 15642859;4968967868280666833021 -77 15\
    642856;3799489809845402294441 -77 15642855;-7416994588245743602739 -77 15642791;1154400177\
    5728617975573 -77 15642697;6117704241712561489809 -76 15642696;4482534159196580094483 -76 \
    15642695;397874702634887319507 -77 15642691;858424937565297232833 -76 15642690;60455266141\
    881 -51 8120459;52821378995241 -51 8120458;-66514879499953 -51 8120457;-8898288477549 -51 \
    8120453;-691540951869 -44 8120452;-28293191411745 -51 8120425;88546401409789 -51 8120361;2\
    0683083526361 -50 8120356;-15905732696635 -51 8055084;-42574842440319 -51 8055082;77761840\
    009777 -51 8055081;8315287974583407797605 -77 8054923;-323002349348721439791 -74 8054922;-\
    4182618313520079955829 -75 8054921;3350338084169018712201 -76 8054919;-3909667862152634912\
    09 -75 8054917;8482072894823820986781 -76 8054916;-9388040661307 -50 8054889;-230357791366\
    663 -51 8054825;16664804648378722300919 -77 8054820;7586998886677 -51 8052875;186247654121\
    01 -50 8052874;-391352183065 -44 8052873;-979639529519 -50 8052869;88616407429115 -51 8052\
    868;-132251319630971 -51 8052841;-5466833387145 -50 7330091;-76684767478915 -50 7330089;-2\
    9827652937237 -51 7330027;-112391434969447 -51 7330025;-27546899338925 -50 7330023;-251988\
    45866295 -51 7329993;-52325453342605 -50 7329991;9796656971683 -51 7329961;11922696212313 \
    -50 7329959;18352261164301 -51 7329932;-72743527345513 -51 7329931;-1819022218153 -48 7329\
    929;-10725240313113 -51 7329928;-18630712429567 -50 7329927;-19808135176901 -51 7329926;-8\
    2501073945547 -51 7329924;-6226663727501 -51 7329868;7904955476599 -50 7329867;-1669525468\
    0257 -49 7329865;3805606807217 -49 7329864;16702606374269 -51 7329863;11319348854725 -51 7\
    329862;-12396835152977 -47 7329860;-109139359798411 -51 7329858;-26280889233657 -50 732983\
    3;-1021069929671 -48 7329831;-148519368031 -50 7329828;-27349870913781 -51 7329826;-678834\
    4268405 -48 7328043;-3151562410649 -49 7328041;9501029950971 -49 7327979;-106477091561953 \
    -51 7327977;13780086460559 -50 7327975;1523279340017 -46 7327945;20385800955779 -50 732794\
    3;-6007109294827 -48 7327913;4640274864203 -51 7327911;-2449216542115 -47 7327884;46288195\
    21767 -50 7327883;9516341040473 -49 7327881;-1880024247075 -51 7327880;-3773222179067 -49 \
    7327879;-46971844931045 -51 7327878;-19486683077733 -51 7327876;-1218589975809 -47 7327820\
    \x3b-18349161421949 -50 7327819;-56286687424765 -50 7327817;2778798743511 -50 7327816;5553\
    2805324227 -51 7327815;-743473317711 -50 7327814;-65317925433473 -50 7327812;-393737385010\
    05 -51 7327810;3257002215219 -50 7321676;-29025273955387 -51 7321675;42861112303497 -50 73\
    21673;-9716879949657 -49 7321672;-28107652708411 -51 7321671;-43785977714813 -50 7321667;-\
    7480297877875 -48 7321666;-2675851852573 -47 7321639;-9429790487789 -50 7321634;4407548988\
    5665 -50 7264555;84134724469621 -51 7264553;131236399001285 -51 7264491;-28729759920529 -5\
    1 7264489;62788171035737 -50 7264487;7947285617645 -49 7264425;80081224034591 -51 7264423;\
    -19248694153835 -48 7264396;-13917168530357 -51 7264395;42682401524821 -50 7264393;1945514\
    0648713 -50 7264392;4404009828841 -46 7264391;-80604499785999 -51 7264388;7356969836891 -5\
    1 7264332;-45657884773249 -50 7264331;-6524487231743 -49 7264329;111882516511 -44 7264328;\
    14019494360241 -49 7264327;-801804433289 -43 7264324;-101197698679123 -51 7264322;-1545885\
    5499333 -50 7264297;95227140892243 -51 7264295;-37994927559729 -50 7264292;28942865449953 \
    -51 7264290;128471347791325 -50 7262507;42613766131473 -50 7262505;7908772066795 -50 72624\
    43;10346905918039 -49 7262441;92573054922725 -51 7262439;95018654028251 -51 7262377;510675\
    9771883 -50 7262375;-49656449022629 -49 7262348;-84902420237273 -50 7262347;-1350005220929\
    83 -51 7262345;-31021755203953 -51 7262344;-217663378849 -44 7262343;17738934540323 -50 72\
    62340;-99963074016691 -51 7262284;-286605335948869 -51 7262283;-27391570853099 -50 7262281\
    \x3b43290720169993 -49 7262280;11649131827779 -51 7262279;-30263775576333 -49 7262276;-134\
    832091994545 -50 7262274;21878586929581 -51 7256300;-11897391784465 -51 7256299;-465341533\
    48835 -51 7256296;-254852347389 -49 7256295;17778909496151 -50 7256231;3515183482475 -51 7\
    256140;10062912877341 -50 7256139;-89465281149491 -51 7256137;-12015276592149 -48 7256136;\
    -140819732332801 -51 7256135;-50535988467635 -50 7256131;-64864842125903 -51 7256130;68923\
    57279827 -50 7256103;12522406617925 -50 7256098;-3902305639536412391095 -76 7254092;-12778\
    978154630606044385 -77 7254091;-7416994588245743602739 -77 7254089;-245809998723833269535\
    3 -77 7254088;-1752372764514634239751 -75 7254087;4968967868280666833021 -77 7254083;37994\
    89809845402294441 -77 7254082;-6812990401728549143207 -77 3139849;-5989362875388309642763 \
    -77 3139848;362887838516557789643 -76 3139784;38949070108918451423 -72 3139752;60455266141\
    881 -51 3139691;5641568092307714741501 -77 3139689;781156563673219160649 -73 3139688;-2829\
    3191411745 -51 3139687;88546401409789 -51 3139686;-8898288477549 -51 3139684;-69154095186\
    9 -44 3139683;1532682448358855692923 -77 3139624;20683083526361 -50 3139619;10201518078521\
    1 -51 3137801;97810958787107 -50 3137800;136958232621251 -49 3137736;-15905732696635 -51 3\
    137643;-11150243897675 -49 3137641;-64583456400247 -51 3137640;-249133872689277 -51 313763\
    8;-42574842440319 -51 3137636;77761840009777 -51 3137635;-5466833387145 -50 3127403;979665\
    6971683 -51 3127401;-43697093775913 -51 3127400;-76684767478915 -50 3127395;-2982765293723\
    7 -51 3127339;11922696212313 -50 3127337;-67283994678091 -51 3127336;-1021069929671 -48 31\
    27335;-1906775280513 -50 3127334;-68795140417871 -50 3127331;-52325453342605 -50 3127330;-\
    27546899338925 -50 3127329;8315287974583407797605 -77 3010667;51137751299229305809 -74 301\
    0665;-3099087715466553583477 -75 3010664;3350338084169018712201 -76 3010662;-3909667862152\
    63491209 -75 3010660;8482072894823820986781 -76 3010659;16664804648378722300919 -77 301062\
    7;7586998886677 -51 3006571;18624765412101 -50 3006569;-391352183065 -44 3006568;-13225131\
    9630971 -51 3006566;-979639529519 -50 3006564;88616407429115 -51 3006563;44075489885665 -5\
    0 2996491;84134724469621 -51 2996488;131236399001285 -51 2996427;-28729759920529 -51 29964\
    24;62788171035737 -50 2996422;7947285617645 -49 2996392;80081224034591 -51 2996390;-678834\
    4268405 -48 2996331;-6007109294827 -48 2996329;17644189613553 -51 2996328;116508033531751 \
    -51 2996326;-3151562410649 -49 2996323;-15458855499333 -50 2996296;95227140892243 -51 2996\
    294;1523279340017 -46 2996291;9501029950971 -49 2996267;4640274864203 -51 2996265;-3759798\
    79239 -43 2996264;102571765952333 -51 2996262;-106477091561953 -51 2996259;20385800955779 \
    -50 2996258;13780086460559 -50 2996257;128471347791325 -50 2992235;95018654028251 -51 2992\
    233;-5646455175751 -50 2992232;42613766131473 -50 2992227;7908772066795 -50 2992171;510675\
    9771883 -50 2992169;26172617463519 -48 2992168;21107299053757 -49 2992166;10346905918039 -\
    49 2992163;92573054922725 -51 2992161;38949070108918451423 -72 1030185;4536834751728106897\
    75 -74 1030183;1060140188819390028361 -73 1030182;-6087214724695433563921 -77 1030178;-598\
    9362875388309642763 -77 1030177;136958232621251 -49 514084;102015180785211 -51 514082;9781\
    0958787107 -50 514081;49731845862391 -50 27022126126989824;156198171325381 -51 27022126126\
    989376;282819537473265 -51 27022126126989320;11203774988893 -48 27022126124892224;24672306\
    763041 -50 27022126124892161;-113691676870441 -51 27022126122795520;2631737114551 -48 2702\
    2126122795072;141432412868261 -51 27022126122795009;-10106825024167 -49 27022126116536320;\
    -80220708205623 -50 27022126116503616;19969732901595 -51 27022126116503560;-6060960089221\
    1 -50 27022126114406912;-41587093394653 -50 27022126114406464;-106431530360675 -51 2702212\
    6114406408"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 23 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ)
    orbit (23 : Fin 265) 23 242 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (23 : Fin 265)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (23 : Fin 265) 23 64 178 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (23 : Fin
      265) 87 64 114 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (23 : Fin
      265) 151 64 50 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 23 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 23 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows023Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows024Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 24 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "271451584146919 -52 2925;-1019151\
    82699361 -51 2926;-297561810014079 -51 2929;-11857762683224527125651 -77 2931;-164855758323908\
    0461125 -75 2930;4301999055699119400317 -77 2932;4674140744193271459049 -76 2933;-322469091332\
    7889661 -76 2935;1292561824279360427229 -77 2934;6747896271647977621103 -75 2936;2266761055314\
    3 -50 2972;-174736433366951 -51 2973;-21977520797231 -50 2970;-49899182524949 -49 2971;-353951\
    10529785 -50 2974;-25165597680999 -49 2975;59032313101083 -50 2978;-36217692601161 -49 2979;28\
    237196570921 -50 2976;-246870175471355 -51 2977;41938315082703 -50 2980;10114254620259 -50 298\
    2;-29290034735305 -50 2981;-6968001124809 -50 2983;-2916567114087 -50 2984;40495925913291 -51 \
    2986;116667701627331 -51 2985;6107091658789 -50 2987;1880498116657 -49 2989;-97184299088969 -5\
    1 2988;-43750096115781 -51 2990;-22893806254605 -51 2992;-17710004504159 -49 2991;120478335791\
    47 -51 2993;-2440952378277 -49 2994;-5682582203195 -49 2996;-17807795630701 -51 2995;-45620276\
    168135 -50 2997;65392244647169 -51 2998;17809320937013 -51 3000;48061724861015 -51 2999;224824\
    83321911 -50 3001;9044873963661 -50 3002;3727394876909 -50 2939;-28496878298049 -49 2940;11826\
    7720318395 -51 2937;-73252176873529 -50 2938;34668271829191 -50 2941;-14087145766501 -50 2942;\
    -24962406736089 -51 2945;-146257767204971 -51 2946;104842549691695 -50 2943;-27665571985833 -5\
    0 2944;9806996320129 -51 2947;13163259484593 -51 2949;6720543326241 -48 2948;33843539944961 -5\
    1 2950;9227825568279 -49 2951;13903821969749 -50 2953;15788015954845 -50 2952;29007579490791 -\
    51 2954;-8173858175317 -51 2956;-1484372390709 -51 2955;-7074646132905 -51 2957"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (24 : Fin 265) 24 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (24 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (24 : Fin 265)) 81129638414606681695789005144064 true
    24 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-51778814396861 -51 2959;-6059101\
    983581 -48 2958;168423384985 -48 2960;-24189827790161 -51 2961;-2562633478055 -47 2963;2239895\
    285697 -51 2962;-93861642782407 -51 2964;20045222387993 -50 2965;50889879805449 -51 2967;-2132\
    0158858109 -51 2966;22408606499247 -49 2968;367734703921 -49 2969;-179991052893994429093 -73 3\
    004;588156792167828667783 -77 3003;1724626695644375782473 -76 3005;7602937482282234837791 -77 \
    3007;3295515276673843810841 -75 3006;-1131096589690104461805 -77 3009;-1728272599310035307369 \
    -77 3008;1720669499911 -47 3011;10841550324403 -50 3010;4433378678455 -51 3012;-284749009613 -\
    47 3013;-6425754281989 -51 3015;58239388771615 -51 3014;7527575032123 -51 3017;3436636435517 -\
    51 3016;28625470503531 -50 3019;33754318051403 -51 3018;8816374389175 -51 3020;-2759986574256\
    3 -50 3022;-548105349437 -47 3021;-6123790565223 -51 3023;-55706980202183 -51 3025;-4059531132\
    3797 -51 3024;-17981972071881 -51 3027;12644154316147 -51 3026;-35687964885813 -50 3028;742187\
    4914113 -51 3029;14083629816359 -51 3031;57382513690415 -51 3030;59562497652501 -51 3032;-8813\
    96698921 -47 3034;2621905000237 -48 3033;31761588900379 -51 3037;48154429959483 -51 3038;-3922\
    102951405 -46 3035;94922509887293 -51 3036;-77062512358533 -50 3039;7543987431905 -48 3040;188\
    63558943125 -50 3043;29328911168465 -50 3044;29402654630981 -51 3041;42088182395323 -51 3042;4\
    7575161649789 -51 3045;-12855105010621 -49 3047;-68190786705207 -51 3046;-1820661337117 -47 30\
    48;-61076815510651 -51 3049;-70206517171183 -51 3051;-53378441824161 -51 3050;-19599541877385 \
    -51 3052;-859018050457292724235 -77 3054;6088898893887421698421 -76 3053"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (24 : Fin 265) 88 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (24 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (24 : Fin 265)) 81129638414606681695789005144064 true
    88 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "7266825518832701946057 -77 3055;-\
    7069014488895862046563 -77 3057;8148421448993419426929 -77 3056;-9628782143045990986921 -77 30\
    58;-18117811850045117937395 -77 3059;20446070075447 -51 3061;-3006867702411 -48 3060;-50325114\
    83663 -50 3062;3556059936529 -51 3063;13861006282371 -48 3065;60351314487039 -51 3064;10403580\
    267993 -48 3066;-20468311121567 -51 3067;-61393403591393 -51 3101;-26537871911107 -51 3100;658\
    48714999961 -51 3102;47373981960641 -51 3104;-23407330022441 -48 3103;10819404483505 -46 3105;\
    140674550050821 -49 3106;-51325048589973 -51 3108;-2254171491795 -49 3107;-6726441257371 -50 3\
    109;56156150224005 -51 3110;21859826967755 -51 3112;28966633138881 -51 3111;22692573777197 -5\
    1 3113;30810885003261 -50 3114;21760315285407 -50 3116;20309448621735 -49 3115;12082459813363 \
    -49 3117;27325142811877 -51 3119;108300372421959 -51 3118;26529029089073 -51 3120;143270266803\
    131 -51 3121;12569716776303 -48 3122;1125022796129 -48 3124;9269640361479 -50 3123;-3975589628\
    1021 -51 3125;6116166333383 -51 3126;13447234885609 -50 3128;-3509708584243 -50 3127;209785877\
    78879 -51 3129;20573270319075 -51 3130;40579934195329 -51 3131;123491401700347 -51 3069;-15838\
    2994694411 -51 3068;-31984852490551 -51 3070;2569817513801 -48 3072;194805330127579 -51 3071;2\
    95450871890959 -51 3073;572901761332487 -51 3074;-33456160875511 -51 3076;-24037310526305 -50 \
    3075;-23347173811707 -51 3077;32546598952393 -51 3078;-2376391617929 -50 3080;17011972608609 -\
    51 3079;21443440679035 -50 3081;58755298927693 -51 3082;966051430037 -51 3084;-74265941286541 \
    -51 3083;-35393944883271 -50 3085;35488296450609 -50 3087"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (24 : Fin 265) 152 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (24 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (24 : Fin 265)) 81129638414606681695789005144064 true
    152 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-2262827617191 -50 3086;435271675\
    61667 -50 3088;106324389072817 -51 3089;167172915291837 -51 3090;2594687025599 -49 3092;-44745\
    764952789 -51 3091;-43750302956099 -50 3093;-10836550343395 -51 3094;21132809510715 -50 3096;6\
    261378372027 -51 3095;3970842429949 -50 3097;42958081783975 -51 3098;31645516295505 -51 3099;1\
    566712122057209408443 -77 3133;2627173366009697904825 -77 3132;-18554558684651262764421 -77 31\
    34;-7000336216851874203855 -77 3136;-85977069782982764337 -73 3135;1945999527466789537981 -75 \
    3138;2739267624803856132153 -77 3137;6872294089111473607507 -75 3139;-13296291545589 -51 3141;\
    33519361380023 -51 3140;-2634098354667 -51 3142;-4183148048785 -50 3143;44268835614541 -50 314\
    5;4171834731497 -48 3144;89865160840759 -51 3147;54722638130457 -51 3146;19799493705357 -48 31\
    48;-28629389762243 -51 3150;1202973809751 -48 3149;-124733145122363 -51 3151;-505160100003 -4\
    7 3153;-11018787965863 -50 3152;-22709197530609 -50 3154;20149539785859 -51 3156;-618822295305\
    9 -51 3155;35432664854367 -51 3157;1751211596729 -48 3159;3978607445331 -50 3158;-88477201873\
    1 -46 3160;-1655647258943 -50 3161;12540870362793 -50 3163;34229659571125 -51 3162;-1088989305\
    109 -46 3164;-2119771033243 -50 3166;8666478362803 -50 3165;-7304393849927 -51 3167"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (24 : Fin 265) 216 49 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (24 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (24 : Fin 265)) 81129638414606681695789005144064 true
    216 49 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "12540870362793 -50 27025925568725504;\
    34229659571125 -51 27025925566628352;-884772018731 -46 27025925499519488;1751211596729 -4\
    8 27025925367398912;3978607445331 -50 27025925365301760;-7304393849927 -51 270259252310840\
    32;-2119771033243 -50 27025925098963456;8666478362803 -50 27025925096866304;-108898930510\
    9 -46 27025925029757440;-1655647258943 -50 27025924962648576;-505160100003 -47 27025923421\
    241856;-11018787965863 -50 27025923419144704;-124733145122363 -51 27025923352035840;-28629\
    389762243 -51 27025923219915264;1202973809751 -48 27025923217818112;35432664854367 -51 270\
    25923083600384;20149539785859 -51 27025922951479808;-6188222953059 -51 27025922949382656;-\
    22709197530609 -50 27025922882273792;44268835614541 -50 27025921273758208;4171834731497 -4\
    8 27025921271661056;155761851288189 -51 27025920936116736;38284434647585 -50 2702592080399\
    6160;5515124969405 -47 27025920801899008;-4183148048785 -50 27025920667681280;893461767179\
    4631665607 -77 27025918788632577;-7000336216851874203855 -77 27025918786535425;-8597706978\
    2982764337 -73 27025918778146817;9350710231924367560367 -77 27025918652317697;268322049540\
    6777018489 -76 27025918643929089;-3509708584243 -50 27025715182436864;8645011099081 -48 27\
    025715115328000;6261378372027 -51 27025715113230848;40579934195329 -51 27025715048219136;3\
    1645516295505 -51 27025715046121984;20573270319075 -51 27025714914001408;42958081783975 -5\
    1 27025714911904256;20978587778879 -51 27025714846892544;3970842429949 -50 270257148447953\
    92;-39755896281021 -51 27025714779783680;-43750302956099 -50 27025714777686528;92696403614\
    79 -50 27025714712674816;2594687025599 -49 27025714710577664;1125022796129 -48 27025714645\
    565952;-44745764952789 -51 27025714643468800;6116166333383 -51 27025714511348224;-10836550\
    343395 -51 27025714509251072;12569716776303 -48 27025712900735488;108300372421959 -51 2702\
    5712896544768;167172915291837 -51 27025712766521344;143270266803131 -51 27025712766517760;\
    106324389072817 -51 27025712764420608;98301735713095 -51 27025712762327040;-2262827617191 \
    -50 27025712758132736;26529029089073 -51 27025712695218176;43527167561667 -50 270257126910\
    23872;20309448621735 -49 27025712565191168;966051430037 -51 27025712563094016;120824598133\
    63 -49 27025712561000448;-35393944883271 -50 27025712556806144;21760315285407 -50 27025712\
    493891584;-74265941286541 -51 27025712489697280;28966633138881 -51 27025646462960128;17107\
    043731897 -51 27025646395851264;17011972608609 -51 27025646393754112;30810885003261 -50 27\
    025646328742400;58755298927693 -51 27025646326645248;22692573777197 -51 27025646194524672;\
    21443440679035 -50 27025646192427520;-6726441257371 -50 27025646060306944;-23347173811707 \
    -51 27025646058209792;-2254171491795 -49 27025645993198080;-33456160875511 -51 27025645991\
    100928;-51325048589973 -51 27025645926089216;-24037310526305 -50 27025645923992064;5615615\
    0224005 -51 27025645791871488;32546598952393 -51 27025645789774336;140674550050821 -49 270\
    25644181258241;-23407330022441 -48 27025644177063937;-26537871911107 -51 27025643845714432\
    \x3b67932522071049 -51 27025643845713928;123491401700347 -51 27025643843616776;65848714999\
    961 -51 27025643841523712;572901761332487 -51 27025643841519624;10819404483505 -46 2702564\
    3841519617;-31984852490551 -51 27025643837325320;295450871890959 -51 27025643833131009;194\
    805330127579 -51 27025643831033864;-61393403591393 -51 27025643774410753;-158382994694411 \
    -51 27025643763925000;14083629816359 -51 27025440237421056;57382513690415 -51 270254402353\
    23904;-881396698921 -47 27025440036094464;2621905000237 -48 27025440033997312;595624976525\
    01 -51 27025439966888448;-35687964885813 -50 27025439899779584;-17981972071881 -51 2702543\
    9767659008;12644154316147 -51 27025439765561856;7421874914113 -51 27025439631344128;-55706\
    980202183 -51 27025437888610816;-40595311323797 -51 27025437886513664;-27599865742563 -50 \
    27025437882322944;-548105349437 -47 27025437880225792;-6123790565223 -51 27025437813116928\
    \x3b8816374389175 -51 27025437746008064;28625470503531 -50 27025437613887488;3375431805140\
    3 -51 27025437611790336;-6425754281989 -51 27025358498824200;58239388771615 -51 2702535849\
    2532744;7527575032123 -51 27025358431715336;3436636435517 -51 27025358425423880;4433378678\
    455 -51 27025358291206152;-284749009613 -47 27025358156988424;1720669499911 -47 2702535802\
    9062152;10841550324403 -50 27025358022770696;-20468311121567 -51 27023655542198272;1386100\
    6282371 -48 27023655540101120;60351314487039 -51 27023655538003968;10403580267993 -48 2702\
    3655403786240;20446070075447 -51 27023655271665664;-3006867702411 -48 27023655269568512;-5\
    032511483663 -50 27023655202459648;3556059936529 -51 27023655135350784;-181178118500451179\
    37395 -77 27023650978824192;-859018050457292724235 -77 27023650976698368;60888988938874216\
    98421 -76 27023650974601216;-7069014488895862046563 -77 27023650968338432;8148421448993419\
    426929 -77 27023650966241280;7266825518832701946057 -77 27023650907492352;-962878214304599\
    0986921 -77 27023650899132416;1724626695644375782473 -76 27023646683824136;-11310965896901\
    04461805 -77 27023646681726977;7602937482282234837791 -77 27023646679629832;-1728272599310\
    035307369 -77 27023646673338369;3295515276673843810841 -75 27023646671241224;-179991052893\
    994429093 -73 27023646545412104;588156792167828667783 -77 27023646537023496;-1959954187738\
    5 -51 27023586822721536;-70206517171183 -51 27023586820624384;-53378441824161 -51 27023586\
    818527232;-12855105010621 -49 27023586552188928;-68190786705207 -51 27023586550091776;-902\
    07396904523 -51 27023586415874048;47575161649789 -51 27023578232786944;29328911168465 -50 \
    27023578230689792;42088182395323 -51 27023578228592640;48154429959483 -51 2702357796225433\
    6;94922509887293 -51 27023577960157184;7543987431905 -48 27023577825939456;9044873963661 -\
    50 27023243225337856;48061724861015 -51 27023243221143552;367734703921 -49 270232430911201\
    28;28416041846571 -49 27023243086925824;22408606499247 -49 27023243084828672;-213201588581\
    09 -51 27023243082731520;-45620276168135 -50 27023243019816960;-93861642782407 -51 2702324\
    3015622656;-17807795630701 -51 27023242952708096;-2562633478055 -47 27023242948513792;4266\
    1915834389 -51 27023242818490368;20045222387993 -50 27023242816393216;2239895285697 -51 27\
    023242814296064;-2440952378277 -49 27023234635403264;-17710004504159 -49 27023234631208960\
    \x3b12047833579147 -51 27023234564100096;-24189827790161 -51 27023234501185536;-3733631032\
    5733 -50 27023234496991232;168423384985 -48 27023234494894080;-6059101983581 -48 270232344\
    92796928;-43750096115781 -51 27023234429882368;-7074646132905 -51 27023234425688064;-97184\
    299088969 -51 27023234362773504;-8173858175317 -51 27023234358579200;1880498116657 -49 270\
    23234228555776;-1484372390709 -51 27023234224361472;116667701627331 -51 27023103773114880;\
    6107091658789 -50 27023103638897152;68303569852789 -51 27023103504679424;29007579490791 -5\
    1 27023103500485120;15788015954845 -50 27023103496290816;-6968001124809 -50 27023103437570\
    560;33843539944961 -51 27023103429181952;-2916567114087 -50 27023103370461696;922782556827\
    9 -49 27023103362073088;-29290034735305 -50 27023103303352832;13163259484593 -51 270231032\
    94964224;10114254620259 -50 27023103169135104;6720543326241 -48 27023103160746496;-2468701\
    75471355 -51 27023086593245248;-25165597680999 -49 27023086257701376;41938315082703 -50 27\
    023086257700928;-49899182524949 -49 27023086123483648;-291128537609615 -51 270230861234832\
    00;-14087145766501 -50 27023086119288896;-28496878298049 -49 27023086115094592;98069963201\
    29 -51 27023086112997440;-27665571985833 -50 27023086108803136;-174736433366951 -51 270230\
    85989265472;-73252176873529 -50 27023085974585408;13492567852382627352545 -76 270221435732\
    00896;1292561824279360427229 -77 27022143571103744;4301999055699119400317 -77 270221435039\
    94880;-2509481194837984207553 -77 27022143304765440;-1648557583239080461125 -75 2702214330\
    2668288;-297561810014079 -51 27022126120730624;-101915182699361 -51 27022126114439168;9310\
    2219466077 -51 22518131559760392;18863558943125 -50 22518131559760385;271451584146919 -52 \
    22518131557663744;104842549691695 -50 22518131557663296;28237196570921 -50 225181315576632\
    40;29402654630981 -51 22518131557663233;34668271829191 -50 22518131490554432;-353951105297\
    85 -50 22518131490554376;-77062512358533 -50 22518131490554369;22667610553143 -50 22518131\
    358433856;3727394876909 -50 22518131358433800;31761588900379 -51 22518131358433793;1182677\
    20318395 -51 22518131356336704;-21977520797231 -50 22518131356336648;-3922102951405 -46 22\
    518131356336641"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 24 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ)
    orbit (24 : Fin 265) 24 241 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (24 : Fin 265)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (24 : Fin 265) 24 64 177 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (24 : Fin
      265) 88 64 113 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (24 : Fin
      265) 152 64 49 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 24 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 24 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows024Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows025Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 25 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "476791552055087 -52 3168;16574422\
    155337 -45 3170;-227259954186894707447 -76 3172;56096680917405781765 -69 3171;3015564008516926\
    20637 -73 3173;-4798284956426559599581 -77 3174;-13593118069700231269273 -77 3176;-62080839984\
    1380711571 -75 3175;3171543652437952420485 -75 3177;-48149917569317 -51 3213;146502410310827 -\
    50 3214;-119639910932929 -51 3211;42127740068767 -49 3212;113629370543155 -51 3215;-1319229746\
    9921 -51 3216;-44586815893427 -50 3219;12918154967415 -51 3220;-5687927269059 -48 3217;-435695\
    3317319 -51 3218;-13794887399461 -51 3221;-8099741855429 -51 3223;9829125532427 -51 3222;46894\
    461957683 -51 3224;-18211593816249 -51 3225;-30393417645625 -50 3227;146815952879373 -51 3226;\
    6433137584123 -48 3228;-50642817699515 -51 3230;-37497015715859 -51 3229;-2619161073723 -47 32\
    31;-110488733790237 -51 3233;21367101621393 -50 3232;20094161378143 -49 3234;-169720655138425 \
    -51 3235;465571527111 -49 3237;-54606686067751 -51 3236;119495344143713 -51 3238;-15742451260\
    1 -43 3239;-99624424705967 -51 3241;-138953535138289 -51 3240;39465680724373 -50 3242;-1506888\
    2796313 -51 3243;24738661527223 -51 3180;-61892075768049 -51 3181;-11398959316441 -49 3178;211\
    286661644951 -51 3179;41168423536025 -50 3182;9017822435479 -48 3183;-16888786415273 -49 3186;\
    38098248626031 -50 3187;-164520150856529 -51 3184;56586577253565 -49 3185;146945072620963 -51 \
    3188;226113752920887 -51 3190;102727924694045 -51 3189;91787179578021 -51 3191;31893040372821 \
    -51 3192;-2661847376541 -50 3194;126457519166327 -51 3193;5793865540315 -47 3195;2899942689957\
    7 -50 3197;-8053662335713 -47 3196;13898429194915 -50 3198;-82564453940979 -50 3200"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (25 : Fin 265) 25 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (25 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (25 : Fin 265)) 81129638414606681695789005144064 true
    25 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-510009626773 -51 3199;591355\
    77265539 -50 3201;35421007382177 -49 3202;-72162312481199 -51 3204;-6426360848867 -50 3203\
    \x3b12048813746767 -50 3205;-71200602664365 -51 3206;-159815593671327 -51 3208;-3927832378\
    9341 -49 3207;-32396825757783 -51 3209;-384505769189 -49 3210;4190427712227539187201 -77 3\
    245;-7959763537258256715481 -76 3244;-13823243696061470339303 -77 3246;-664346868148546589\
    063 -76 3248;3524688497324587841553 -76 3247;-3231310948100316600281 -75 3250;-91526833378\
    73890668769 -76 3249;-3535415097319 -49 3252;14098799314673 -51 3251;11695317967897 -50 32\
    53;-9364620123641 -51 3254;-55762928521115 -51 3256;-10191812402519 -48 3255;4502664939208\
    9 -51 3258;10897193556051 -49 3257;-98848908904367 -51 3260;-112007237125923 -51 3259;-314\
    63244663913 -49 3261;-64597662435797 -50 3263;-33068497570863 -51 3262;3748150590615 -49 3\
    264;-5911923002441 -47 3266;-17943622751399 -51 3265;-51224516833299 -51 3268;-23903876283\
    277 -51 3267;59523289024697 -51 3269;-174974449775 -50 3270;-43127906369891 -50 3272;-9394\
    8047512439 -51 3271;2948298906577 -50 3273;-1710086220075 -50 3275;23992538142745 -51 3274\
    \x3b23121082120585 -49 3278;118784360662615 -51 3279;81913399600221 -51 3276;-635687473798\
    71 -51 3277;53660019909487 -48 3280;-102321718524717 -50 3281;-3637397289467 -50 3284;-570\
    97138378219 -50 3285;36749849505025 -50 3282;69926622991743 -51 3283;92346562841655 -50 32\
    86;-26916956361559 -50 3288;-57881564942699 -51 3287;-29212533036665 -49 3289;-12664848608\
    319 -47 3290;-7678514569309 -51 3292;-5287166638013 -51 3291;2032380170337 -51 3293;327683\
    3652841315928849 -77 3295;14108651361189351121 -76 3294;907487139432722804335 -77 3296"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (25 : Fin 265) 89 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (25 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (25 : Fin 265)) 81129638414606681695789005144064 true
    89 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "4723727147889521812363 -76 3298;1\
    9807377217433719248115 -77 3297;14470243728135210735009 -77 3299;3014080460514640302255 -77 33\
    00;5447887775789 -51 3302;-26427250964231 -51 3301;-21910277387139 -51 3303;41584653950253 -5\
    1 3304;-14743420837271 -49 3306;-126984983111315 -51 3305;27249517054749 -51 3307;134965832578\
    05 -49 3308;-35474111666317 -49 3342;-79510539891517 -50 3341;32939481400155 -51 3343;-1071846\
    83222879 -50 3345;8443949696437 -49 3344;-240384798435799 -51 3346;-164759458152899 -51 3347;2\
    0511273099437 -50 3349;3420412887095 -49 3348;-12219473736359 -50 3350;-55150537309737 -51 335\
    1;-47841990379615 -50 3353;-32150802942817 -51 3352;-78454398433497 -51 3354;-71763855378427 -\
    51 3355;-60151308978171 -50 3357;-22516567553061 -50 3356;149321893580563 -51 3358;-1786797480\
    74657 -51 3360;-6576422966973 -49 3359;-17626587826255 -50 3361;-105007640399811 -51 3362;-119\
    399533293937 -51 3363;397126039223 -49 3365;-47736377723033 -51 3364;3339038311973 -49 3366;50\
    81079265859 -51 3367;-113663277169583 -51 3369;-31412867956657 -50 3368;-32584504423059 -51 33\
    70;5228890896251 -51 3371;-3537720206721 -48 3372;-40614369439925 -50 3310;-44627933897519 -5\
    0 3309;26860025554217 -49 3311;-40319546659009 -49 3313;-81023865659667 -51 3312;-431553859753\
    403 -51 3314;-65887634118461 -49 3315;4344427718099 -50 3317;22380348584773 -49 3316;495114110\
    72667 -51 3318;-16141491771277 -50 3319;-61869103340955 -51 3321;-7963802198255 -49 3320;-4231\
    9874677911 -51 3322;-35914215098431 -51 3323;3274372498437 -49 3325;-55171672018431 -51 3324;9\
    0279403935497 -51 3326;-115733013018801 -50 3328;-72386183438895 -51 3327"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (25 : Fin 265) 153 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (25 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (25 : Fin 265)) 81129638414606681695789005144064 true
    153 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-17028627736489 -50 3329;-506\
    3175396309 -47 3330;-109423766084783 -51 3331;3651927875285 -51 3333;-24146880020707 -50 3\
    332;33799321246391 -50 3334;-8061416188101 -49 3335;-86355587906879 -51 3337;-100844772771\
    763 -51 3336;31143452404995 -51 3338;-5066761229091 -47 3339;-2978356209833 -47 3340;-5021\
    174590299503499025 -77 3374;3287074749467366573947 -76 3373;7551690586973761181861 -75 337\
    5;-8549805034479708115111 -77 3377;4742524018983327251027 -76 3376;3911462327280799650955 \
    -76 3379;1159817270417296324887 -74 3378;7590349693376995057995 -77 3380;-10984209911085 -\
    50 3382;20026467983223 -51 3381;11819704979673 -50 3383;-15189773823621 -51 3384;-13650671\
    851531 -48 3386;12375895954647 -51 3385;31859632137631 -51 3388;16238140423575 -51 3387;13\
    814351354227 -51 3389;69407158060161 -51 3391;122721952256291 -51 3390;201950633923835 -5\
    1 3392;-74522869145625 -50 3394;-87764941456695 -51 3393;32771555268565 -51 3395;836815302\
    60507 -51 3397;14048274097245 -51 3396;106947461489907 -51 3398;-2330515145257 -48 3400;20\
    527640262901 -50 3399;-13049894704223 -51 3401;-4048654130153 -50 3402;-26447710134001 -5\
    0 3404;-94257837152483 -51 3403;30977271992893 -51 3405;-2000879507729 -51 3407;1301866759\
    01 -47 3406;4870082707933 -48 3408"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (25 : Fin 265) 217 48 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (25 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (25 : Fin 265)) 81129638414606681695789005144064 true
    217 48 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-13049894704223 -51 16186605;-2330515\
    145257 -48 16186604;20527640262901 -50 16186603;-26447710134001 -50 16186600;-942578371524\
    83 -51 16186599;4870082707933 -48 16186503;-2000879507729 -51 16186440;130186675901 -47 16\
    186439;-4048654130153 -50 16186379;30977271992893 -51 16186375;-13650671851531 -48 1618468\
    4;12375895954647 -51 16184683;11819704979673 -50 16184651;201950633923835 -51 16184557;474\
    38738237991 -51 16184556;71374210119757 -50 16184555;-74522869145625 -50 16184552;-8776494\
    1456695 -51 16184551;13814351354227 -51 16184491;106947461489907 -51 16184455;318596321376\
    31 -51 16184396;16238140423575 -51 16184395;83681530260507 -51 16184392;14048274097245 -5\
    1 16184391;-15189773823621 -51 16184331;32771555268565 -51 16184327;755169058697376118186\
    1 -75 16183533;-5021174590299503499025 -77 16183532;3287074749467366573947 -76 16183531;-8\
    549805034479708115111 -77 16183528;4742524018983327251027 -76 16183527;7590349693376995057\
    995 -77 16183431;3911462327280799650955 -76 16183368;1159817270417296324887 -74 16183367;3\
    339038311973 -49 16178445;-47736377723033 -51 16178444;-31412867956657 -50 16178440;337993\
    21246391 -50 16178413;5240432032177 -51 16178412;-24146880020707 -50 16178411;-10000943253\
    8231 -50 16178408;-100844772771763 -51 16178407;-3537720206721 -48 16178312;-297835620983\
    3 -47 16178311;5228890896251 -51 16178248;-5066761229091 -47 16178247;5081079265859 -51 16\
    178188;-8061416188101 -49 16178187;-32584504423059 -51 16178184;31143452404995 -51 1617818\
    3;-32150802942817 -51 16176524;-157553084100185 -51 16176492;-7963802198255 -49 16176491;-\
    12219473736359 -50 16176301;-71763855378427 -51 16176300;3399298993559 -49 16176299;-15675\
    741778871 -50 16176269;149321893580563 -51 16176268;-6975860157509 -47 16176267;-119399533\
    293937 -51 16176264;-6576422966973 -49 16176260;27060018096311 -50 16176205;739062843875 -\
    47 16176204;-3985076178625 -50 16176203;-107215703242297 -50 16176200;-5063175396309 -47 1\
    6176199;-410145774112259 -51 16176196;-72386183438895 -51 16176194;-55150537309737 -51 161\
    76140;-16141491771277 -50 16176139;-17626587826255 -50 16176132;-17028627736489 -50 161761\
    30;-79510539891517 -50 16175245;32939481400155 -51 16175242;-164759458152899 -51 16175240;\
    8443949696437 -49 16175236;-111562592772559 -50 16175178;-396495232692775 -51 16175176;-52\
    0809727548441 -51 16175175;-187823776540897 -50 16175172;-81023865659667 -51 16175170;-431\
    27906369891 -50 15709548;-93948047512439 -51 15709547;-1710086220075 -50 15709420;23992538\
    142745 -51 15709419;2948298906577 -50 15709387;59523289024697 -51 15709355;-1304989470422\
    3 -51 15709261;-69868637995355 -51 15709260;17151404242525 -51 15709259;4870082707933 -48 \
    15709257;-2000879507729 -51 15709256;130186675901 -47 15709255;-4048654130153 -50 15709254\
    \x3b-26447710134001 -50 15709251;-94257837152483 -51 15709250;-174974449775 -50 15709195;3\
    0977271992893 -51 15709186;-5911923002441 -47 15708396;-17943622751399 -51 15708395;-64597\
    662435797 -50 15708392;-33068497570863 -51 15708391;3748150590615 -49 15708359;-3146324466\
    3913 -49 15708327;37453761313573 -51 15708233;-44478848294453 -50 15708232;-7574262871912\
    5 -51 15708231;-15189773823621 -51 15708230;-13650671851531 -48 15708227;12375895954647 -5\
    1 15708226;-55762928521115 -51 15644012;-10191812402519 -48 15644011;45026649392089 -51 15\
    643884;10897193556051 -49 15643883;11695317967897 -50 15643819;201950633923835 -51 1564372\
    5;55265497670885 -51 15643724;34205187892741 -49 15643723;106947461489907 -51 15643721;836\
    81530260507 -51 15643720;14048274097245 -51 15643719;-74522869145625 -50 15643715;-8776494\
    1456695 -51 15643714;-9364620123641 -51 15643659;32771555268565 -51 15643650;-323131094810\
    0316600281 -75 15642860;-9152683337873890668769 -76 15642859;-664346868148546589063 -76 15\
    642856;3524688497324587841553 -76 15642855;-13823243696061470339303 -77 15642791;377971120\
    41272039785439 -77 15642697;3496088888244817495043 -76 15642696;-16709853060852420993 -75 \
    15642695;-8549805034479708115111 -77 15642691;4742524018983327251027 -76 15642690;13496583\
    257805 -49 8120459;5447887775789 -51 8120458;-26427250964231 -51 8120457;-14743420837271 -\
    49 8120453;-126984983111315 -51 8120452;-21910277387139 -51 8120425;41584653950253 -51 812\
    0361;27249517054749 -51 8120356;2032380170337 -51 8055084;-7678514569309 -51 8055082;-5287\
    166638013 -51 8055081;3014080460514640302255 -77 8054923;-335899074682279589103 -77 805492\
    2;-1928074383562188140847 -76 8054921;907487139432722804335 -77 8054919;472372714788952181\
    2363 -76 8054917;19807377217433719248115 -77 8054916;-29212533036665 -49 8054889;-12664848\
    608319 -47 8054825;14470243728135210735009 -77 8054820;92346562841655 -50 8052875;11878436\
    0662615 -51 8052874;-63568747379871 -51 8052873;-57097138378219 -50 8052869;6992662299174\
    3 -51 8052868;-102321718524717 -50 8052841;-15068882796313 -51 7330091;-138953535138289 -5\
    1 7330089;-384505769189 -49 7330027;-129720009188647 -50 7330025;-39278323789341 -49 73300\
    23;39465680724373 -50 7329993;-32396825757783 -51 7329991;119495344143713 -51 7329961;1204\
    8813746767 -50 7329959;-3537720206721 -48 7329932;5228890896251 -51 7329931;-159911037173\
    1 -45 7329929;3339038311973 -49 7329928;-70573808324307 -51 7329927;5081079265859 -51 7329\
    926;-31412867956657 -50 7329924;-2978356209833 -47 7329868;-5066761229091 -47 7329867;5514\
    213983729 -51 7329865;33799321246391 -50 7329864;-15286620434787 -49 7329863;-806141618810\
    1 -49 7329862;-100009432538231 -50 7329860;-100844772771763 -51 7329858;-157424512601 -43 \
    7329833;-71200602664365 -51 7329831;-32584504423059 -51 7329828;31143452404995 -51 7329826\
    \x3b-169720655138425 -51 7328043;21367101621393 -50 7328041;35421007382177 -49 7327979;-27\
    5617641672195 -51 7327977;-510009626773 -51 7327975;20094161378143 -49 7327945;59135577265\
    539 -50 7327943;-2619161073723 -47 7327913;13898429194915 -50 7327911;-71763855378427 -51 \
    7327884;-78454398433497 -51 7327883;-23815364167479 -51 7327881;-12219473736359 -50 732788\
    0;24755349999507 -49 7327879;-55150537309737 -51 7327878;-32150802942817 -51 7327876;-3591\
    4215098431 -51 7327820;-42319874677911 -51 7327819;-41953962263317 -51 7327817;49511411072\
    667 -51 7327816;-9834300758079 -49 7327815;-16141491771277 -50 7327814;-157553084100185 -5\
    1 7327812;-7963802198255 -49 7327810;-1710086220075 -50 7321676;23992538142745 -51 7321675\
    \x3b59523289024697 -51 7321673;-51224516833299 -51 7321672;-23903876283277 -51 7321671;-43\
    127906369891 -50 7321667;-93948047512439 -51 7321666;-174974449775 -50 7321639;29482989065\
    77 -50 7321634;6433137584123 -48 7264555;146815952879373 -51 7264553;5793865540315 -47 726\
    4491;-16527632511083 -49 7264489;126457519166327 -51 7264487;46894461957683 -51 7264425;91\
    787179578021 -51 7264423;-119399533293937 -51 7264396;-105007640399811 -51 7264395;-352040\
    09573695 -51 7264393;149321893580563 -51 7264392;105811134964545 -51 7264391;-657642296697\
    3 -49 7264388;-109423766084783 -51 7264332;-5063175396309 -47 7264331;4997748138319 -51 72\
    64329;90279403935497 -51 7264328;23778126337807 -50 7264327;-410145774112259 -51 7264324;-\
    72386183438895 -51 7264322;-18211593816249 -51 7264297;31893040372821 -51 7264295;-1762658\
    7826255 -50 7264292;-17028627736489 -50 7264290;-13794887399461 -51 7262507;-435695331731\
    9 -51 7262505;146945072620963 -51 7262443;89114652219477 -51 7262441;56586577253565 -49 72\
    62439;-13192297469921 -51 7262377;9017822435479 -48 7262375;-164759458152899 -51 7262348;-\
    240384798435799 -51 7262347;4744940246017 -50 7262345;32939481400155 -51 7262344;-20378852\
    2433317 -51 7262343;8443949696437 -49 7262340;-65887634118461 -49 7262284;-43155385975340\
    3 -51 7262283;52944020435451 -49 7262281;26860025554217 -49 7262280;122030793849913 -51 72\
    62279;-187823776540897 -50 7262276;-81023865659667 -51 7262274;45026649392089 -51 7256300;\
    10897193556051 -49 7256299;-55762928521115 -51 7256296;-10191812402519 -48 7256295;1169531\
    7967897 -50 7256231;-5911923002441 -47 7256140;-17943622751399 -51 7256139;-3146324466391\
    3 -49 7256137;-112990569293643 -51 7256136;-48954218905625 -50 7256135;-64597662435797 -5\
    0 7256131;-33068497570863 -51 7256130;-9364620123641 -51 7256103;3748150590615 -49 7256098\
    \x3b-3231310948100316600281 -75 7254092;-9152683337873890668769 -76 7254091;-1382324369606\
    1470339303 -77 7254089;4190427712227539187201 -77 7254088;-7959763537258256715481 -76 7254\
    087;-664346868148546589063 -76 7254083;3524688497324587841553 -76 7254082;-135931180697002\
    31269273 -77 3139849;-620808399841380711571 -75 3139848;3171543652437952420485 -75 3139784\
    \x3b301556400851692620637 -73 3139752;13496583257805 -49 3139691;-44459174270551460599 -7\
    6 3139689;49168935640638410501 -69 3139688;-21910277387139 -51 3139687;41584653950253 -51 \
    3139686;-14743420837271 -49 3139684;-126984983111315 -51 3139683;-4798284956426559599581 -\
    77 3139624;27249517054749 -51 3139619;476791552055087 -52 3137800;16574422155337 -45 31377\
    36;2032380170337 -51 3137643;-26916956361559 -50 3137641;-57881564942699 -51 3137640;-7987\
    1927469941 -49 3137638;-7678514569309 -51 3137636;-5287166638013 -51 3137635;-150688827963\
    13 -51 3127403;119495344143713 -51 3127401;-54606686067751 -51 3127400;-138953535138289 -5\
    1 3127395;-384505769189 -49 3127339;12048813746767 -50 3127337;-110600701598611 -51 312733\
    6;-71200602664365 -51 3127335;-6426360848867 -50 3127334;-45127164232137 -49 3127331;-3239\
    6825757783 -51 3127330;-39278323789341 -49 3127329;3014080460514640302255 -77 3010667;3276\
    833652841315928849 -77 3010665;14108651361189351121 -76 3010664;907487139432722804335 -77 \
    3010662;4723727147889521812363 -76 3010660;19807377217433719248115 -77 3010659;14470243728\
    135210735009 -77 3010627;92346562841655 -50 3006571;118784360662615 -51 3006569;-635687473\
    79871 -51 3006568;-102321718524717 -50 3006566;-57097138378219 -50 3006564;69926622991743 \
    -51 3006563;6433137584123 -48 2996491;146815952879373 -51 2996488;5793865540315 -47 299642\
    7;-16527632511083 -49 2996424;126457519166327 -51 2996422;46894461957683 -51 2996392;91787\
    179578021 -51 2996390;-169720655138425 -51 2996331;-2619161073723 -47 2996329;-34584862729\
    29 -48 2996328;43867733805343 -49 2996326;21367101621393 -50 2996323;-18211593816249 -51 2\
    996296;31893040372821 -51 2996294;20094161378143 -49 2996291;35421007382177 -49 2996267;13\
    898429194915 -50 2996265;49899111943725 -51 2996264;-26130672677363 -51 2996262;-275617641\
    672195 -51 2996259;59135577265539 -50 2996258;-510009626773 -51 2996257;-13794887399461 -5\
    1 2992235;-13192297469921 -51 2992233;42127740068767 -49 2992232;-4356953317319 -51 299222\
    7;146945072620963 -51 2992171;9017822435479 -48 2992169;231112744853605 -51 2992168;211286\
    661644951 -51 2992166;89114652219477 -51 2992163;56586577253565 -49 2992161;30155640085169\
    2620637 -73 1030185;-5252804864800349014475 -77 1030183;56096680917405781765 -69 1030182;-\
    906943459948421587333 -77 1030178;-620808399841380711571 -75 1030177;16574422155337 -45 51\
    4084;476791552055087 -52 514081;41168423536025 -50 27022126126989824;113629370543155 -51 2\
    7022126126989376;53660019909487 -48 27022126126989320;-11705628021047 -50 2702212612489222\
    4;23121082120585 -49 27022126124892161;-11398959316441 -49 27022126122795520;-119639910932\
    929 -51 27022126122795072;81913399600221 -51 27022126122795009;-78364388723973 -50 2702212\
    6116503616;-3637397289467 -50 27022126116503560;-164520150856529 -51 27022126114406912;-56\
    87927269059 -48 27022126114406464;36749849505025 -50 27022126114406408"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 25 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ)
    orbit (25 : Fin 265) 25 240 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (25 : Fin 265)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (25 : Fin 265) 25 64 176 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (25 : Fin
      265) 89 64 112 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (25 : Fin
      265) 153 64 48 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 25 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 25 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows025Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows026Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 26 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "1366604621284105 -50 3409;1571814\
    6859660439119889 -77 3410;30757768403932670129193 -77 3410;-4841073985720867286929 -77 3411;-3\
    763587983954839427971 -75 3412;-74134697532331426772177 -77 3413;-1843063323140890207131 -75 3\
    413;34086208681321186678547 -76 3414;-672022276174009 -51 3415;868128623175839 -51 3416;-38123\
    4804382127 -51 3417;453530978848783 -51 3418;55710292393721 -51 3419;60116967229507 -51 3420;-\
    619244847714489 -51 3421;70021971206879 -51 3422;-59336934516273 -49 3423;24867964046541 -50 3\
    424;-1113053752384631 -51 3425;110322501387699 -51 3426;9516701716979 -48 3427;30144973192000\
    9 -51 3428;20640445363265 -49 3429;-118351220396335 -51 3430;182605653566699 -50 3431;17805514\
    21811 -47 3432;24151016530479 -50 3433;-285267001020089 -51 3434;-53800808407213 -51 3435;-488\
    057068022611 -51 3436;98818992192119 -50 3437;410335062667531 -51 3438;-585335384520267 -51 34\
    39;-95321789785083 -51 3440;40930685417273 -51 3441;182737554294387 -50 3442;-147919873376053 \
    -51 3443;-444952461370891 -51 3444;-345085522277755 -51 3445;516270316867261 -51 3446;-5802325\
    2139889 -50 3447;31802885615567 -48 3417;-220160077896627 -50 3418;-20086435555527 -49 3415;16\
    2393089791761 -49 3416;157945654084951 -50 3419;695779458980639 -51 3420;4837118715397 -49 342\
    3;36367760177065 -48 3424;-685271937448413 -51 3421;460276527264657 -51 3422;71276906098027 -4\
    8 3425;622518324771637 -51 3427;285201542103027 -51 3426;550417270553723 -51 3428;-97366415014\
    757 -50 3429;2361722119169 -47 3431;167394634987675 -50 3430;250598108936483 -51 3432;32198498\
    236951 -48 3434;-297929769928107 -50 3433;7098945237171 -49 3435;-290017659894631 -50 3437;804\
    60403005121 -51 3436"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (26 : Fin 265) 26 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (26 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (26 : Fin 265)) 81129638414606681695789005144064 true
    26 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "347050862678195 -51 3438;2747\
    5963157303 -47 3439;-222173536109933 -51 3441;-15728054488673 -49 3440;180016380985387 -5\
    1 3442;-39638114330785 -49 3443;-165594211743757 -49 3445;-562131386882127 -51 3444;-58259\
    185431769 -50 3446;-128889157038123 -51 3447;-8060033325933384805541 -76 3448;-66983636868\
    676021800835 -77 3448;-21637696327623984244669 -76 3449;-6629702909024027191159 -77 3450;3\
    2881515566575973254851 -77 3450;-110712716961190843040413 -77 3451;-1371900929574605863462\
    9 -74 3451;-14700323395321 -51 3452;946548663201 -45 3452;46508327925311 -50 3453;12926310\
    979073 -49 3454;-73031942140479 -49 3455;-56579890530693 -49 3455;1634730076887 -49 3456;1\
    17369715354791 -51 3456;-181295377481245 -50 3457;-332884718946961 -50 3457;-1485256060639\
    51 -50 3458;-85442284279619 -49 3459;-72491490297929 -50 3459;10837907327303 -48 3460;-135\
    621361609801 -49 3461;-61371235355113 -51 3461;-180252741495945 -51 3462;-1766653542441 -4\
    8 3462;14806811029285 -47 3463;-85414317127379 -51 3464;-128627335089671 -49 3465;-1246726\
    25641799 -50 3465;-19036684970567 -50 3466;-60147560638999 -51 3467;127850050296699 -51 34\
    67;407107152785397 -51 3468;68992754503305 -48 3469;362994974297077 -51 3468;-477289042177\
    63 -49 3469;1940979712083371 -51 3470;-267865156192597 -50 3471;-22757877150791 -48 3472;-\
    100438283679131 -49 3473;181735920360821 -49 3472;72358441893019 -50 3473;440577911880919 \
    -50 3474;-297649750093571 -51 3475;-151437751266811 -50 3475;-43231854637827 -47 3476;-111\
    1387219061409 -51 3477;206616573964755 -51 3478;-62475681005145 -50 3478;-11594504424467 -\
    51 3479;-1601297511104602206031 -77 3480;29060579208112156496143 -77 3480;1467303756548770\
    3664947 -75 3481;4287646599893186379407 -73 3482"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (26 : Fin 265) 90 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (26 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (26 : Fin 265)) 81129638414606681695789005144064 true
    90 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "47887976267153092157629 -77 3482;\
    40321415877297719027513 -77 3483;-46972228850830597886651 -76 3484;74373505124979 -51 3485;-32\
    782063498953 -49 3485;-88253636452967 -50 3486;67363374469965 -51 3487;-248141425629879 -51 34\
    88;-119000218724651 -50 3488;-179750440894079 -51 3489;-24686790163263 -49 3490;-4873426890202\
    67 -51 3491;-421234483759805 -51 3492;-388928280096655 -51 3493;-338092514035807 -50 3494;-615\
    7565543597 -50 3495;-935159052348379 -51 3496;-1288042565172951 -51 3497;33432877828495 -49 34\
    98;-12686529337033 -49 3499;-9688356694781 -50 3500;-273226321335475 -51 3501;-21627195929355\
    3 -51 3502;-80677772402805 -49 3503;-184062253779741 -51 3504;-5770325009817 -46 3505;-5473420\
    64477113 -51 3506;-210923155848745 -50 3507;663903975847359 -51 3508;-28154229699133 -46 3509;\
    7804193506173 -50 3510;-169621740246113 -51 3511;-277297790127229 -50 3512;-380117118345183 -5\
    1 3513;5895582759117 -51 3514;-54134455088883 -49 3515;21060310858365 -48 3516;42645526785305 \
    -51 3517;-486127026519323 -51 3518;-199938191428955 -51 3519;-315144839645683 -51 3520;-275501\
    92971991 -50 3521;-8312440180217 -47 3522;30615436971687 -51 3492;-261130519807675 -51 3491;-8\
    4552776071207 -49 3493;-406243662886521 -51 3495;246822177079323 -51 3494;-1450832604793673 -5\
    1 3496;-1658903908527163 -51 3497;56616865361039 -50 3499;338725584985517 -51 3498;30340467536\
    397 -49 3500;-48655936518451 -49 3501;-233618601104191 -51 3503;-50308678610795 -50 3502;-1726\
    13996374995 -51 3504;-119725314319833 -51 3505;-145310837558803 -51 3507;-58975576046975 -48 3\
    506;22476493416361 -51 3508;-88191897505439 -48 3510;-257749079949199 -50 3509;-9165307480570\
    1 -49 3511"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (26 : Fin 265) 154 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (26 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (26 : Fin 265)) 81129638414606681695789005144064 true
    154 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-12291070761417 -46 3512;-6542448\
    73175729 -51 3513;-20073346773455 -50 3515;-33586339750563 -51 3514;198562592505791 -51 3516;-\
    79329376358641 -50 3517;-415401490831645 -51 3519;-634879410412423 -51 3518;17580543553625 -5\
    0 3520;-332816401891603 -51 3521;-200957457897081 -51 3522;-2225297286178790699 -75 3523;73032\
    93285872716529421 -77 3523;69613672853347703448953 -76 3524;-42528671083537899494981 -77 3525;\
    39027409427172773032999 -77 3525;6000416051968474169415 -76 3526;25700878370356172641291 -77 3\
    526;91266638664696041217103 -77 3527;43397784778417 -51 3528;41075365926731 -49 3528;177636030\
    44549 -49 3529;18909974782867 -51 3530;-60534669268133 -49 3531;114304454081837 -51 3531;59835\
    972841947 -50 3532;114485627340887 -50 3532;41100714738207 -49 3533;78235254268541 -49 3534;30\
    139081476851 -48 3534;489264543984257 -51 3535;-321744626847819 -51 3536;-95171248316707 -49 3\
    536;50011657804565 -51 3537;205334906269347 -51 3538;-4484344986389 -49 3538;3491014067859 -4\
    5 3539;-110588930314581 -51 3540;494894133171 -44 3540;12548632547369 -49 3541;-2814049361864\
    5 -50 3542;-143104957458809 -51 3543;-169935189019181 -50 3543;-37432299148527 -51 3544;-18615\
    43693689 -50 3545;1165592644963 -46 3545;211571497015521 -51 3546"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (26 : Fin 265) 218 47 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (26 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (26 : Fin 265)) 81129638414606681695789005144064 true
    218 47 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "211571497015521 -51 3546;1678\
    7938625719 -50 3545;-37432299148527 -51 3544;-482975335497171 -51 3543;-28140493618645 -50 354\
    2;12548632547369 -49 3541;-47242481268693 -51 3540;3491014067859 -45 3539;187397526323791 -51 \
    3538;50011657804565 -51 3537;-702429620114647 -51 3536;489264543984257 -51 3535;13851341722224\
    3 -49 3534;41100714738207 -49 3533;87160800091417 -49 3532;-127834222990695 -51 3531;189099747\
    82867 -51 3530;17763603044549 -49 3529;207699248485341 -51 3528;91266638664696041217103 -77 35\
    27;37701710474293120980121 -77 3526;-1750630828182563230991 -76 3525;69613672853347703448953 -\
    76 3524;7294392096728001366625 -77 3523;-333956500780553 -51 3522;-387916787835585 -51 3521;-2\
    79983752538433 -51 3520;-76917460282575 -48 3519;-560503218465873 -50 3518;-116013225931977 -5\
    1 3517;367045079372711 -51 3516;-128342256951221 -50 3515;-13845378495723 -50 3514;-6464762447\
    0057 -47 3513;-473954922309901 -50 3512;-536234039468917 -51 3511;-344963396515583 -50 3510;-7\
    08216755135327 -50 3509;85797558657965 -48 3508;-567157149256293 -51 3507;-1019146672852913 -5\
    1 3506;-304375714633977 -51 3505;-22292265634671 -47 3504;-556329690715411 -51 3503;-316889316\
    515143 -51 3502;-467850067409279 -51 3501;50992578378013 -50 3500;31243806686973 -50 3499;4724\
    57096299497 -51 3498;-1473473236850057 -50 3497;-596497914285513 -49 3496;-418558793973715 -5\
    1 3495;-429362850992291 -51 3494;-727139384381483 -51 3493;-195309523394059 -50 3492;-37423660\
    4413971 -50 3491;-24686790163263 -49 3490;-179750440894079 -51 3489;-486141863079181 -51 3488;\
    67363374469965 -51 3487;-88253636452967 -50 3486;-56754748870833 -51 3485;-4697222885083059788\
    6651 -76 3484;40321415877297719027513 -77 3483;116490321865444074228141 -77 3482;1467303756548\
    7703664947 -75 3481;429051276515743035783 -71 3480;-11594504424467 -51 3479;81665211954465 -5\
    1 3478;-1111387219061409 -51 3477;-43231854637827 -47 3476;-600525252627193 -51 3475;440577911\
    880919 -50 3474;-128518125465243 -50 3473;136220166059239 -49 3472;-267865156192597 -50 3471;1\
    940979712083371 -51 3470;90256604788847 -49 3469;385051063541237 -50 3468;16925622414425 -49 3\
    467;-19036684970567 -50 3466;-381927295821141 -50 3465;-85414317127379 -51 3464;1480681102928\
    5 -47 3463;-194385969835473 -51 3462;-603856681794317 -51 3461;10837907327303 -48 3460;-243376\
    058857167 -50 3459;-148525606063951 -50 3458;-257090048214103 -49 3457;123908635662339 -51 345\
    6;-32402958167793 -47 3455;12926310979073 -49 3454;46508327925311 -50 3453;45878791049543 -51 \
    3452;-220464791327159312117445 -77 3451;6562953164387986515923 -75 3450;-216376963276239842446\
    69 -76 3449;-83103703520542791411917 -77 3448;-244935661317901 -51 3447;399751946003723 -51 34\
    46;-1007462369252783 -51 3445;-503541924126509 -50 3444;-306472330699193 -51 3443;545491489574\
    161 -51 3442;-45310712673165 -49 3441;-158234007739775 -51 3440;-145719974003419 -51 3439;3786\
    92962672863 -50 3438;-11949916731407 -46 3437;-203798332508745 -50 3436;-25405027458529 -51 34\
    35;-27679015124481 -51 3434;-68444688349407 -48 3433;279086931685459 -51 3432;201499430520051 \
    -50 3431;216438049579015 -51 3430;-56085524288227 -50 3429;212966750618433 -49 3428;6986519385\
    07469 -51 3427;197762021745363 -50 3426;-542838503600415 -51 3425;170339004754801 -50 3424;-13\
    624953950219 -47 3423;33143656154471 -47 3422;-652258392581451 -50 3421;377948213105073 -50 34\
    20;371601600563623 -51 3419;13210823055529 -51 3418;-126811719457591 -51 3417;151770098234288\
    3 -51 3416;-752368018396117 -51 3415;34086208681321186678547 -76 3414;-8150695082489498760070\
    1 -77 3413;-3763587983954839427971 -75 3412;-4841073985720867286929 -77 3411;23237957631796554\
    624541 -76 3410;1366604621284105 -50 3409"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "12548632547369 -49 16186701;-47242481\
    268693 -51 16186605;-482975335497171 -51 16186602;211571497015521 -51 16186506;16787938625\
    719 -50 16186442;-28140493618645 -50 16186381;-37432299148527 -51 16186378;-12783422299069\
    5 -51 16184685;560318956162453 -51 16184653;138513417222243 -49 16184651;207699248485341 -\
    51 16184557;-702429620114647 -51 16184554;41100714738207 -49 16184493;3491014067859 -45 16\
    184458;87160800091417 -49 16184397;187397526323791 -51 16184394;18909974782867 -51 1618433\
    3;50011657804565 -51 16184330;69613672853347703448953 -76 16183629;7294392096728001366625 \
    -77 16183533;-1750630828182563230991 -76 16183530;91266638664696041217103 -77 16183434;377\
    01710474293120980121 -77 16183370;367045079372711 -51 16178509;-128342256951221 -50 161784\
    45;-76917460282575 -48 16178442;-13845378495723 -50 16178413;-560503218465873 -50 16178410\
    \x3b-333956500780553 -51 16178314;-387916787835585 -51 16178250;-116013225931977 -51 16178\
    189;-279983752538433 -51 16178186;-556329690715411 -51 16176525;-316889316515143 -51 16176\
    492;-435766431945135 -50 16176301;394182813009873 -50 16176300;-1019146672852913 -51 16176\
    299;31243806686973 -50 16176268;-64647624470057 -47 16176266;-344963396515583 -50 16176261\
    \x3b-22292265634671 -47 16176205;472457096299497 -51 16176204;-473954922309901 -50 1617620\
    2;-708216755135327 -50 16176197;-467850067409279 -51 16176140;-536234039468917 -51 1617613\
    3;-417195690061029 -48 16175242;-727139384381483 -51 16175240;-418558793973715 -51 1617523\
    7;-596497914285513 -49 16175178;-374236604413971 -50 16175176;-429362850992291 -51 1617517\
    2;-381927295821141 -50 15709549;16925622414425 -49 15709421;-19036684970567 -50 15709389;7\
    1775876664509 -49 15709357;-47242481268693 -51 15709355;211571497015521 -51 15709353;16787\
    938625719 -50 15709351;-28140493618645 -50 15709350;-194385969835473 -51 15709261;-4829753\
    35497171 -51 15709253;-85414317127379 -51 15709197;-37432299148527 -51 15709189;-603856681\
    794317 -51 15708397;-243376058857167 -50 15708393;10837907327303 -48 15708361;-30796970498\
    439 -50 15708329;556342448851009 -51 15708327;18909974782867 -51 15708326;-25709004821410\
    3 -49 15708233;-127834222990695 -51 15708229;-32402958167793 -47 15644013;123908635662339 \
    -51 15643885;582281199834879 -51 15643821;138513417222243 -49 15643819;3491014067859 -45 1\
    5643817;187397526323791 -51 15643815;45878791049543 -51 15643725;-702429620114647 -51 1564\
    3717;12926310979073 -49 15643661;50011657804565 -51 15643653;-220464791327159312117445 -7\
    7 15642861;6562953164387986515923 -75 15642857;187218591716143479625671 -77 15642793;22498\
    051285510561173373 -76 15642791;-83103703520542791411917 -77 15642697;-1750630828182563230\
    991 -76 15642693;-24686790163263 -49 8120427;-56754748870833 -51 8120425;-88253636452967 -\
    50 8120423;-486141863079181 -51 8120420;67363374469965 -51 8120359;-179750440894079 -51 81\
    20355;-11594504424467 -51 8055020;81665211954465 -51 8055017;-600525252627193 -51 8054919;\
    -46972228850830597886651 -76 8054891;429051276515743035783 -71 8054889;3068074952056898070\
    835 -75 8054887;116490321865444074228141 -77 8054884;-1111387219061409 -51 8054823;4032141\
    5877297719027513 -77 8054819;440577911880919 -50 8052843;90256604788847 -49 8052841;-26786\
    5156192597 -50 8052839;-128518125465243 -50 8052836;-244935661317901 -51 7330059;-10074623\
    69252783 -51 7330057;-503541924126509 -50 7330024;399751946003723 -51 7329992;-33395650078\
    0553 -51 7329964;-387916787835585 -51 7329963;-128342256951221 -50 7329961;11406707111835\
    9 -48 7329960;-13845378495723 -50 7329959;-116013225931977 -51 7329958;-45310712673165 -4\
    9 7329928;-76917460282575 -48 7329925;-158234007739775 -51 7329864;-560503218465873 -50 73\
    29861;-306472330699193 -51 7329832;-279983752538433 -51 7329829;-145719974003419 -51 73280\
    11;-11949916731407 -46 7328009;-203798332508745 -50 7327976;378692962672863 -50 7327944;-3\
    04375714633977 -51 7327916;-22292265634671 -47 7327915;31243806686973 -50 7327913;76580129\
    297497 -51 7327912;472457096299497 -51 7327911;-467850067409279 -51 7327910;-2767901512448\
    1 -51 7327880;-556329690715411 -51 7327877;-68444688349407 -48 7327816;-316889316515143 -5\
    1 7327813;16925622414425 -49 7321771;14806811029285 -47 7321769;-194385969835473 -51 73216\
    73;-381927295821141 -50 7321669;-85414317127379 -51 7321641;-19036684970567 -50 7321637;27\
    9086931685459 -51 7264523;201499430520051 -50 7264521;216438049579015 -51 7264488;-6464762\
    4470057 -47 7264428;-473954922309901 -50 7264427;-567157149256293 -51 7264425;384561867934\
    363 -49 7264424;-1019146672852913 -51 7264423;698651938507469 -51 7264392;-34496339651558\
    3 -50 7264389;197762021745363 -50 7264328;-708216755135327 -50 7264325;-56085524288227 -5\
    0 7264296;-536234039468917 -51 7264293;-542838503600415 -51 7262475;170339004754801 -50 72\
    62473;33143656154471 -47 7262440;-1473473236850057 -50 7262380;-596497914285513 -49 726237\
    9;-195309523394059 -50 7262377;28757041828663 -51 7262376;-374236604413971 -50 7262375;132\
    10823055529 -51 7262344;-418558793973715 -51 7262341;1517700982342883 -51 7262280;-4293628\
    50992291 -51 7262277;123908635662339 -51 7256363;-32402958167793 -47 7256297;-603856681794\
    317 -51 7256235;-6376079883665 -46 7256233;-257090048214103 -49 7256231;45878791049543 -5\
    1 7256137;-243376058857167 -50 7256133;12926310979073 -49 7256105;10837907327303 -48 72561\
    01;-220464791327159312117445 -77 7254187;-21637696327623984244669 -76 7254185;-83103703520\
    542791411917 -77 7254089;6562953164387986515923 -75 7254085;-81506950824894987600701 -77 3\
    139816;34086208681321186678547 -76 3139783;-24686790163263 -49 3139755;-56754748870833 -5\
    1 3139752;-16686276558176076885905 -77 3139751;67363374469965 -51 3139750;2323795763179655\
    4624541 -76 3139687;-486141863079181 -51 3139685;-3763587983954839427971 -75 3139623;-1797\
    50440894079 -51 3139621;1366604621284105 -50 3137735;-11594504424467 -51 3137707;-60052525\
    2627193 -51 3137704;-1803096893266641 -51 3137702;81665211954465 -51 3137637;-244935661317\
    901 -51 3127467;545491489574161 -51 3127465;-45310712673165 -49 3127401;-1007462369252783 \
    -51 3127397;-58088292304871 -48 3127337;-607331902249295 -51 3127333;-46972228850830597886\
    651 -76 3010731;429051276515743035783 -71 3010728;14673037565487703664947 -75 3010726;1164\
    90321865444074228141 -77 3010661;40321415877297719027513 -77 3010629;440577911880919 -50 3\
    006635;90256604788847 -49 3006632;-267865156192597 -50 3006630;-128518125465243 -50 300656\
    5;279086931685459 -51 2996523;201499430520051 -50 2996489;216438049579015 -51 2996425;-145\
    719974003419 -51 2996395;826461975015203 -51 2996393;-27679015124481 -51 2996392;-68444688\
    349407 -48 2996390;698651938507469 -51 2996329;-11949916731407 -46 2996325;-5608552428822\
    7 -50 2996297;378692962672863 -50 2996293;197762021745363 -50 2996265;-203798332508745 -5\
    0 2996261;-542838503600415 -51 2992299;377948213105073 -50 2992297;13210823055529 -51 2992\
    233;170339004754801 -50 2992229;1517700982342883 -51 2992169;33143656154471 -47 2992165;-4\
    841073985720867286929 -77 1030313;15710781663886875768599 -76 1030185;-1333453346225261424\
    3607 -77 1030181;1366604621284105 -50 514181;371601600563623 -51 27022126328315968;1940979\
    712083371 -51 27022126328315905;-752368018396117 -51 27022126126989824;-126811719457591 -5\
    1 27022126126989376;385051063541237 -50 27022126126989313;-652258392581451 -50 27022126120\
    698368;-13624953950219 -47 27022126120697920;136220166059239 -49 27022126120697864"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 26 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ)
    orbit (26 : Fin 265) 26 239 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (26 : Fin 265)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (26 : Fin 265) 26 64 175 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (26 : Fin
      265) 90 64 111 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (26 : Fin
      265) 154 64 47 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq]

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

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows026Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows027Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 27 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "85489560118952762019546428450\
    1 -103 3547;134009500248531800531083425 -102 3548;-517203361798018702283380120461 -103 354\
    9;-154275474249001996191394401025 -102 3550;18821527815561024097888051247 -102 3551;-13877\
    6160056364595649122907247 -101 3552;-1848871925748351744719377631723 -103 3553;-3868075339\
    155981013711 -76 3554;2724147529977854510527 -76 3555;10009363247502629955857 -77 3556;875\
    2982704961919453079 -77 3557;19994545589575456331 -77 3558;2236353387152684094761 -75 3559\
    \x3b-11294940811787086161 -67 3560;377234017189653361987 -73 3561;-4528953726634507202403 \
    -77 3562;1192701287930640773661 -73 3563;-4912846658136012714529 -77 3564;1361723863542229\
    625265 -76 3565;5636754334091016959805 -76 3566;2197417394853413364755 -77 3567;5687818150\
    364779810669 -77 3568;3506580892120669840575 -76 3569;-3133827016172571806471 -75 3570;174\
    4841133945813575653 -76 3571;1363942158582506242107 -76 3572;-320953061818119553007 -76 35\
    73;8123157956032649119 -70 3574;1177186520083321436513 -75 3575;-197371798405579054839 -7\
    7 3576;439535568060595513605 -75 3577;7449768383383815468473 -77 3578;11763809652665382252\
    33 -77 3579;494220998142391213345 -74 3580;2800154595407876296133 -77 3581;-22317826382228\
    07318413 -76 3582;146405714537554567665 -77 3583;-1531576212643254057763 -77 3584;-1057613\
    7974006355739161 -77 3585;-2312146087729398460475 -77 3586;233889401944893096047 -75 3587;\
    3689544831250347468959 -76 3588;-362573250815823961451 -76 3589;4989767776247282814961 -7\
    6 3590;1028772211527734840027 -75 3591;-995143556308247280565 -77 3592;2052766683359141221\
    567 -77 3593;8032323478302446562165 -76 3594;-4938780046477562945541 -76 3595;-64250003649\
    19208744251 -77 3596;3398192879368876584225 -75 3597;-3510676913232646174361 -77 3598;-751\
    8554267842933515857 -77 3599;390641778486319615043 -77 3600;-927216996957881239277 -76 360\
    1;-3199939471674215177119 -77 3602;-1606213128016512547189 -76 3603;-67697445866558556760\
    7 -76 3604;-1349647980304630157995 -77 3605;-2182756841119621182131 -76 3606;-196962758423\
    5956731333 -77 3607;3526588778646831036451 -77 3608;2443759485288756863329 -77 3609;-82278\
    1335009066912783 -77 3610"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (27 : Fin 265) 27 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (27 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (27 : Fin 265)) 81129638414606681695789005144064 true
    27 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-779769336907049118983 -74 3611;3\
    36773858090629221337 -75 3612;1939422658945387133113 -77 3613;2995417803483948655221 -77 3614;\
    -953997208817043828347 -76 3615;-6317975825381367869705 -77 3616;673275652251174650977 -76 361\
    7;-2697531268877181386713 -76 3618;-679362596497895864563 -76 3619;-43937448105015361591487970\
    9271 -103 3620;2966809150465156521786425139 -99 3621;128474433980582889851122737127 -102 3622;\
    -117830733083100298565017903641 -102 3623;-324124198769307256881918369249 -102 3624;-393296336\
    26870086720014898905 -100 3625;220198705463826162227464498719 -103 3626;-39622345409693792927\
    1 -75 3627;-3213920352823509438473 -77 3628;-35350718332386031683 -73 3629;1289771711430333325\
    69 -76 3630;2225132076068608779379 -77 3631;-3051578778836570505877 -77 3632;-7861303348455486\
    14193 -75 3633;-56006967229497298943 -76 3634;-8730749361994461427179 -77 3635;-13764281317043\
    85701843 -76 3636;47726970841639224803 -77 3637;2965504821179488512543 -77 3638;-1495028092820\
    304602537 -77 3639;763877962773030291139 -76 3640;2772234622986443340603 -76 3641;475788887273\
    4780902871 -77 3642;-110875709314246682985 -74 3643;-28042118188425296243 -71 3644;47257313833\
    88771499785 -77 3645;-2412659330367194301555 -77 3646;-53630028490247571393 -75 3647;-22278239\
    95882913291795 -77 3648;-4301989970769939797051 -77 3649;-2906392723907792067291 -77 3650;-225\
    8988342356827224663 -77 3651;1844647155224018954503 -76 3652;-1690758988104220176359 -75 3653;\
    6608756080421581818509 -77 3654;-2711502053134310667957 -76 3655;9810812355873211758819 -77 36\
    56;-4496632186690660201329 -77 3657;-999133680676407536031 -75 3658;5383472082223960847283 -7\
    7 3659;-3118827065111775383071 -77 3660;-2223300289887922654863 -77 3661;-52713148937176784290\
    13 -77 3662;-858938258912257824791 -75 3663;-9937675133092365395 -75 3664;48078074187192260598\
    21 -77 3665;-223654419826874944825 -72 3666;7236157665163945134235 -77 3667;-37094171280425869\
    35979 -77 3668;-1493747460976113705519 -77 3669;-133033194648210755378205423747 -100 3670;-165\
    5657823724648114334341757 -96 3671;44354379259822788533303331129 -101 3672;1157677375809058454\
    89609127233 -100 3673;-99075702298419045894683854629 -100 3674"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (27 : Fin 265) 91 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (27 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (27 : Fin 265)) 81129638414606681695789005144064 true
    91 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "532569008258725413619456291201 -1\
    02 3675;416532913049865511815883249167 -102 3676;-1636256558339750093709 -76 3677;699450937691\
    717650501 -74 3678;174109174276382279225 -75 3679;2999961459360695664299 -77 3680;-48707133119\
    64651640231 -77 3681;-8163374003371468381 -75 3682;-1848575205734200025289 -76 3683;7289943661\
    87359378285 -76 3684;2984637684730771859977 -77 3685;-1687027344378484556035 -75 3686;12421200\
    35930050771749 -75 3687;-16226856579915547149051 -77 3688;262204827572902141869 -74 3689;-2212\
    5067710036206721431 -77 3690;-422252655486534167529 -71 3691;894653830227091545891 -75 3692;-5\
    3586638232622336637 -73 3693;2041185319461818604881 -77 3694;-1640144001196218078381 -77 3695;\
    -987010868078560380267 -77 3696;-2737295443644238970609 -76 3697;-236701765268617610509 -77 36\
    98;-3308166703187530570687 -77 3699;-1681435089563169613 -67 3700;-7448835773244435213013 -77 \
    3701;-8840012451660373313575 -77 3702;-3311314266835698812499 -77 3703;-941760150396831773672\
    7 -77 3704;-33081960519273713037 -77 3705;-1089553573962168824151 -74 3706;-767518141768964851\
    203 -77 3707;-897972115200543845241 -77 3708;-2312854050544606150127 -77 3709;3350853667116674\
    228213 -77 3710;87595182957348961743 -75 3711;-787866241787450738629 -76 3712;1463615498196933\
    840867 -77 3713;-608669673283950082287 -75 3714;-390074028398472728603 -77 3715;-6699623336287\
    4951961 -73 3716;-4265323350479169710205 -77 3717;3538848690358494521139 -77 3718;-26247071904\
    51315346001 -76 3719;2274323333894812672805 -76 3720;-1889499392430675140555 -75 3721;-3341982\
    794592264356179 -75 3722;-34083404019025944149895 -77 3723;1355053216206912380701 -75 3724;237\
    6835555962003612343 -76 3725;-663112607057555021311 -77 3726;-2476652722245169276355 -77 3727;\
    190778234748458725237 -75 3728;-51126610435084201745 -74 3729;-732917684922258716857 -77 3730;\
    -4916626727790369557495 -77 3731;3355545418215960527661 -77 3732;794206432323422665793 -77 373\
    3;-503176999293312822209 -76 3734;-5451625521552983898141 -77 3735;-213056046811298779799 -74 \
    3736;-6849151960944503452891 -77 3737;-2172336134332570039803 -76 3738"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (27 : Fin 265) 155 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (27 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (27 : Fin 265)) 81129638414606681695789005144064 true
    155 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-14537377665516596631889 -77 \
    3739;838398798005769826297 -76 3740;1728732430077194628469 -76 3741;156174889131945440119\
    1 -77 3742;-257085204652477980005 -77 3743;-485040346015557352539 -75 3744;-64037592690484\
    0370193 -74 3745;-384290673524315216595 -77 3746;-2971739121301534567195 -77 3747;-1971099\
    20785582687331 -76 3748;325736550039897810310653848545 -103 3749;-236303188018663490354665\
    943599 -103 3750;514307607498257973308008128241 -103 3751;151460494530581601594357336613 -\
    101 3752;110523531679737351149890469129 -102 3753;1248774424171367394033933729 -96 3754;15\
    4057485040927348257381718239 -102 3755;-201752872800664006966553636891 -100 3756;115796502\
    0925343992391 -77 3757;-2015234026022820322911 -76 3758;-3831973767690539730627 -77 3759;2\
    39085713881438470377 -77 3760;625622794798217848395 -77 3761;-1978126980126149708433 -76 3\
    762;-498502724673105743207 -74 3763;-1998333444161966212727 -77 3764;-2753029041368060384\
    5 -74 3765;1565185652965055643213 -75 3766;-674457696400307952173 -77 3767;745817526421832\
    7458351 -77 3768;3367659828574955440791 -77 3769;-543580608243514083039 -74 3770;-14186624\
    547903715571 -76 3771;-3110225885898957404339 -77 3772;547474293272324985371 -77 3773;-256\
    3054376535493357749 -76 3774;-910639792598330722459 -76 3775;-1624202251758246916109 -76 3\
    776;2239397852433453047505 -77 3777;175751554723867594457 -77 3778;-256810052491585789884\
    5 -77 3779;-1274167089664832171379 -77 3780;474414615450766121785 -77 3781;255610141319543\
    7254765 -77 3782;-1874092060681728058149 -77 3783;-491999748004732756055 -77 3784"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (27 : Fin 265) 219 46 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (27 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (27 : Fin 265)) 81129638414606681695789005144064 true
    219 46 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1274167089664832171379 -77 16710892;\
    -2568100524915857898845 -77 16710891;2239397852433453047505 -77 16710890;-1624202251758246\
    916109 -76 16710888;-910639792598330722459 -76 16710887;-491999748004732756055 -77 1671082\
    3;-1874092060681728058149 -77 16710728;2556101413195437254765 -77 16710727;474414615450766\
    121785 -77 16710695;175751554723867594457 -77 16710663;-543580608243514083039 -74 16709868\
    \x3b3367659828574955440791 -77 16709867;7458175264218327458351 -77 16709866;-6744576964003\
    07952173 -77 16709864;1565185652965055643213 -75 16709863;-2563054376535493357749 -76 1670\
    9799;547474293272324985371 -77 16709704;-3110225885898957404339 -77 16709703;-141866245479\
    03715571 -76 16709671;-1978126980126149708433 -76 16708684;625622794798217848395 -77 16708\
    683;-27530290413680603845 -74 16708682;-1998333444161966212727 -77 16708680;-4985027246731\
    05743207 -74 16708679;-3831973767690539730627 -77 16708677;-2015234026022820322911 -76 167\
    08675;1157965020925343992391 -77 16708674;239085713881438470377 -77 16708610;1105235316797\
    37351149890469129 -102 16707660;151460494530581601594357336613 -101 16707659;-201752872800\
    664006966553636891 -100 16707658;154057485040927348257381718239 -102 16707656;124877442417\
    1367394033933729 -96 16707655;514307607498257973308008128241 -103 16707653;-23630318801866\
    3490354665943599 -103 16707651;325736550039897810310653848545 -103 16707650;-4850403460155\
    57352539 -75 16249997;-640375926904840370193 -74 16249995;-197109920785582687331 -76 16249\
    994;-2971739121301534567195 -77 16249991;-384290673524315216595 -77 16249990;1561748891319\
    454401191 -77 16249989;838398798005769826297 -76 16249988;1463615498196933840867 -77 16249\
    933;-1274167089664832171379 -77 16249932;-4143833008490759376103 -77 16249931;-15639394818\
    10731987431 -77 16249930;-1874092060681728058149 -77 16249928;1083013692398482263081 -76 1\
    6249927;-1960264077685034207363 -77 16249926;2795125759775063637859 -76 16249925;114461080\
    9609783106811 -77 16249924;-1624202251758246916109 -76 16249923;-2719251700397205290159 -7\
    7 16249922;-257085204652477980005 -77 16249860;526132286553263441429 -77 16249858;-5451625\
    521552983898141 -77 16248973;-213056046811298779799 -74 16248971;-14537377665516596631889 \
    -77 16248970;-2172336134332570039803 -76 16248967;-6849151960944503452891 -77 16248966;-50\
    3176999293312822209 -76 16248965;3355545418215960527661 -77 16248964;-38278070997020673258\
    57 -75 16248906;-3801170572675787678941 -77 16248904;-11770308915857051369255 -77 16248903\
    \x3b-61455209615081144179 -77 16248902;-2009116632090764600611 -75 16248900;-6744576964003\
    07952173 -77 16248899;1134738270036884222285 -75 16248898;190778234748458725237 -75 161844\
    61;-51126610435084201745 -74 16184459;-4916626727790369557495 -77 16184458;-73291768492225\
    8716857 -77 16184455;-663112607057555021311 -77 16184453;1355053216206912380701 -75 161844\
    52;-2737295443644238970609 -76 16184397;-1978126980126149708433 -76 16184396;-112933772900\
    10704121 -72 16184395;-3528409026496975401447 -77 16184394;-1998333444161966212727 -77 161\
    84392;-4224723562653463556165 -77 16184391;-895394224114360562873 -76 16184389;19481424501\
    01024919247 -76 16184388;-2015234026022820322911 -76 16184387;4736580341833710175955 -77 1\
    6184386;-2476652722245169276355 -77 16184324;-350264571828694902001 -75 16184322;227432333\
    3894812672805 -76 16183437;-1889499392430675140555 -75 16183435;-34083404019025944149895 -\
    77 16183434;-3341982794592264356179 -75 16183431;-2624707190451315346001 -76 16183429;-426\
    5323350479169710205 -77 16183428;-410851772932408069283013226523 -100 16183370;33072627090\
    083087425909023421 -99 16183368;-452017241724101846060469322171 -101 16183367;632366826755\
    016318001252359921 -103 16183364;-236303188018663490354665943599 -103 16183363;52603219451\
    3770055676877384673 -103 16183362;-2227823995882913291795 -77 15725644;-536300284902475713\
    93 -75 15725643;-2258988342356827224663 -77 15725640;-2906392723907792067291 -77 15725639;\
    -4301989970769939797051 -77 15725638;4725731383388771499785 -77 15725637;-2804211818842529\
    6243 -71 15725635;-110875709314246682985 -74 15725634;-2412659330367194301555 -77 15725570\
    \x3b1631430389957238150167 -76 15724616;8509974067152375193749 -77 15724615;76387796277303\
    0291139 -76 15724614;47726970841639224803 -77 15724613;-1376428131704385701843 -76 1572461\
    1;-8730749361994461427179 -77 15724610;-3051578778836570505877 -77 15660108;22251320760686\
    08779379 -77 15660107;-56006967229497298943 -76 15660104;-786130334845548614193 -75 156601\
    03;-35350718332386031683 -73 15660101;-3213920352823509438473 -77 15660099;-39622345409693\
    7929271 -75 15660098;128977171143033332569 -76 15660034;-428049692074788351536372239779 -1\
    03 15659080;-275149267590580645445077499261 -102 15659079;128474433980582889851122737127 -\
    102 15659077;2966809150465156521786425139 -99 15659075;-439374481050153615914879709271 -10\
    3 15659074;265942222700888345477 -75 8124556;-2971739121301534567195 -77 8124555;-81633740\
    03371468381 -75 8124554;-6810874696026881050387 -77 8124553;-640375926904840370193 -74 812\
    4551;-4081441084992715267173 -77 8124550;699450937691717650501 -74 8124549;-19946444008349\
    5066853 -74 8124548;2258185588424983518091 -77 8124516;-66996233362874951961 -73 8124492;-\
    390074028398472728603 -77 8124491;1463615498196933840867 -77 8124489;-78786624178745073862\
    9 -76 8124487;-608669673283950082287 -75 8124486;1144610809609783106811 -77 8124484;335085\
    3667116674228213 -77 8124483;-897972115200543845241 -77 8124482;1371438127354108842147 -7\
    6 8124452;87595182957348961743 -75 8124450;-71260537286029874740265232881 -102 8122508;-21\
    72336134332570039803 -76 8122507;-99075702298419045894683854629 -100 8122506;7003618811780\
    2312337792349505 -100 8122505;-213056046811298779799 -74 8122503;3027496045275464167356600\
    28289 -102 8122502;-1655657823724648114334341757 -96 8122501;-1048848395086010031681841378\
    59 -100 8122500;27470560853071275385763350841 -101 8122468;-767518141768964851203 -77 8122\
    444;-1089553573962168824151 -74 8122443;-9417601503968317736727 -77 8122441;-3311314266835\
    698812499 -77 8122439;-33081960519273713037 -77 8122438;-1663657335230253136805 -75 812243\
    6;-8840012451660373313575 -77 8122435;-1681435089563169613 -67 8122434;-320518709438324163\
    1507 -76 8059020;-732917684922258716857 -77 8059019;-3709417128042586935979 -77 8059018;79\
    99270604157780035183 -77 8059017;-51126610435084201745 -74 8059015;-9937675133092365395 -7\
    5 8059013;248057478647327277955 -74 8059012;2072347405830835519255 -76 8058980;-3308166703\
    187530570687 -77 8058956;-236701765268617610509 -77 8058955;-2737295443644238970609 -76 80\
    58953;-987010868078560380267 -77 8058951;1948142450101024919247 -76 8058948;20411853194618\
    18604881 -77 8058947;894653830227091545891 -75 8058946;-9633594156705167510755 -77 8058916\
    \x3b-1640144001196218078381 -77 8058914;-9838679728185905644727 -75 8056972;-3341982794592\
    264356179 -75 8056971;-2223300289887922654863 -77 8056970;9932118750013586192893 -77 80569\
    69;-1889499392430675140555 -75 8056967;-2711502053134310667957 -76 8056965;-11028359302896\
    050415641 -77 8056964;-9746046567593290893331 -77 8056932;-422252655486534167529 -71 80569\
    08;-22125067710036206721431 -77 8056907;262204827572902141869 -74 8056905;-162268565799155\
    47149051 -77 8056903;-3209260687155443703001 -77 8056900;1242120035930050771749 -75 805689\
    9;2984637684730771859977 -77 8056898;-679362596497895864563 -76 7338123;-63179758253813678\
    69705 -77 7338121;673275652251174650977 -76 7338119;-2697531268877181386713 -76 7338118;29\
    95417803483948655221 -77 7338117;336773858090629221337 -75 7338116;-225898834235682722466\
    3 -77 7338060;-2609269405818595263883 -76 7338059;-1531576212643254057763 -77 7338057;-222\
    7823995882913291795 -77 7338056;-68114399423435717907 -77 7338055;-3719531986194073884053 \
    -75 7338054;3762942989398323897959 -76 7338053;5893190644084516839873 -77 7338052;-2804211\
    8188425296243 -71 7338051;289375290752564761353 -77 7338050;-953997208817043828347 -76 733\
    8020;-6876224606812808938381 -77 7338018;-779769336907049118983 -74 7336075;35265887786468\
    31036451 -77 7336073;2443759485288756863329 -77 7336071;-822781335009066912783 -77 7336070\
    \x3b-1969627584235956731333 -77 7336069;-1349647980304630157995 -77 7336068;47578888727347\
    80902871 -77 7336012;12994237629356702149679 -77 7336011;-197371798405579054839 -77 733600\
    9;-1495028092820304602537 -77 7336008;7674250901512774258595 -77 7336007;16429490988942213\
    18349 -76 7336006;1087491189213818312035 -77 7336005;-1251854951468870367569 -75 7336004;-\
    1376428131704385701843 -76 7336003;-6002865044829448942965 -77 7336002;-676974458665585567\
    607 -76 7272587;-3199939471674215177119 -77 7272585;-1606213128016512547189 -76 7272583;39\
    0641778486319615043 -77 7272581;-3510676913232646174361 -77 7272580;-56006967229497298943 \
    -76 7272524;172580464254716347267 -76 7272523;-3133827016172571806471 -75 7272521;-3051578\
    778836570505877 -77 7272520;9238293860309948460529 -77 7272519;1631805901535236857827 -77 \
    7272517;3754954400339100403753 -77 7272516;-3213920352823509438473 -77 7272515;56927695534\
    8353766723 -76 7272514;-927216996957881239277 -76 7272484;5945772492650846475807 -77 72724\
    82;3398192879368876584225 -75 7270539;8032323478302446562165 -76 7270537;-6425000364919208\
    744251 -77 7270535;-995143556308247280565 -77 7270533;3689544831250347468959 -76 7270532;2\
    20198705463826162227464498719 -103 7270476;-80541578406083108065214584537 -100 7270475;119\
    2701287930640773661 -73 7270473;-324124198769307256881918369249 -102 7270472;8469523776293\
    2578848808918503 -102 7270471;428632704609320538151680860135 -102 7270469;1873251825745648\
    5083001 -77 7270468;2966809150465156521786425139 -99 7270467;-7374558883971409319739368661\
    5 -103 7270466;728994366187359378285 -76 4061291;-8163374003371468381 -75 4061289;-4870713\
    311964651640231 -77 4061288;-1848575205734200025289 -76 4061286;699450937691717650501 -74 \
    4061284;-1636256558339750093709 -76 4061283;174109174276382279225 -75 4061251;299996145936\
    0695664299 -77 4061219;416532913049865511815883249167 -102 4059243;-9907570229841904589468\
    3854629 -100 4059241;115767737580905845489609127233 -100 4059240;-165565782372464811433434\
    1757 -96 4059236;-133033194648210755378205423747 -100 4059235;5325690082587254136194562912\
    01 -102 4059208;44354379259822788533303331129 -101 4059203;-1493747460976113705519 -77 399\
    5755;-3709417128042586935979 -77 3995753;7236157665163945134235 -77 3995752;-9937675133092\
    365395 -75 3995748;-858938258912257824791 -75 3995747;-2349134015740772174579 -77 3995683;\
    -5271314893717678429013 -77 3991659;-2223300289887922654863 -77 3991657;538347208222396084\
    7283 -77 3991656;-2711502053134310667957 -76 3991652;-1690758988104220176359 -75 3991651;-\
    4496632186690660201329 -77 3991587;-679362596497895864563 -76 3143787;-1387761600563645956\
    49122907247 -101 3143785;-193174562394841958153113231313 -102 3143784;-2120562915503133394\
    502559959531 -103 3143782;-316184275800835665797171141517 -103 3143781;1340095002485318005\
    31083425 -102 3143780;945297645354964964551986809173 -103 3143779;-2312146087729398460475 \
    -77 3143723;-1531576212643254057763 -77 3143720;-10576137974006355739161 -77 3143719;14640\
    5714537554567665 -77 3143718;2800154595407876296133 -77 3143717;-2055447846191446879359910\
    1697 -102 3143715;-2231782638222807318413 -76 3143714;1176380965266538225233 -77 3143713;-\
    779769336907049118983 -74 3139691;3526588778646831036451 -77 3139688;-82278133500906691278\
    3 -77 3139687;2443759485288756863329 -77 3139686;-1969627584235956731333 -77 3139685;-1349\
    647980304630157995 -77 3139683;7449768383383815468473 -77 3139627;-197371798405579054839 -\
    77 3139624;439535568060595513605 -75 3139623;1177186520083321436513 -75 3139622;8123157956\
    032649119 -70 3139621;-1251854951468870367569 -75 3139619;1363942158582506242107 -76 31396\
    17;-676974458665585567607 -76 3012715;-3199939471674215177119 -77 3012712;-160621312801651\
    2547189 -76 3012710;390641778486319615043 -77 3012709;-3510676913232646174361 -77 3012707;\
    -927216996957881239277 -76 3012675;1744841133945813575653 -76 3012651;-3133827016172571806\
    471 -75 3012648;3506580892120669840575 -76 3012646;2197417394853413364755 -77 3012645;3754\
    954400339100403753 -77 3012643;5687818150364779810669 -77 3012642;1361723863542229625265 -\
    76 3012641;3398192879368876584225 -75 3008619;8032323478302446562165 -76 3008616;-64250003\
    64919208744251 -77 3008614;-995143556308247280565 -77 3008613;3689544831250347468959 -76 3\
    008611;-4912846658136012714529 -77 3008555;1192701287930640773661 -73 3008552;377234017189\
    653361987 -73 3008550;2236353387152684094761 -75 3008549;18732518257456485083001 -77 30085\
    47;2724147529977854510527 -76 3008545;-2403976565973810127315869260711 -103 1046567;188215\
    27815561024097888051247 -102 1046566;-517203361798018702283380120461 -103 1046565;-4816920\
    773398545762214478675 -97 1046562;854895601189527620195464284501 -103 1046561;-45289537266\
    34507202403 -77 27022143304761856;-4938780046477562945541 -76 27022143304761408;-311882706\
    5111775383071 -77 27022143304761345;-11294940811787086161 -67 27022143302664704;2052766683\
    359141221567 -77 27022143302664200;-999133680676407536031 -75 27022143302664193;1999454558\
    9575456331 -77 27022143300567552;1028772211527734840027 -75 27022143300567048;981081235587\
    3211758819 -77 27022143300567041;9284216745870982032955 -77 27022143296372800;660875608042\
    1581818509 -77 27022143296372737;-3868075339155981013711 -76 27022143294276096;23388940194\
    4893096047 -75 27022143294275592;1844647155224018954503 -76 27022143294275585"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 27 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ)
    orbit (27 : Fin 265) 27 238 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (27 : Fin 265)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (27 : Fin 265) 27 64 174 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (27 : Fin
      265) 91 64 110 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (27 : Fin
      265) 155 64 46 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 27 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 27 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows027Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows030Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 30 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "1321290383344795747110205988811 -\
    104 3921;-6903597872172474230625436899 -102 3922;-1137947106221667835504034077 -102 3922;24996\
    5649022483412698649370769 -101 3923;3379011013241472462799 -76 3924;-3916804345058672517369 -7\
    5 3925;-468058104201301628755 -77 3926;-13323257813825706582899 -77 3927;494814732457366067179\
    1 -77 3928;4060719264092734129003 -76 3929;453238647950720774765 -74 3930;-1542787841277906892\
    709 -76 3931;-772736057599774250687 -75 3932;-17969126111715994817855 -77 3933;-53325910885129\
    50935253 -76 3934;-831282452901664701907 -76 3935;-532336891741506904219 -75 3936;355051199630\
    9740956853 -77 3937;-469286641540815276589 -77 3938;2992778435282598308007 -77 3939;3927323035\
    31447780841 -74 3940;-1270368912863743432449 -77 3941;366905160332056629923 -76 3942;-18317752\
    5081459811797 -73 3943;999873518814250452529 -76 3944;919810313103477397313 -77 3945;-15036054\
    53529747271901 -77 3946;-2094195364751717237099 -77 3947;-8336558445412413667353 -77 3948;1260\
    76576793175075221 -76 3949;-1403162016151993635143 -76 3950;-138302915294557756775 -76 3951;68\
    6958481256865698933 -75 3952;147325943684681382841 -74 3953;255332230384444679693 -74 3954;160\
    5157533461932562197 -77 3955;859258507994138686531 -77 3956;-1659526375889646100369 -77 3926;-\
    3684903709341497895689 -75 3927;658986243819037955301 -75 3924;-9863471353805835385167 -77 392\
    5;3764404273885579861915 -76 3928;3685889658831669634339 -76 3929;-3803169289417980531989 -77 \
    3932;-2098675931216264183463 -75 3933;2709311196033142845771 -76 3930;-2852749629166236914547 \
    -76 3931;-22565684065346154111151 -77 3934;-391816372077369832563 -77 3936;1416645125963711333\
    943 -76 3935;943178430811895892315 -75 3937;2227056068596417828719 -77 3938;367648236357029091\
    9195 -77 3940;1142976563691740294493 -75 3939;-1952468766201397876057 -77 3941;-28429058348276\
    43423869 -76 3943;208738725569422058301 -75 3942;2848951803863130175911 -77 3944;7076867958123\
    13466793 -77 3946;1622255433041553969653 -77 3945;-656590475368070133339 -77 3947;-43266942408\
    09351972109 -77 3948;-259855236616123483045 -77 3950;-126935882461836420421 -77 3949"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (30 : Fin 265) 30 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (30 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (30 : Fin 265)) 81129638414606681695789005144064 true
    30 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "-296977753750291153307 -77 3951;3\
    361875443518489860677 -77 3952;3011932317283169571207 -77 3954;106785983381561389187 -73 3953;\
    3899476757656512943187 -77 3955;-175755897246555921321 -75 3956;18789478128789390637450879655\
    1 -103 3957;229096260491671448620651635669 -103 3957;-91556318118263665303846789421 -100 3958;\
    707645462268972135476630527563 -103 3959;221463167513626729107968771345 -101 3959;-53671482572\
    5954734476934112883 -103 3960;-36514081375198391481988977491 -100 3960;286768142214930859917 -\
    75 3961;1757820293998734615581 -77 3961;-9360142727783397133 -69 3962;627062888812223878025 -7\
    7 3963;-784262643362549719191 -77 3964;954127679695238678323 -77 3964;1020643164306284461231 -\
    77 3965;974283411532843829209 -77 3965;672542887799130113013 -75 3966;1645662768546206867993 -\
    77 3966;-262854610249701825139 -75 3967;-2041060993172920436703 -77 3968;-19537852397484593525\
    3 -75 3968;2732069547895468909415 -77 3969;-1069861524461245808203 -76 3970;799415184753405501\
    377 -76 3970;-314208479146231497779 -76 3971;-238427844628604387865 -76 3971;10555675443971804\
    4039 -75 3972;1635150523308846846693 -76 3973;2096244304170293600007 -76 3974;2853560759023974\
    956371 -77 3974;535960341849992179677 -74 3975;1903774767389622948327 -77 3976;304516514616437\
    1531009 -77 3976;-3291855576374545729805 -77 3977;281967844047591627047 -76 3978;-200222361543\
    4846329389 -75 3977;13914992695006345026581 -77 3978;-1727375960083033706947 -74 3979;24517603\
    17160320040365 -77 3980;1564192750239952567045 -75 3981;3880024833471639433135 -76 3982;424482\
    1657792126220741 -77 3981;1294390129394622929707 -74 3982;-6216220640602364257197 -76 3983;171\
    3301869292296212985 -77 3984;-1677137406052055178707 -77 3984;-564397153658829133175 -76 3985;\
    2508734821595826583131 -77 3986;1764630928433623936077 -76 3987;3690703576364149040407 -77 398\
    7;-524324940313955994161 -77 3988;-270211079362791753119611676021 -103 3989;-12557470784850061\
    668681567217 -99 3989;1165537852401532594674877164655 -103 3990;-5747851747167639973712041747\
    9 -100 3991;255031755677101004240469194257 -103 3991;-1085115944232416156265062822659 -103 399\
    2;-186411270117765992444066772683 -100 3993;-323978192399915142969 -76 3994"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (30 : Fin 265) 94 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (30 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (30 : Fin 265)) 81129638414606681695789005144064 true
    94 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "-2090882617923191559109 -76 3\
    994;-2504156178606068636301 -77 3995;370782896062158179985 -76 3996;624301157186498421309 \
    -76 3997;2168932885765933701431 -77 3997;-4722782570925240536409 -77 3998;-104406248592314\
    99715781 -77 3999;-2129422478308510917699 -76 4000;-2402605015172189247943 -77 4001;269013\
    9649367830132343 -76 4002;-649917800992497282275 -77 4003;2178823540795886312771 -77 4004;\
    7939188016236893728747 -76 4005;34196779798596220246971 -77 4006;69068042399734963247 -73 \
    4007;-3520236367041490602791 -77 4008;3213485644238716543655 -77 4009;49501931856653574692\
    79 -77 4010;519664494275397841521 -77 4011;667971176821620298691 -76 4012;3005712180597301\
    664171 -77 4013;4101106705618476051395 -77 4014;689768047533944965065 -75 4015;21900479308\
    49338014645 -75 4016;223753017185315221703 -72 4017;728129252213702085801 -76 4018;7273807\
    745900437424175 -77 4019;5634861063522416682591 -77 4020;9501883122986382655963 -77 4021;9\
    739833916881942851705 -77 4022;1412883099597520618129 -76 4023;-1584149589936176717875 -7\
    7 4024;-967360655525728290083 -77 4025;89044973755947576041 -76 4026;97327855938565604703 \
    -75 4027;-347923204067480677845 -77 4028;-16421484595722968699 -77 4029;-73808690940357193\
    509 -73 4030;613033766750943889383 -77 4031;421795450849920915 -67 4001;-30606952807762276\
    27581 -76 4000;1994459929777035489255 -75 4002;5959403288644520335303 -77 4004;43878937411\
    17796495877 -77 4003;9453575258871516607423 -76 4005;21678148394204838775049 -77 4006;-200\
    0474015094091017569 -77 4008;-3623478284999269984029 -77 4007;2412456579172018848477 -77 4\
    009;175972904533105980563 -76 4010;-93773534850573700645 -72 4012;2974293293011085828031 -\
    77 4011;685789886133904083871 -76 4013;3189744856005054865329 -77 4014;2606018190402820670\
    553 -76 4016;-1895845647861007811543 -77 4015;5211470338763720534295 -77 4017;130399844502\
    53113412973 -77 4019;3270720774904829719 -76 4018;4313450574142804053995 -76 4020;58681250\
    14840141906955 -77 4021;11739444365532740815749 -77 4022;-1688658141139258185185 -77 4024;\
    -4450939239676945380097 -77 4023"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (30 : Fin 265) 158 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (30 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (30 : Fin 265)) 81129638414606681695789005144064 true
    158 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "-441103421558948580049 -75 40\
    25;-7154658830901736335 -69 4026;426441316259559181055 -77 4028;133105649904014422281 -75 \
    4027;-1479721803685303863233 -77 4029;1692643823470111783185 -77 4030;-1872531218888818366\
    39 -76 4031;61658254030603227173598936905 -103 4032;210508435034502228368857683781 -103 40\
    32;-651286653020622121599978802747 -102 4033;-472467816589171315723378376993 -103 4034;-22\
    6652460228897299137695877541 -101 4034;908546469820796282693794396073 -103 4035;3191580168\
    04481807409576637887 -102 4035;1969898336330544062867031333935 -103 4036;12645225626572517\
    9013 -76 4037;-1648786914626303059349 -77 4037;-2418463225819943586625 -77 4038;-205461025\
    887984348887 -76 4039;5323037248047331654555 -77 4040;2727729800061236409841 -77 4040;1634\
    05605169257205789 -74 4041;2351227470724945802791 -77 4041;2216480920534801328813 -75 4042\
    \x3b-34547664662449968577 -73 4043;-998120976644657048883 -77 4043;-206303422020506884737 \
    -74 4044;1700238544055093927563 -77 4045;1760417324946009982731 -77 4045;-1583271361331453\
    318089 -76 4046;-1331130122886585111463 -76 4047;1890880239692882736291 -76 4047;-63093943\
    592866862825 -75 4048;-923170337037892865689 -77 4049;-265365370596231528531 -75 4049;-293\
    885685036231682489 -76 4050;-330205522984633409289 -75 4051;2190377599177833011541 -77 405\
    2;397037740133994985361 -77 4052;-219527398878155661 -74 4053;-2270970079787276035 -72 405\
    4;582207494871026742457 -75 4054;563492999895610886209 -77 4055"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (30 : Fin 265) 222 43 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (30 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (30 : Fin 265)) 81129638414606681695789005144064 true
    222 43 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192

/-- Weighted output entries indexed by the corresponding row positions. -/
noncomputable def groupedRows : List (ℕ × ℚ) := packedIndices% "563492999895610886209 -7\
    7 4055;564039734232728534177 -75 4054;-219527398878155661 -74 4053;1293707669655913998451 \
    -76 4052;-330205522984633409289 -75 4051;-293885685036231682489 -76 4050;-1984631819422818\
    979813 -77 4049;-63093943592866862825 -75 4048;139937529201574406207 -74 4047;-15832713613\
    31453318089 -76 4046;1730327934500551955147 -76 4045;-206303422020506884737 -74 4044;-1550\
    883611243856546115 -77 4043;2216480920534801328813 -75 4042;3658472312079003449103 -77 404\
    1;2012691762027142016099 -75 4040;-205461025887984348887 -76 4039;-2418463225819943586625 \
    -77 4038;-1395882402094852701323 -77 4037;1969898336330544062867031333935 -103 4036;154686\
    2503429759897512947671847 -103 4035;-1379077657504760512274161887157 -103 4034;-6512866530\
    20622121599978802747 -102 4033;136083344532552727771228310343 -102 4032;238527522973180216\
    105 -77 4031;511704768424396687041 -77 4030;-374035822070256707983 -75 4029;39259056096039\
    251605 -76 4028;28804188230322503373 -72 4027;-826751356599474674839 -76 4026;-27317743417\
    61522610279 -77 4025;-818201932768858725765 -75 4024;-1625173040481904143839 -77 4023;1073\
    9639141207341833727 -76 4022;7685004068913262281459 -76 4021;14261762211808024790581 -77 4\
    020;5078448049038387709287 -75 4019;11428124577946983055 -70 4018;12371566888693807628791 \
    -77 4017;6986114052101496699843 -76 4016;863226542274772048717 -77 4015;182271289040588272\
    9181 -75 4014;4377291952865109831913 -77 4013;-832405380787558911629 -76 4012;218372361705\
    405229347 -73 4011;5302138994731569430405 -77 4010;1406485555852683848033 -75 4009;-690088\
    797766947702545 -74 4008;-2518389606603510572077 -77 4007;13968732048200264755505 -75 4006\
    \x3b8696381637554205168085 -75 4005;4069113414720203324037 -76 4004;186898797006264960680\
    1 -76 4003;6679059508921901110853 -76 4002;-1970686473501870230983 -77 4001;-4054779499284\
    9519885 -69 4000;-10440624859231499715781 -77 3999;-4722782570925240536409 -77 3998;341753\
    5200138930544049 -77 3997;370782896062158179985 -76 3996;-2504156178606068636301 -77 3995;\
    -1207430405161553351039 -75 3994;-186411270117765992444066772683 -100 3993;-10851159442324\
    16156265062822659 -103 3992;-204796384096310193656494145575 -103 3991;11655378524015325946\
    74877164655 -103 3990;-471130611920392739818516751493 -103 3989;-524324940313955994161 -7\
    7 3988;7219965433231396912561 -77 3987;2508734821595826583131 -77 3986;-564397153658829133\
    175 -76 3985;18082231620120517139 -76 3984;-6216220640602364257197 -76 3983;90575853510501\
    31151963 -76 3982;10501592658751936488921 -77 3981;2451760317160320040365 -77 3980;-172737\
    5960083033706947 -74 3979;14478928383101528280675 -77 3978;-11300750038113931047361 -77 39\
    77;618617489194249309917 -74 3976;535960341849992179677 -74 3975;7046049367364562156385 -7\
    7 3974;1635150523308846846693 -76 3973;105556754439718044039 -75 3972;-1381590809437089714\
    11 -74 3971;-135223169853920153413 -75 3970;2732069547895468909415 -77 3969;-2822575089072\
    304177715 -77 3968;-262854610249701825139 -75 3967;4335834319742727320045 -77 3966;2493658\
    21979891036305 -74 3965;42466259083172239783 -75 3964;627062888812223878025 -77 3963;-9360\
    142727783397133 -69 3962;2904892862858458055249 -77 3961;-828827476727541866332845932811 -\
    103 3960;1593498132323479051908505612943 -103 3959;-91556318118263665303846789421 -100 395\
    8;104247760444891338748790108055 -101 3957;156234919007915001247 -77 3956;6880792863898056\
    88173 -74 3955;5054590160358727008751 -77 3954;360897910447804161215 -74 3953;610970936854\
    5952656409 -77 3952;-573583584339406666857 -77 3951;-3066179268920110753331 -77 3950;12521\
    7271124513730021 -77 3949;-6331626343110882819731 -76 3948;-1375392920059893685219 -76 394\
    7;-198979664429358451277 -75 3946;1271032873072515683483 -76 3945;4848698841491631080969 -\
    77 3944;-4308326035479321918245 -76 3943;784382611470900746525 -76 3942;-16114188395325706\
    54253 -76 3941;6818340791821873165923 -77 3940;7564684690049559485979 -77 3939;87888471352\
    7801276065 -76 3938;7323225719557324526113 -77 3937;-2521163939043397449439 -77 3936;14634\
    0668265511658009 -74 3935;-33230866242372055981657 -77 3934;-26363829836581051551707 -77 3\
    933;-6894113519817077534737 -77 3932;-549442183805517975907 -73 3931;452226578783602594483\
    1 -76 3930;3873304461462201881671 -75 3929;12476955872344820395621 -77 3928;-2806287265119\
    1698165655 -77 3927;-531896120022736932281 -75 3926;-25530688734040525454643 -77 3925;4696\
    983500879548373401 -76 3924;249965649022483412698649370769 -101 3923;-15706142535926058722\
    909123 -93 3922;1321290383344795747110205988811 -104 3921"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1293707669655913998451 -76 16710892;-\
    293885685036231682489 -76 16710890;-1984631819422818979813 -77 16710888;563492999895610886\
    209 -77 16710823;564039734232728534177 -75 16710728;-219527398878155661 -74 16710695;-3302\
    05522984633409289 -75 16710663;1730327934500551955147 -76 16709868;-206303422020506884737 \
    -74 16709866;-1550883611243856546115 -77 16709864;-63093943592866862825 -75 16709799;13993\
    7529201574406207 -74 16709704;-1583271361331453318089 -76 16709671;2012691762027142016099 \
    -75 16708684;2216480920534801328813 -75 16708682;3658472312079003449103 -77 16708680;-2418\
    463225819943586625 -77 16708677;-1395882402094852701323 -77 16708675;-20546102588798434888\
    7 -76 16708610;-1379077657504760512274161887157 -103 16707660;1969898336330544062867031333\
    935 -103 16707658;1546862503429759897512947671847 -103 16707656;-6512866530206221215999788\
    02747 -102 16707653;136083344532552727771228310343 -102 16707651;1293707669655913998451 -7\
    6 16249995;563492999895610886209 -77 16249994;564039734232728534177 -75 16249991;-21952739\
    8878155661 -74 16249990;-293885685036231682489 -76 16249989;39259056096039251605 -76 16249\
    933;28804188230322503373 -72 16249932;238527522973180216105 -77 16249930;51170476842439668\
    7041 -77 16249928;-374035822070256707983 -75 16249926;-2731774341761522610279 -77 16249925\
    \x3b-5257439550498253882873 -77 16249924;-1625173040481904143839 -77 16249923;-33020552298\
    4633409289 -75 16249860;-826751356599474674839 -76 16249858;1730327934500551955147 -76 162\
    48971;-63093943592866862825 -75 16248970;139937529201574406207 -74 16248967;-1583271361331\
    453318089 -76 16248966;-206303422020506884737 -74 16248965;20896535239284117252301 -76 162\
    48906;8416404041901869196979 -76 16248904;14261762211808024790581 -77 16248902;12396455690\
    826472241181 -76 16248900;863226542274772048717 -77 16248899;2012691762027142016099 -75 16\
    184459;2216480920534801328813 -75 16184458;3658472312079003449103 -77 16184455;-2418463225\
    819943586625 -77 16184453;-832405380787558911629 -76 16184397;218372361705405229347 -73 16\
    184396;1822712890405882729181 -75 16184394;4377291952865109831913 -77 16184392;14064855558\
    52683848033 -75 16184389;-6916592784230434321683 -77 16184388;-2518389606603510572077 -77 \
    16184387;-205461025887984348887 -76 16184324;5302138994731569430405 -77 16184322;-13790776\
    57504760512274161887157 -103 16183435;1969898336330544062867031333935 -103 16183434;154686\
    2503429759897512947671847 -103 16183431;-651286653020622121599978802747 -102 16183429;3200\
    6577511120732835047 -76 16183370;19261751245171059942971 -76 16183368;51818217549626106950\
    2567844679 -102 16183364;-40547794992849519885 -69 16183363;7046049367364562156385 -77 157\
    25644;618617489194249309917 -74 15725640;535960341849992179677 -74 15725638;10555675443971\
    8044039 -75 15725637;-138159080943708971411 -74 15725635;1635150523308846846693 -76 157255\
    70;-3363467768487984791367 -77 15724616;2732069547895468909415 -77 15724614;-2628546102497\
    01825139 -75 15724613;4335834319742727320045 -77 15724611;42466259083172239783 -75 1566010\
    8;249365821979891036305 -74 15660104;-9360142727783397133 -69 15660101;2904892862858458055\
    249 -77 15660099;627062888812223878025 -77 15660034;191167663898984296393914920033 -101 15\
    659080;-91556318118263665303846789421 -100 15659077;104247760444891338748790108055 -101 15\
    659075;238527522973180216105 -77 8124556;511704768424396687041 -77 8124555;392590560960392\
    51605 -76 8124554;28804188230322503373 -72 8124551;-374035822070256707983 -75 8124550;-818\
    201932768858725765 -75 8124549;-2731774341761522610279 -77 8124516;-1044062485923149971578\
    1 -77 8124492;3417535200138930544049 -77 8124489;-4722782570925240536409 -77 8124486;-6454\
    894661128117547995 -77 8124484;-2504156178606068636301 -77 8124483;-826751356599474674839 \
    -76 8124452;370782896062158179985 -76 8124450;10739639141207341833727 -76 8122508;76850040\
    68913262281459 -76 8122507;5078448049038387709287 -75 8122506;11428124577946983055 -70 812\
    2503;14261762211808024790581 -77 8122502;6986114052101496699843 -76 8122501;12371566888693\
    807628791 -77 8122468;-186411270117765992444066772683 -100 8122444;-2047963840963101936564\
    94145575 -103 8122441;-1085115944232416156265062822659 -103 8122438;-413200459293684811770\
    166224005 -103 8122436;1165537852401532594674877164655 -103 8122435;182271289040588272918\
    1 -75 8059020;4377291952865109831913 -77 8059019;-832405380787558911629 -76 8059018;218372\
    361705405229347 -73 8059015;-690088797766947702545 -74 8059013;1406485555852683848033 -75 \
    8058980;-524324940313955994161 -77 8058956;7219965433231396912561 -77 8058953;-24822251433\
    63269537799 -77 8058948;-564397153658829133175 -76 8058947;5302138994731569430405 -77 8058\
    916;2508734821595826583131 -77 8058914;13968732048200264755505 -75 8056972;869638163755420\
    5168085 -75 8056971;4069113414720203324037 -76 8056970;1868987970062649606801 -76 8056967;\
    -1970686473501870230983 -77 8056965;6679059508921901110853 -76 8056932;-621622064060236425\
    7197 -76 8056908;9057585351050131151963 -76 8056905;4098692864932051190115 -77 8056900;245\
    1760317160320040365 -77 8056899;618617489194249309917 -74 7338123;7046049367364562156385 -\
    77 7338119;535960341849992179677 -74 7338118;105556754439718044039 -75 7338117;15623491900\
    7915001247 -77 7338060;5054590160358727008751 -77 7338057;360897910447804161215 -74 733805\
    6;688079286389805688173 -74 7338054;-573583584339406666857 -77 7338053;-417145191646978252\
    4619 -77 7338052;125217271124513730021 -77 7338051;1635150523308846846693 -76 7338020;6109\
    709368545952656409 -77 7338018;-135223169853920153413 -75 7336075;-2822575089072304177715 \
    -77 7336071;2732069547895468909415 -77 7336070;-262854610249701825139 -75 7336069;-6331626\
    343110882819731 -76 7336012;-198979664429358451277 -75 7336009;1271032873072515683483 -76 \
    7336008;-1375392920059893685219 -76 7336006;4848698841491631080969 -77 7336005;-4280817751\
    215916516445 -77 7336004;784382611470900746525 -76 7336003;249365821979891036305 -74 72725\
    87;42466259083172239783 -75 7272583;-9360142727783397133 -69 7272581;-16114188395325706542\
    53 -76 7272524;6818340791821873165923 -77 7272521;7564684690049559485979 -77 7272520;73232\
    25719557324526113 -77 7272517;191864461907530302905 -76 7272516;146340668265511658009 -74 \
    7272515;627062888812223878025 -77 7272484;878884713527801276065 -76 7272482;-8288274767275\
    41866332845932811 -103 7270539;1593498132323479051908505612943 -103 7270535;-9155631811826\
    3665303846789421 -100 7270533;-33230866242372055981657 -77 7270476;-2636382983658105155170\
    7 -77 7270473;-549442183805517975907 -73 7270472;3873304461462201881671 -75 7270469;-36656\
    9115604644438783207608425 -101 7270468;-25530688734040525454643 -77 7270467;-1044062485923\
    1499715781 -77 4061291;3417535200138930544049 -77 4061289;-4722782570925240536409 -77 4061\
    286;-1207430405161553351039 -75 4061284;-2504156178606068636301 -77 4061251;37078289606215\
    8179985 -76 4061219;-186411270117765992444066772683 -100 4059243;-204796384096310193656494\
    145575 -103 4059241;-471130611920392739818516751493 -103 4059236;-108511594423241615626506\
    2822659 -103 4059208;1165537852401532594674877164655 -103 4059203;-524324940313955994161 -\
    77 3995755;7219965433231396912561 -77 3995753;18082231620120517139 -76 3995748;13799405142\
    78168316781 -77 3995683;-6216220640602364257197 -76 3991659;9057585351050131151963 -76 399\
    1657;14478928383101528280675 -77 3991652;2451760317160320040365 -77 3991587;15623491900791\
    5001247 -77 3143787;5054590160358727008751 -77 3143785;262244299209402462347 -72 3143782;-\
    573583584339406666857 -77 3143781;-3066179268920110753331 -77 3143780;-1570614253592605872\
    2909123 -93 3143720;249965649022483412698649370769 -101 3143719;3117463319835233193215 -7\
    6 3143715;1321290383344795747110205988811 -104 3143714;-6331626343110882819731 -76 3139691\
    \x3b-198979664429358451277 -75 3139689;-1375392920059893685219 -76 3139687;127103287307251\
    5683483 -76 3139686;4848698841491631080969 -77 3139685;-4308326035479321918245 -76 3139684\
    \x3b784382611470900746525 -76 3139619;-1611418839532570654253 -76 3012715;6818340791821873\
    165923 -77 3012713;7564684690049559485979 -77 3012710;7323225719557324526113 -77 3012709;-\
    2521163939043397449439 -77 3012708;878884713527801276065 -76 3012675;14634066826551165800\
    9 -74 3012643;-33230866242372055981657 -77 3008619;-26363829836581051551707 -77 3008617;-5\
    49442183805517975907 -73 3008614;3873304461462201881671 -75 3008613;-280628726511916981656\
    55 -77 3008612;-25530688734040525454643 -77 3008547;245944876533286341665584635281 -101 10\
    46567;1321290383344795747110205988811 -104 1046562;4522265787836025944831 -76 270221433047\
    61408;-6894113519817077534737 -77 27022143304761352;10501592658751936488921 -77 2702214330\
    4761345;12476955872344820395621 -77 27022143300567048;-1727375960083033706947 -74 27022143\
    300567041;4696983500879548373401 -76 27022143296372800;-531896120022736932281 -75 27022143\
    296372744;-11300750038113931047361 -77 27022143296372737"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 30 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ)
    orbit (30 : Fin 265) 30 235 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (30 : Fin 265)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (30 : Fin 265) 30 64 171 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (30 : Fin
      265) 94 64 107 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (30 : Fin
      265) 158 64 43 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq]

theorem grouped : RunCollect.replayCollect (fun i j => decide (i ≤ j)) routed = groupedRows := by
  rw [routedMatch]
  checked_rfl

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys groupedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 30 1 (by decide)
  rw [← hsource]
  have h := replayExpand_collect orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch)

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 30 1 (by decide)
  rw [← hsource]
  have h := replayExpand_sameKeys orbitKeys (fun i j => decide (i ≤ j)) routed
  rw [grouped] at h
  exact h.trans (RunCollect.replaySameKeys_collect _ _ _ rowsMatch)

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows030Count001
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource330UpperRows031Count001



open ReplayOrbitCoefficients.Generated.UpperBlock330

/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock330.termSlice 31 1 (by decide)

/-- The indexed rational coefficient entries of local input slice 000. -/
noncomputable def part000 : List (ℕ × ℚ) := packedIndices% "12360298190694557987759604167\
    71 -103 4056;-411646440238032353190636420981 -102 4057;-556221337929466405090146448709 -10\
    3 4058;4571847620922616250791 -76 4059;-2351082603065139153951 -74 4060;976653462032360326\
    6989 -77 4061;-8553183557124492663287 -77 4062;-1461499911996433171817 -77 4063;9690144536\
    689447972705 -77 4064;14504493394584114600863 -77 4065;1833392794441162680059 -75 4066;785\
    748203462658388393 -77 4067;-3362869732512957366067 -77 4068;14856807687316223712985 -77 4\
    069;501465971563136051299 -77 4070;3933296352105175675583 -77 4071;-487288606138343345292\
    1 -77 4072;6241481980742781699105 -77 4073;4943918015272023914983 -76 4074;-87380160188330\
    97752239 -77 4075;930065521739669995333 -76 4076;-3540836447897836556777 -77 4077;56015925\
    67469688421483 -77 4078;2602479793663244900469 -77 4079;1537274397087309956077 -75 4080;-3\
    537140132109987583197 -76 4081;-6161991172816409019807 -77 4082;6268036014640740145307 -7\
    6 4083;1627307674800545084737 -77 4084;-807824911570323512695 -75 4085;-732237648276426928\
    4315 -77 4086;3631643189193754785473 -77 4087;10015180510563446198043 -77 4088;32899204405\
    97718286525 -77 4089;-3138357462313957287313 -75 4090;1753403538653150878465 -77 4091;-354\
    6990589235213403483 -76 4092;7447017205851869217 -74 4093;-597284770054011192233 -76 4094;\
    -17368622782961605301089 -77 4095;-5644130130943400540941 -77 4096;-1274843105596157922859\
    9 -76 4097;930947931198338927797 -74 4098;-234668563711114009735 -76 4099;6446331212069808\
    629427 -77 4100;-1612100487904517231127 -77 4101;-3289899245269967894331 -75 4102;-5763724\
    534937057705153 -76 4103;-159648390220823190281 -74 4104;-8912377669887358973483 -77 4105;\
    -498446132688280030303 -77 4106;1111065257978711988187 -75 4107;-8168028549053855569367 -7\
    7 4108;-2830931808879755340187 -77 4109;-736855946996121666757 -74 4110;208727786040245270\
    5465 -75 4111;-287006549318490471809 -76 4112;7012505343232828404739 -77 4113;-36159683022\
    00091364337 -77 4114;-8147717231120273050013 -77 4115;-2913533022957131793815 -75 4116;449\
    563047281751427353 -75 4117;134084201646172502543 -75 4118;116335183225415139345 -75 4119"

theorem part000_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (31 : Fin 265) 31 64 (by decide) = part000 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (31 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (31 : Fin 265)) 81129638414606681695789005144064 true
    31 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 064. -/
noncomputable def part064 : List (ℕ × ℚ) := packedIndices% "924709458126906978637 -77 412\
    0;5603996485190790947299 -76 4121;6026652110110813662495 -77 4122;6978461308925361887917 -\
    77 4123;1395565022480005218245 -76 4124;2523310277848050673692339429 -99 4125;333398365896\
    751174042875134197 -101 4126;873932057337291980538318620793 -103 4127;82374179578666857696\
    1758668495 -103 4128;-158998885589241325885977061635 -100 4129;435383981200130415618558079\
    505 -102 4130;1711797052496749993823161214817 -103 4131;193049233487601819017 -75 4132;-45\
    78657487895532992727 -77 4133;-1912708334382884749381 -77 4134;-252089227405413967725 -75 \
    4135;4007480490281112400367 -77 4136;313474983860655629645 -76 4137;-59429591566962385495\
    9 -74 4138;328183707151831428933 -75 4139;843797817552748808559 -75 4140;12343176626667172\
    102191 -77 4141;5833833730325319461291 -77 4142;5548743577073534090361 -77 4143;-579288852\
    65563267577 -74 4144;-366416197998285817061 -74 4145;6910950733890058286387 -77 4146;-8339\
    36235578259408553 -74 4147;983353340912874852319 -75 4148;1207295198484908614031 -77 4149;\
    -1370878244112105035891 -77 4150;975070037989316786479 -77 4151;6397271258672229273299 -7\
    7 4152;951871336915786950051 -75 4153;609814175930863074683 -77 4154;-12265737615489497755\
    87 -76 4155;-3732603948660819711487 -77 4156;-2446849525996174440347 -76 4157;-48645197750\
    24606981979 -76 4158;-5226616957307235103129 -77 4159;3011706666071279502817 -76 4160;-684\
    0517244070014285345 -75 4161;8163204765841152027245 -77 4162;2221747041617582310257 -75 41\
    63;6295584099090134816133 -77 4164;-3165384850025754476475 -75 4165;267637186701054885099 \
    -77 4166;-4246610258069152190735 -76 4167;521172257050277170075 -75 4168;18564418122732647\
    72931 -76 4169;3419163110138317835405 -75 4170;15719256665261968018837 -77 4171;-432829015\
    8952402778783 -77 4172;-1750945033327820648815 -76 4173;627200985728165155233 -77 4174;384\
    647976571952593108260069445 -103 4175;-151858275822390248308640632315 -101 4176;-186288703\
    534979344606319476629 -101 4177;-161900903866324564078206742209 -103 4178;-822678504025816\
    644509425269827 -103 4179;-623174854944831228008811725957 -103 4180;7265181513925411019267\
    42841263 -103 4181;188674094591370482235 -74 4182;2475983652207918549683 -77 4183"

theorem part064_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (31 : Fin 265) 95 64 (by decide) = part064 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (31 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (31 : Fin 265)) 81129638414606681695789005144064 true
    95 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 128. -/
noncomputable def part128 : List (ℕ × ℚ) := packedIndices% "2364208552584538113563 -77 41\
    84;550600858706853975535 -75 4185;1797101708876884297295 -75 4186;1896640748285604886377 -\
    76 4187;9207535365722327171589 -77 4188;-233280893566279954791 -74 4189;403273159535029144\
    0613 -77 4190;455141365531713821089 -73 4191;4139486194644796003045 -75 4192;1430018039718\
    9787012011 -77 4193;2359563087493576626331 -76 4194;5909486341466355605513 -77 4195;124243\
    81335295435834345 -76 4196;338267907148653779993 -77 4197;770933881943790417825 -75 4198;-\
    837850784010902916057 -76 4199;773724666100254871469 -76 4200;5767120951846640239591 -77 4\
    201;785306990026843737511 -77 4202;867324769539199340933 -77 4203;201952684563504011325 -7\
    3 4204;951695444434310288915 -74 4205;5133530831245441903361 -77 4206;-1901571811989226728\
    5873 -77 4207;8793514270794132234201 -76 4208;-5083398644981318426719 -77 4209;99691229757\
    27054276453 -77 4210;8183843992713920307533 -77 4211;13858312866462914651775 -77 4212;-403\
    6662481504345978519 -77 4213;479611107495184843929 -76 4214;-1102226392419157830879 -75 42\
    15;-864714010909046656603 -77 4216;3041339710081267434427 -76 4217;1355372816236391750953 \
    -76 4218;1002397977898527424683 -74 4219;476492910133010944897 -76 4220;-47662408561299168\
    019 -74 4221;-775093507150537528027 -75 4222;4988977585345097175465 -76 4223;5063446861996\
    0004101 -72 4224;2794251227246868849509 -75 4225;-12922845924972667914001 -77 4226;8150875\
    379836101484893 -75 4227;26669560433137201486633 -77 4228;-108229855065830962789 -77 4229;\
    -632582716082807827663 -74 4230;-3516512481530895819167 -76 4231;1092461335966827077365 -7\
    6 4232;6088068905947385174763 -77 4233;-1893585481878772121303 -77 4234;276408235016733599\
    5755 -77 4235;2739779959045327472385 -77 4236;-475655678138435655113 -75 4237;823739691272\
    4837368273 -77 4238;2303585427461074409129 -76 4239;11621504179901901804701 -77 4240;34142\
    83325233542460419 -77 4241;1138994903875020086765 -76 4242;356524580179283806211 -75 4243;\
    1482770792601916325419 -75 4244;1048003742562769198323 -77 4245;3480618250075206969457 -7\
    7 4246;-231568383346717351841 -74 4247"

theorem part128_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (31 : Fin 265) 159 64 (by decide) = part128 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (31 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (31 : Fin 265)) 81129638414606681695789005144064 true
    159 64 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The indexed rational coefficient entries of local input slice 192. -/
noncomputable def part192 : List (ℕ × ℚ) := packedIndices% "1695110534536029283103 -76 4248;1\
    323272485487296222451 -75 4249;7340010612620288523639 -77 4250;-2194447312731900469579 -77 425\
    1;1749578564663796508495 -77 4252;2446049424239827580983 -76 4253;6130046987961336446876187264\
    3 -100 4254;-344693726076181269104220505721 -103 4255;-1764768044167591465847128520665 -103 42\
    56;946104865523341674127675227239 -103 4257;-539948812679031450136023386535 -102 4258;73321458\
    501208488136112172401 -103 4259;-730757306053642981297647666765 -103 4260;-2979342748482758439\
    14485494297 -102 4261;3429134959006434850719 -77 4262;165759289717460517849 -76 4263;-46932472\
    0680942086039 -75 4264;652373196062985589945 -77 4265;1917616886830842900553 -75 4266;-8714331\
    6082344411283 -72 4267;2689555999525557907777 -77 4268;-1298977984790596045427 -76 4269;-11642\
    59160364810879915 -77 4270;-1583686771215222076043 -77 4271;-4345842284595451768069 -76 4272;-\
    5013142329084893612989 -76 4273;3038052413645701666789 -76 4274;5324237586537022621165 -77 427\
    5;-475196326776065689811 -74 4276;-429967582693846979733 -76 4277;1050836077173406228661 -77 4\
    278;-544570028938247825701 -77 4279;2311736077215804795797 -77 4280;-74517582927936907049 -76 \
    4281;-409539328652275201065 -77 4282;1916097632100438996223 -77 4283;3071339446279136671257 -7\
    7 4284;884251005962344639235 -77 4285;510840265356332710727 -75 4286;896305521100092646999 -7\
    7 4287;-2319423568486649315797 -77 4288;-1221616016869701224015 -75 4289"

theorem part192_eq : orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (31 : Fin 265) 223 42 (by decide) = part192 := by
  refine (StreamRow.read_slice ReplaySquareRows.Block330.matrixQ orbit (31 : Fin 265)
    (ReplaySquareRows.Block330.matrixRow (31 : Fin 265)) 81129638414606681695789005144064 true
    223 42 (by decide) (fun _ => rfl)).trans ?_
  checked_rfl

/-- The stored values for the weighted rows selected by the route table. -/
noncomputable def routedRows : List (ℕ × ℚ) := part000 ++ part064 ++ part128 ++ part192

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "884251005962344639235 -77 16711020;30\
    71339446279136671257 -77 16711019;-409539328652275201065 -77 16710987;-7451758292793690704\
    9 -76 16710892;2311736077215804795797 -77 16710891;-1221616016869701224015 -75 16710827;-2\
    319423568486649315797 -77 16710732;896305521100092646999 -77 16710731;51084026535633271072\
    7 -75 16710699;1916097632100438996223 -77 16710667;5324237586537022621165 -77 16709996;303\
    8052413645701666789 -76 16709995;-5013142329084893612989 -76 16709963;-4345842284595451768\
    069 -76 16709868;-1583686771215222076043 -77 16709867;-544570028938247825701 -77 16709803;\
    1050836077173406228661 -77 16709708;-429967582693846979733 -76 16709707;-47519632677606568\
    9811 -74 16709675;-87143316082344411283 -72 16708972;1917616886830842900553 -75 16708971;-\
    3041558043088579224071 -77 16708779;-566609347536567763789 -75 16708684;191209092454124773\
    703 -72 16708683;652373196062985589945 -77 16708619;-539948812679031450136023386535 -102 1\
    6707948;946104865523341674127675227239 -103 16707947;-2360636593864143153676099509259 -10\
    3 16707755;-537725516064912125200934086243 -102 16707660;563725217538115403886207153545 -1\
    03 16707659;1323272485487296222451 -75 16250285;10050756245093072025545 -77 16250221;88425\
    1005962344639235 -77 16250220;9154018866441671540111 -77 16250219;2446049424239827580983 -\
    76 16250189;-1316940833992299560053 -75 16250187;1749578564663796508495 -77 16250093;-2319\
    423568486649315797 -77 16250092;1849291341366114536793 -77 16250091;-219444731273190046957\
    9 -77 16250061;2515636221153387560093 -75 16250059;-231568383346717351841 -74 16250029;-48\
    18444898328906524581 -77 16250027;1048003742562769198323 -77 16249997;47961110749518484392\
    9 -76 16249995;3480618250075206969457 -77 16249933;-74517582927936907049 -76 16249932;-862\
    463202144270591361 -76 16249931;1695110534536029283103 -76 16249869;262845905297848084905 \
    -75 16249867;1482770792601916325419 -75 16249165;11621504179901901804701 -77 16249162;7369\
    920579120901025459 -76 16249069;1050836077173406228661 -77 16249068;732390882732622634806\
    7 -77 16249067;-417278829936943991575 -75 16249066;5324237586537022621165 -77 16249064;591\
    5783342219916950495 -75 16249063;1138994903875020086765 -76 16249034;616755236151852875796\
    5 -77 16249031;-475655678138435655113 -75 16248973;5133530831245441903361 -77 16248971;230\
    3585427461074409129 -76 16248970;-29042002778062054511851 -77 16248967;8237396912724837368\
    273 -77 16248906;-4345842284595451768069 -76 16248904;6029876784259260235277 -77 16248903;\
    6088068905947385174763 -77 16184749;-69267405740745523987 -73 16184685;-871433160823444112\
    83 -72 16184684;13437588499170011841803 -77 16184683;2739779959045327472385 -77 16184653;2\
    066983792651253301285 -77 16184651;2764082350167335995755 -77 16184557;-129897798479059604\
    5427 -76 16184556;1778440384532378624355 -76 16184555;-3516512481530895819167 -76 16184493\
    \x3b-1776500225372787088135 -76 16184491;-108229855065830962789 -77 16184461;7709338819437\
    90417825 -75 16184459;-632582716082807827663 -74 16184397;165759289717460517849 -76 161843\
    96;470925358269386078839 -74 16184395;1092461335966827077365 -76 16184333;2199822528263495\
    332883 -77 16184331;26669560433137201486633 -77 16183629;2794251227246868849509 -75 161836\
    26;1629843817158942512993064422887 -102 16183533;-730757306053642981297647666765 -103 1618\
    3532;469900373700531707042121739633 -103 16183531;-8203719749985514661339 -77 16183530;-53\
    9948812679031450136023386535 -102 16183528;1905773726973817072905687792743 -103 16183527;-\
    775093507150537528027 -75 16183437;455141365531713821089 -73 16183435;5063446861996000410\
    1 -72 16183434;-653583179902410892742766557145 -103 16183431;4988977585345097175465 -76 16\
    183370;-344693726076181269104220505721 -103 16183368;95129474402221582049819609347 -100 16\
    183367;951871336915786950051 -75 15725932;6397271258672229273299 -77 15725931;-37326039486\
    60819711487 -77 15725804;-1226573761548949775587 -76 15725803;609814175930863074683 -77 15\
    725771;-1370878244112105035891 -77 15725739;1207295198484908614031 -77 15725644;9833533409\
    12874852319 -75 15725643;975070037989316786479 -77 15725579;-833936235578259408553 -74 157\
    24780;6910950733890058286387 -77 15724779;-57928885265563267577 -74 15724776;5548743577073\
    534090361 -77 15724775;-366416197998285817061 -74 15724743;5833833730325319461291 -77 1572\
    4711;12343176626667172102191 -77 15724616;843797817552748808559 -75 15724615;3134749838606\
    55629645 -76 15660396;4007480490281112400367 -77 15660395;328183707151831428933 -75 156602\
    68;-594295915669623854959 -74 15660267;-1912708334382884749381 -77 15660203;-4578657487895\
    532992727 -77 15660108;193049233487601819017 -75 15660107;-252089227405413967725 -75 15660\
    043;1711797052496749993823161214817 -103 15659244;435383981200130415618558079505 -102 1565\
    9243;-158998885589241325885977061635 -100 15659240;823741795786668576961758668495 -103 156\
    59239;873932057337291980538318620793 -103 15659175;333398365896751174042875134197 -101 156\
    59080;2523310277848050673692339429 -99 15659079;1512925849974707761819 -76 8124716;1749578\
    564663796508495 -77 8124715;1896640748285604886377 -76 8124714;1560187097182090259873 -74 \
    8124713;-47662408561299168019 -74 8124652;476492910133010944897 -76 8124651;10050756245093\
    072025545 -77 8124649;3041339710081267434427 -76 8124647;3506544026495213351005 -76 812461\
    7;1002397977898527424683 -74 8124615;2475983652207918549683 -77 8124554;255739649929373305\
    6203 -77 8124553;479611107495184843929 -76 8124551;511661485810799298835 -77 8124521;-1102\
    226392419157830879 -75 8124519;3480618250075206969457 -77 8124489;-4036662481504345978519 \
    -77 8124487;2796312251949737234173 -76 8124457;-864714010909046656603 -77 8124455;11245464\
    05248117937214436497327 -103 8122668;356524580179283806211 -75 8122667;-822678504025816644\
    509425269827 -103 8122666;618005039618143697474827227455 -103 8122665;13858312866462914651\
    775 -77 8122604;8183843992713920307533 -77 8122603;-417278829936943991575 -75 8122601;8793\
    514270794132234201 -76 8122599;-470301546743147636008850556037 -103 8122569;99691229757270\
    54276453 -77 8122567;-151858275822390248308640632315 -101 8122506;256965127711872386901343\
    182917 -103 8122505;5133530831245441903361 -77 8122503;-108993202953045790698260266901 -10\
    1 8122473;-19015718119892267285873 -77 8122471;8237396912724837368273 -77 8122441;95169544\
    4434310288915 -74 8122439;1683490472386746313809 -76 8059180;2764082350167335995755 -77 80\
    59179;-1750945033327820648815 -76 8059178;439944686748745598995 -75 8059177;20195268456350\
    4011325 -73 8059116;867324769539199340933 -77 8059115;-69267405740745523987 -73 8059113;57\
    67120951846640239591 -77 8059111;1856441812273264772931 -76 8059018;197645917313527771751\
    1 -77 8059017;770933881943790417825 -75 8059015;3321813738745739851643 -76 8058985;-837850\
    784010902916057 -76 8058983;-632582716082807827663 -74 8058953;338267907148653779993 -77 8\
    058951;17904179337195622173567 -77 8058921;773724666100254871469 -76 8058919;1817633991699\
    8897105163 -77 8057132;8150875379836101484893 -75 8057131;267637186701054885099 -77 805713\
    0;17472589008077610214169 -77 8057129;12424381335295435834345 -76 8057068;5909486341466355\
    605513 -77 8057067;-8203719749985514661339 -77 8057065;14300180397189787012011 -77 8057063\
    \x3b3011706666071279502817 -76 8056970;-6414706789325682038033 -76 8056969;455141365531713\
    821089 -73 8056967;9783507761679872158477 -77 8056937;4139486194644796003045 -75 8056935;4\
    988977585345097175465 -76 8056905;4032731595350291440613 -77 8056903;139556502248000521824\
    5 -76 7338283;5603996485190790947299 -76 7338281;-3732603948660819711487 -77 7338220;-6997\
    43984444748672709 -77 7338219;2329143137677132987255 -75 7338217;951871336915786950051 -7\
    5 7338216;8206225884617837735671 -76 7338215;6978461308925361887917 -77 7338185;-119436156\
    73324966074569 -77 7338183;116335183225415139345 -75 7338153;-4346627363438187160103 -76 7\
    338151;449563047281751427353 -75 7338121;-807824911570323512695 -75 7338119;13408420164617\
    2502543 -75 7338057;1207295198484908614031 -77 7338056;5560721038452044494013 -77 7338055;\
    924709458126906978637 -77 7338025;287919576698941973247 -73 7338023;-291353302295713179381\
    5 -75 7336235;7012505343232828404739 -77 7336233;-833936235578259408553 -74 7336172;194470\
    22763171538577001 -77 7336171;-10690248566420066530731 -77 7336169;-57928885265563267577 -\
    74 7336168;11697841165422773914669 -77 7336167;-8147717231120273050013 -77 7336137;-909332\
    0756802695556295 -77 7336135;-287006549318490471809 -76 7336105;263634797624642636305 -72 \
    7336103;-736855946996121666757 -74 7336073;5601592567469688421483 -77 7336071;208727786040\
    2452705465 -75 7336009;12343176626667172102191 -77 7336008;-165645177686841322541 -77 7336\
    007;-2830931808879755340187 -77 7272747;1111065257978711988187 -75 7272745;328183707151831\
    428933 -75 7272684;-1447118140938825424503 -76 7272683;-8453022283943476660803 -76 7272681\
    \x3b313474983860655629645 -76 7272680;13895316520825160230333 -77 7272679;-891237766988735\
    8973483 -77 7272617;-3392797197883159101151 -76 7272615;-5763724534937057705153 -76 727258\
    5;3933296352105175675583 -77 7272583;-159648390220823190281 -74 7272521;-45786574878955329\
    92727 -77 7272520;1273662905513543327367 -77 7272519;-498446132688280030303 -77 7272489;52\
    33125071121125828205 -77 7272487;-3289899245269967894331 -75 7270699;-23466856371111400973\
    5 -76 7270697;1711797052496749993823161214817 -103 7270636;933895724481259906692700779025 \
    -102 7270635;-2487485110208737298597 -76 7270633;-158998885589241325885977061635 -100 7270\
    632;1315889426589596346153578440399 -103 7270631;-12748431055961579228599 -76 7270569;1524\
    226649190327154773654177913 -103 7270567;7447017205851869217 -74 7270537;-8553183557124492\
    663287 -77 7270535;-17368622782961605301089 -77 7270473;333398365896751174042875134197 -10\
    1 7270472;-76365931053084152638094021403 -99 7270471;-233280893566279954791 -74 4061451;18\
    96640748285604886377 -76 4061449;1797101708876884297295 -75 4061448;920753536572232717158\
    9 -77 4061384;2475983652207918549683 -77 4061289;188674094591370482235 -74 4061288;2364208\
    552584538113563 -77 4061256;550600858706853975535 -75 4061224;7265181513925411019267428412\
    63 -103 4059243;-151858275822390248308640632315 -101 4059241;38464797657195259310826006944\
    5 -103 4059240;-822678504025816644509425269827 -103 4059236;-16190090386632456407820674220\
    9 -103 4059235;-186288703534979344606319476629 -101 4059208;-62317485494483122800881172595\
    7 -103 4059203;627200985728165155233 -77 3995915;-1750945033327820648815 -76 3995913;-4328\
    290158952402778783 -77 3995912;1856441812273264772931 -76 3995753;521172257050277170075 -7\
    5 3995752;29395909105815239360457 -77 3995688;-4246610258069152190735 -76 3991819;26763718\
    6701054885099 -77 3991817;6295584099090134816133 -77 3991816;3011706666071279502817 -76 39\
    91657;-4864519775024606981979 -76 3991656;8163204765841152027245 -77 3991592;1395565022480\
    005218245 -76 3143947;-411646440238032353190636420981 -102 3143945;19881854950317494062453\
    99933443 -103 3143944;1753403538653150878465 -77 3143883;537319873232099666203296860859 -1\
    03 3143880;-3138357462313957287313 -75 3143879;10015180510563446198043 -77 3143878;1163351\
    83225415139345 -75 3143848;-7322376482764269284315 -77 3143846;449563047281751427353 -75 3\
    143784;-807824911570323512695 -75 3143782;1461046264711596988809 -77 3143720;3631643189193\
    754785473 -77 3143719;1627307674800545084737 -77 3143718;-2913533022957131793815 -75 31398\
    51;7012505343232828404739 -77 3139848;-8147717231120273050013 -77 3139816;6268036014640740\
    145307 -76 3139787;-10690248566420066530731 -77 3139784;-6161991172816409019807 -77 313978\
    3;1537274397087309956077 -75 3139782;-287006549318490471809 -76 3139752;260247979366324490\
    0469 -77 3139750;-736855946996121666757 -74 3139688;5601592567469688421483 -77 3139686;208\
    7277860402452705465 -75 3139624;-3540836447897836556777 -77 3139622;-283093180887975534018\
    7 -77 3012875;1111065257978711988187 -75 3012872;930065521739669995333 -76 3012811;-845302\
    2283943476660803 -76 3012808;4943918015272023914983 -76 3012806;-8912377669887358973483 -7\
    7 3012776;-4872886061383433452921 -77 3012774;-5763724534937057705153 -76 3012712;39332963\
    52105175675583 -77 3012710;-498446132688280030303 -77 3012680;6241481980742781699105 -77 3\
    012678;-159648390220823190281 -74 3012648;501465971563136051299 -77 3012646;-3289899245269\
    967894331 -75 3008779;-234668563711114009735 -76 3008776;14856807687316223712985 -77 30087\
    15;-2487485110208737298597 -76 3008712;1833392794441162680059 -75 3008710;-127484310559615\
    79228599 -76 3008680;9690144536689447972705 -77 3008678;7447017205851869217 -74 3008616;-8\
    553183557124492663287 -77 3008614;-17368622782961605301089 -77 3008552;-235108260306513915\
    3951 -74 3008550;-1379514218405531111471419290671 -103 1046727;123602981906945579877596041\
    6771 -103 1046726;1808019853883116754455 -75 27022143573196864;-3165384850025754476475 -7\
    5 27022143573196801;14504493394584114600863 -77 27022143571100160;930947931198338927797 -7\
    4 27022143571099656;2221747041617582310257 -75 27022143571099649;-1461499911996433171817 -\
    77 27022143503991296;-5644130130943400540941 -77 27022143503990792;-684051724407001428534\
    5 -75 27022143503990785;-597284770054011192233 -76 27022143304761856;976653462032360326698\
    9 -77 27022143304761408;-5226616957307235103129 -77 27022143304761345;45718476209226162507\
    91 -76 27022143302664704;-3546990589235213403483 -76 27022143302664200;-244684952599617444\
    0347 -76 27022143302664193"

/-- The weighted rows selected by the route table for this certificate slice. -/
noncomputable def routed : List (ℕ × ℚ) := routedSlice 31 1 (by decide)

theorem routedMatch : routed = routedRows := by
  have hrow : routed = orbitRowSlice (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ)
    orbit (31 : Fin 265) 31 234 (by decide) :=
    UpperOrbit.upperOrbitTermsSlice_one ReplaySquareRows.Block330.matrixQ orbit (31 : Fin 265)
  rw [hrow, orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit
    (31 : Fin 265) 31 64 170 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (31 : Fin
      265) 95 64 106 (by decide),
    orbitRowSlice_append (UpperOrbit.weighted ReplaySquareRows.Block330.matrixQ) orbit (31 : Fin
      265) 159 64 42 (by decide)]
  simp only [routedRows, Nat.reduceAdd, List.append_assoc, part000_eq, part064_eq,
    part128_eq, part192_eq]

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p)
    (expandOrbitTerms orbitKeys routedRows) = rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 31 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replayCoefficientsEq_collect _ _ _ rowsMatch

theorem keysMatch : ReplaySameKeys source rows := by
  have hsource : expandOrbitTerms orbitKeys routed = source :=
    expand_routedSlice 31 1 (by decide)
  rw [← hsource, routedMatch]
  exact RunCollect.replaySameKeys_collect _ _ _ rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource330UpperRows031Count001
end
end
end
