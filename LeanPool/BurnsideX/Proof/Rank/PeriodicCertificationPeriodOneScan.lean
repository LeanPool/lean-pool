/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicCertificationBoundaryExtension
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationSmallOriginalRows
public import LeanPool.BurnsideX.Proof.Semicanonical.PeriodicSignedSourceCuts
public import LeanPool.BurnsideX.Proof.Semicanonical.PeriodicPhysicalRightColumn
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationPartialWindow

/-! # The actual covered period-one scan contradiction -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r J : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {E : Fin J → Fin J → Prop} [DecidableRel E]
    {lengths : Fin J → ℕ} {cores : Fin J → List (Fin m × Bool)}
    {coreRoots : Fin J → FreeGroup (Fin m)}
    {words : Finset (Fin J) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin J) → Fin J → List (Fin m × Bool)}
    {sideCores : Fin J → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin J → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n r J A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hNarrow : ∀ p : Fin J, (familyOcc ∅ p).2.1.length ≤ (n - 123) * lengths p)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r J E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    {cost : Fin J → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n J lengths signedOcc cost)
    {start t : ℕ} {hstart : start + 1 < J} {own : Bool}
    {g : ℕ → Bool} {mask : Finset (Fin J)} {T : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r J lengths words signedOcc signedRoots
      start t hstart own
      (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0) g mask T)

include hm hn hbound hr hprev hFamily hNarrow hSigned hTables hScan

theorem rank_period_one_scan_false_of_five_original_starts
    (a : FreeGroup (Fin m)) (P Q : List (Fin m × Bool)) (N : ℕ)
    (hword : A.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (ha : 0 < a.toWord.length) (w₀ w₁ w₂ w₃ w₄ : Fin J)
    (b : FreeGroup (Fin m)) (U : List (Fin m × Bool))
    (hr₀ : familyRoots ∅ w₀ = b) (hr₁ : familyRoots ∅ w₁ = b)
    (hr₂ : familyRoots ∅ w₂ = b) (hr₃ : familyRoots ∅ w₃ = b) (hr₄ : familyRoots ∅ w₄ = b)
    (hb₀ : (familyOcc ∅ w₀).2.1 = U) (hb₁ : (familyOcc ∅ w₁).2.1 = U)
    (hb₂ : (familyOcc ∅ w₂).2.1 = U) (hb₃ : (familyOcc ∅ w₃).2.1 = U)
    (hp₁ : (familyOcc ∅ w₁).1.length = (familyOcc ∅ w₀).1.length + a.toWord.length)
    (hp₂ : (familyOcc ∅ w₂).1.length = (familyOcc ∅ w₁).1.length + a.toWord.length)
    (hp₃ : (familyOcc ∅ w₃).1.length = (familyOcc ∅ w₂).1.length + a.toWord.length)
    (hp₄ : (familyOcc ∅ w₄).1.length = (familyOcc ∅ w₃).1.length + a.toWord.length)
    (hv₁ : w₁.val = w₀.val + 1) (hv₂ : w₂.val = w₁.val + 1)
    (hv₃ : w₃.val = w₂.val + 1) (hv₄ : w₄.val = w₃.val + 1)
    (hscan₀ : start < w₀.val) (hscan₃ : w₃.val < start + t)
    (hleft : P.length < (familyOcc ∅ w₀).1.length)
    (hright : (familyOcc ∅ w₃).1.length + U.length < P.length + N * a.toWord.length)
    (hnext : (familyOcc ∅ w₄).1.length ≤ P.length + N * a.toWord.length) : False := by
  have hBound := hScan.end_bound
  have hcover (i j : Fin J) (hval : j.val = i.val + 1) : i ⋖ j := by
    rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
    omega
  have hRows₁ := rank_certification_eight_corners_of_physical_translates hm hn hbound hr hprev
    hFamily hNarrow hSigned hTables a P Q N hword
    (fun z => if z then w₁ else w₀) (fun z => if z then w₂ else w₁) (fun z => if z then w₃ else w₂)
    (by
      intro z
      cases z
      · exact hcover w₀ w₁ hv₁
      · exact hcover w₁ w₂ hv₂)
    (by
      intro z
      cases z
      · exact hcover w₁ w₂ hv₂
      · exact hcover w₂ w₃ hv₃)
    b b b U U
    (by
      intro z
      cases z
      · exact hr₀
      · exact hr₁)
    (by
      intro z
      cases z
      · exact hr₁
      · exact hr₂)
    (by
      intro z
      cases z
      · exact hr₂
      · exact hr₃)
    (by
      intro z
      cases z
      · exact hb₀
      · exact hb₁)
    (by
      intro z
      cases z
      · exact hb₁
      · exact hb₂)
    (by intro z; cases z <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega)
    (by intro z; cases z <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega)
    (by intro z; cases z <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega)
    hp₁ hp₂ hp₃
  have hRows₂ := rank_certification_eight_corners_of_physical_translates hm hn hbound hr hprev
    hFamily hNarrow hSigned hTables a P Q N hword
    (fun z => if z then w₂ else w₁) (fun z => if z then w₃ else w₂) (fun z => if z then w₄ else w₃)
    (by
      intro z
      cases z
      · exact hcover w₁ w₂ hv₂
      · exact hcover w₂ w₃ hv₃)
    (by
      intro z
      cases z
      · exact hcover w₂ w₃ hv₃
      · exact hcover w₃ w₄ hv₄)
    b b b U U
    (by
      intro z
      cases z
      · exact hr₁
      · exact hr₂)
    (by
      intro z
      cases z
      · exact hr₂
      · exact hr₃)
    (by
      intro z
      cases z
      · exact hr₃
      · exact hr₄)
    (by
      intro z
      cases z
      · exact hb₁
      · exact hb₂)
    (by
      intro z
      cases z
      · exact hb₂
      · exact hb₃)
    (by intro z; cases z <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega)
    (by intro z; cases z <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega)
    (by intro z; cases z <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega)
    hp₂ hp₃ hp₄
  simp only [Bool.false_eq_true, ite_false, ite_true] at hRows₁ hRows₂
  have hRightColumn := rank_certification_right_column_of_physical_translates hm hn hbound hr hprev
    hFamily hNarrow hSigned hTables a P Q N hword
    (fun z => if z then w₁ else w₀) (fun z => if z then w₂ else w₁)
    (by
      intro z
      cases z
      · exact hcover w₀ w₁ hv₁
      · exact hcover w₁ w₂ hv₂)
    b b U (by
      intro z
      cases z
      · exact hr₀
      · exact hr₁)
    (by
      intro z
      cases z
      · exact hr₁
      · exact hr₂) (by
      intro z
      cases z
      · exact hb₀
      · exact hb₁)
    (by intro z; cases z <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega)
    (by intro z; cases z <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega)
    (by intro z; cases z <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega)
    hp₁ hp₂
  have hthree : w₀.val + 3 = w₃.val := by
    rw [hv₃, hv₂, hv₁, Nat.add_assoc, Nat.add_assoc]
  apply integral_scan_false_of_absolute_period_one_rows hSigned hTables hScan
    ((Nat.le_add_right 30 461).trans hbound) w₀.val hscan₀ (hthree.trans_lt hscan₃)
  · intro _ _
    simpa only [Bool.false_eq_true, ite_false, ite_true, ← hv₁] using hRightColumn
  · intro q hlo hhi _ _ l o z
    have hcases : q = w₁.val ∨ q = w₂.val := by omega
    rcases hcases with rfl | rfl
    · simpa only [← hv₂] using hRows₁ l o z
    · simpa only [← hv₃] using hRows₂ l o z

/-- Four actual consecutive originals in a covered six-copy window cannot
lie strictly inside an actual certification scan. The small branch uses the
checked79 bound. Otherwise an actual predecessor, or the checked b78 next
extension at the boundary, supplies the fifth start for the actual cube rows. -/
theorem rank_certification_period_one_covered_scan_impossible
    (a : FreeGroup (Fin m)) (P Q : List (Fin m × Bool)) (N : ℕ) (hN : 6 ≤ N)
    (hword : (words ∅).toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (ha : a.toWord ≠ []) (first i₁ i₂ i₃ : Fin J) (b : FreeGroup (Fin m)) (U : List (Fin m × Bool))
    (hr₀ : familyRoots ∅ first = b) (hr₁ : familyRoots ∅ i₁ = b)
    (hr₂ : familyRoots ∅ i₂ = b) (hr₃ : familyRoots ∅ i₃ = b)
    (hb₀ : (familyOcc ∅ first).2.1 = U) (hb₁ : (familyOcc ∅ i₁).2.1 = U)
    (hb₂ : (familyOcc ∅ i₂).2.1 = U) (hb₃ : (familyOcc ∅ i₃).2.1 = U)
    (hp₁ : (familyOcc ∅ i₁).1.length = (familyOcc ∅ first).1.length + a.toWord.length)
    (hp₂ : (familyOcc ∅ i₂).1.length = (familyOcc ∅ i₁).1.length + a.toWord.length)
    (hp₃ : (familyOcc ∅ i₃).1.length = (familyOcc ∅ i₂).1.length + a.toWord.length)
    (hv₁ : i₁.val = first.val + 1) (hv₂ : i₂.val = first.val + 2) (hv₃ : i₃.val = first.val + 3)
    (hscan₀ : start < first.val) (hscan₃ : i₃.val < start + t)
    (hleft : P.length < (familyOcc ∅ first).1.length)
    (hright : (familyOcc ∅ i₃).1.length + (familyOcc ∅ i₃).2.1.length < P.length + N *
        a.toWord.length)
    (hOrigin : (familyOcc ∅ ⟨start, by omega⟩).1.length ≤ P.length)
    (hsharp : U.length < a.toWord.length + b.toWord.length) : False := by
  have hBound := hScan.end_bound
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr ha
  have hAword : A.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q := by
    simpa only [hFamily.source] using hword
  have hRightU : (familyOcc ∅ i₃).1.length + U.length < P.length + N * a.toWord.length := by
    simpa only [hb₃] using hright
  have hFirstRight : (familyOcc ∅ first).1.length + U.length < P.length + N * a.toWord.length := by
    rw [hb₃] at hright
    omega
  have hactive (i : Fin J) : i ∈ Finset.univ \ (∅ : Finset (Fin J)) := by simp
  have hCost (i : Fin J) (hroot : familyRoots ∅ i = b) (hbody : (familyOcc ∅ i).2.1 = U) :
      cost i false false false = (U.length : ℚ) / b.toWord.length := by
    have hrow := hTables.represents i false ∅ false false (by simp)
      (by intro j _; simp) (by intro j _; simp)
    have hs := ((hSigned.side ∅ i).unprocessed (by simp)).1
    have hlen := (hFamily.stage ∅).period_length i (hactive i)
    simp only [Bool.false_eq_true, ite_false, hs, hbody, ← hlen, hroot] at hrow
    exact hrow.symm
  by_cases hBig : 79 * b.toWord.length ≤ U.length
  · let q := (familyOcc ∅ first).1.length - P.length
    have hcut : (familyOcc ∅ first).1.length = P.length + q := by dsimp only [q]; omega
    by_cases hBefore : a.toWord.length < q
    · have hphase : q % a.toWord.length = (q - a.toWord.length) % a.toWord.length := by
        conv_lhs => rw [← Nat.sub_add_cancel hBefore.le]
        simp only [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
      obtain ⟨j, hjBody, hjRoot, _hjLength, hjPos⟩ :=
        exists_certification_original_label_at_periodic_position hm hn hbound hprev hFamily
          a P Q N hAword first hleft (by simpa only [hb₀] using hFirstRight)
          (q - a.toWord.length) (by omega) (by simp only [hb₀]; omega) hphase
      have hjLeft : P.length < (familyOcc ∅ j).1.length := by omega
      have hjRight : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
          P.length + N * a.toWord.length := by rw [hjBody, hb₀]; omega
      obtain ⟨period, hperiod, hindex₀, hindex₁, _hindex₂, _hMove⟩ :=
        certification_original_label_period_of_four_positioned_marks hm hn hbound hprev hFamily
          a P Q N hAword hapos j first i₁ i₂ (by omega) hp₁ hp₂
          hjBody.symm (hb₁.trans (hb₀.symm.trans hjBody.symm))
          (hb₂.trans (hb₀.symm.trans hjBody.symm)) hjLeft (by rw [hb₂]; omega)
      have hjIndex : first.val = j.val + 1 := by omega
      have hjScan : start < j.val := by
        have ho : (⟨start, by omega⟩ : Fin J) < j :=
          hFamily.ordered.lt_iff_lt.mp (hOrigin.trans_lt hjLeft)
        exact ho
      exact rank_period_one_scan_false_of_five_original_starts hm hn hbound hr hprev
        hFamily hNarrow hSigned hTables hScan a P Q N hAword hapos j first i₁ i₂ i₃ b U
        (hjRoot.trans hr₀) hr₀ hr₁ hr₂ hr₃ (hjBody.trans hb₀) hb₀ hb₁ hb₂
        (by omega) hp₁ hp₂ hp₃ hjIndex hv₁ (by omega) (by omega)
        hjScan (by omega) hjLeft (by rw [hb₃] at hright; omega) (by rw [hb₃] at hright; omega)
    · obtain ⟨next, hnextIndex, hnextRoot, _hnextPrefix, hnextPos, hnextFit⟩ :=
        exists_period_one_next_large_original_label_in_six_copies hm hn hbound hprev hFamily
          a P Q N hAword hapos hN first i₂ i₃ b hr₀ hleft
          (by simpa only [hb₀] using hFirstRight) (by simpa only [hb₀] using hBig)
          (by simpa only [hb₀] using hsharp) (by omega) (by omega) hp₃ (by omega)
      exact rank_period_one_scan_false_of_five_original_starts hm hn hbound hr hprev
        hFamily hNarrow hSigned hTables hScan a P Q N hAword hapos first i₁ i₂ i₃ next b U
        hr₀ hr₁ hr₂ hr₃ hnextRoot hb₀ hb₁ hb₂ hb₃ hp₁ hp₂ hp₃ hnextPos
        hv₁ (by omega) (by omega) hnextIndex hscan₀ hscan₃ hleft
        (by simpa only [hb₃] using hright) (by omega)
  · have hbPos : 0 < b.toWord.length := by
      have hb : b ^ n ∈ relators n r := by
        simpa only [hr₀] using (hFamily.stage ∅).relator first (hactive first)
      exact List.length_pos_iff.mpr (fun hz =>
        (root_properties_of_pow_mem_relators n r (by omega) hr b hb).1.ne_one
          (FreeGroup.toWord_eq_nil_iff.mp hz))
    have hsmall : (U.length : ℚ) / b.toWord.length < 79 := by
      apply (div_lt_iff₀ (Nat.cast_pos.mpr hbPos)).mpr
      exact_mod_cast (show U.length < 79 * b.toWord.length by omega)
    apply rank_certification_scan_false_of_three_small_original_rows hbound hTables hScan
        first.val hscan₀ (by omega)
    intro q hlo hhi
    have hcases : q = first.val ∨ q = i₁.val ∨ q = i₂.val := by omega
    rcases hcases with rfl | rfl | rfl
    · simpa only [hCost first hr₀ hb₀] using hsmall
    · simpa only [hCost i₁ hr₁ hb₁] using hsmall
    · simpa only [hCost i₂ hr₂ hb₂] using hsmall

end

end BurnsideX.Proof
