/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.CanonicalSetInterface
public import LeanPool.BurnsideX.Proof.Semicanonical.ForeignPowerPrefixExclusion
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerPreparedBaseCube

/-! # The original prefix power estimate at the actual reverse cut -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

variable (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
  (r : ℕ) (hr : 1 ≤ r)
  (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
  (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)

include hm hn hbound hr hprev in
theorem rank_prefix_small_interior_power_bound_via_actual_reverse_cut
    (_hnormal : RankNormalizationHypotheses m n (r + 1))
    (_hproducts : RankProductGeometryHypotheses m n (r + 1) triangles)
    (hset : RankCanonicalSetHypotheses m n (r + 1))
    (A a p₀ e₁ e₃ W p M₁ M₃ : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r + 1))
    (ha : a.toWord <+: A.toWord)
    (hboundary : RankPrefixBoundaryHypotheses m n r a p₀ e₁ e₃)
    (hwinner : IsRankWinnerOutput n (r + 1) (rankCanonicalForm n r a) W)
    (hframe : RankMaximalPrefixFrameHypotheses m a p₀ W p M₁ M₃)
    (b : FreeGroup (Fin m)) (hb : IsPrimitive b)
    (hnot : b ^ n ∉ (⋃ i ≤ r + 1, relators n i)) (N : ℕ)
    (hpower : (List.replicate N b.toWord).flatten <:+: M₃.toWord)
    (hcyclic : IsCyclicallyCanonical n r b) (hN : 15 ≤ N)
    (hinterior : ¬(∃ Lᵢ uᵢ Rᵢ : List (Fin m × Bool), Lᵢ ≠ [] ∧ Rᵢ ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (b ^ N) Lᵢ uᵢ Rᵢ ∧
      ∃ c : FreeGroup (Fin m), ∃ K : ℕ, c ^ n ∈ relators n (r + 1) ∧
        uᵢ <+: (List.replicate K c.toWord).flatten ∧ 78 * c.toWord.length ≤ uᵢ.length))
    (c : FreeGroup (Fin m)) (_hc : IsPrimitive c)
    (_hccyc : FreeGroup.IsCyclicallyReduced c.toWord)
    (hrel : c ^ n ∈ relators n (r + 1)) (hmarker : IsCyclicPowerSubword c b)
    (_hrank : 2 ≤ r) :
    N < 15 := by
  classical
  let C := rankCanonicalForm n r a
  have hprev' : ∀ i, i ≤ (r + 1) - 1 → RankConstructionHypotheses m n i triangles := by
    simpa only [Nat.add_sub_cancel] using hprev
  have hcores : ∀ i, i ≤ (r + 1) - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev' i hi).toRankCoreHypotheses
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hp₀A : p₀.toWord <:+: A.toWord :=
    ((show p₀.toWord <+: a.toWord from ⟨e₁.toWord, hboundary.left.symm⟩).trans ha).isInfix
  have hPBound := not_hasLargeRankPower_of_infix (hset.bounded A hA) hp₀A
  have hSourceSmall : ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 61) C := by
    have hCapBound := not_hasLargeRankPower_append_powerFreeModulo_cap m n hm hn hbound
      (r + 1) (by omega) hcores ((n : ℚ) / 2 + 46) p₀ e₃ C hboundary.output hPBound
      (by simpa only [Nat.add_sub_cancel] using (IsCanonicalTriangle.free hboundary.triangle).2.2)
    simpa only [show (n : ℚ) / 2 + 46 + 15 = (n : ℚ) / 2 + 61 by ring] using hCapBound
  obtain ⟨hCOld, hCMu, Ns, srcLengths, srcCores, srcCoreRoots, srcWords, srcOcc, srcRoots,
    srcLeft, srcRight, srcSideOcc, srcSideRoots, srcSigned, srcSignedRoots,
    srcSignedLeft, srcSignedRight, srcSideCores, srcSideCoreRoots, srcCost, srcInteracts,
    srcAllowedLeft, srcAllowedRight, srcMinimum, srcCorners, srcChoice, srcRun, hW⟩ :=
      (isRankWinnerOutput_iff n (r + 1) C W).mp hwinner
  let winnerMask := Finset.univ.filter (fun j : Fin Ns => srcChoice j.val = true)
  change W = srcWords winnerMask at hW
  have hSourceAtEmpty : ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 61) (srcWords ∅) := by
    rw [srcRun.family.source]
    exact hSourceSmall
  have hSourceCost (j : Fin Ns) : srcCost j false false false ≤ (n : ℚ) / 2 + 61 := by
    have hLength := (srcRun.signed.side ∅ j).length_le_of_no_large_rank_power
      ((Nat.succ_pos 490).trans_le hbound) (Nat.succ_pos r) ((n : ℚ) / 2 + 61) hSourceAtEmpty
    have hRow : ((srcSigned ∅ j).2.1.length : ℚ) / (srcLengths j : ℚ) = srcCost j false false
        false := by
      simpa using rank_certification_measure_of_choice srcRun.tables (fun _ => false) j
    rw [← hRow]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (srcRun.tables.period_pos j))).mpr hLength
  have hProcessedLong := rank_processed_sides_eligible_of_prefix_baseline srcRun.tables hbound
      hSourceCost winnerMask
  have hLaws := rank_winner_output_laws_succ m n hm hn hbound r hr triangles hprev
  obtain ⟨hWOld, hWBound, _⟩ := hLaws.output_properties C W hCOld hCMu hwinner
  have hWMu : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) W :=
    fun h => hWBound (h.mono_threshold (by linarith only [hnQ]))
  obtain ⟨Z, hWZ⟩ := hLaws.exists_output W hWOld hWMu
  obtain ⟨_, _, No, outLengths, outCores, outCoreRoots, outWords, outOcc, outRoots,
    outLeft, outRight, outSideOcc, outSideRoots, outSigned, outSignedRoots,
    outSignedLeft, outSignedRight, outSideCores, outSideCoreRoots, outCost, outInteracts,
    outAllowedLeft, outAllowedRight, outMinimum, outCorners, outChoice, outRun, _⟩ :=
      (isRankWinnerOutput_iff n (r + 1) W Z).mp hWZ
  obtain ⟨Kc, oldIndex, newIndex, baseNew, hOldOrder, hNewOrder, ⟨S₀, hS₀, hS₀New⟩,
      hCube, hPeriods, hOldMarginal, hNewMarginal, hRange, hActualMissing⟩ :=
    exists_rank_prepared_base_rebased_corners_with_eligible_ranges m n hm hn hbound (r + 1)
      (by omega) triangles hprev' (hData := srcRun.toRankWinnerComparisonDataHypotheses)
      (hOtherData := outRun.toRankWinnerComparisonDataHypotheses) (base := winnerMask)
      (hforward := hW.symm) (hbase := hProcessedLong)
  have hBack : outWords baseNew = C := by
    have h := (hCube ∅).1
    simpa only [Finset.image_empty, Finset.symmDiff_def, Finset.sdiff_empty,
      Finset.empty_sdiff, Finset.union_empty, srcRun.family.source] using h.symm
  have hProcessed (y : Fin No) (hy : y ∈ baseNew) : ∃ x : Fin Ns,
      srcOcc ∅ x = outSigned baseNew y ∧ srcChoice x.val = true := by
    rw [← hS₀New] at hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    have hOldBit : oldIndex k ∈ winnerMask := by
      rw [← hS₀]
      exact Finset.mem_image_of_mem oldIndex hk
    have hMatch := ((hCube ∅).2 k).1
    simp only [Finset.image_empty, Finset.symmDiff_def, Finset.sdiff_empty,
      Finset.empty_sdiff, Finset.union_empty,
      ((srcRun.signed.side ∅ (oldIndex k)).unprocessed (by simp)).1] at hMatch
    exact ⟨oldIndex k, hMatch, (Finset.mem_filter.mp hOldBit).2⟩
  obtain ⟨before, after, hPowerCut⟩ := hpower
  let powerPrefix := p.toWord ++ before
  have hWholePower : W.toWord = powerPrefix ++ (List.replicate N b.toWord).flatten ++ after := by
    rw [hframe.word, ← hPowerCut]
    simp only [powerPrefix, List.append_assoc]
  have hPowerStart : p.toWord.length ≤ powerPrefix.length := by
    simp only [powerPrefix, List.length_append]
    omega
  have hRaw : FreeGroup.mk (List.replicate N b.toWord).flatten = b ^ N := by
    rw [← FreeGroup.pow_mk, FreeGroup.mk_toWord]
  have hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate N b.toWord).flatten) L u R ∧
      ∃ d : FreeGroup (Fin m), ∃ J : ℕ, d ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate J d.toWord).flatten ∧ 78 * d.toWord.length ≤ u.length) := by
    simpa only [hRaw] using hinterior
  have hp₀Prefix : p₀.toWord <+: A.toWord :=
    (show p₀.toWord <+: a.toWord from ⟨e₁.toWord, hboundary.left.symm⟩).trans ha
  exact False.elim (rank_prefix_tested_power_impossible_of_actual_reverse_cut
    srcRun outRun hm hn hbound hr hprev A p₀ e₃ p hA hboundary.output
      hp₀Prefix (IsCanonicalTriangle.free hboundary.triangle).2.2 hframe.maximal_prefix
      b c hb hcyclic hnot hrel ((isCyclicPowerSubword_iff c b).mp hmarker)
      N hN powerPrefix after hPowerStart hWholePower hSmall baseNew hBack hProcessed)

end BurnsideX.Proof
