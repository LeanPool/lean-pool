/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PowerShortComplementGuardSplice

/-! # Actual repeated source and output windows at the same guard -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Apply the existing marker pumping theorem to the two supplied actual
canonical words, then splice their left and right contexts at the guard. -/
private theorem canonical_mixed_words_at_one_guard {m n r : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hCore : RankCoreHypotheses m n r triangles)
    (g : FreeGroup (Fin m)) (hg : IsPrimitive g)
    (hnot : g ^ n ∉ (⋃ i ≤ r, relators n i))
    (A B : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n r) (hB : B ∈ canonicalWords n r)
    (H W V T : List (Fin m × Bool))
    (hwordA : A.toWord = H ++ (List.replicate 15 g.toWord).flatten ++ W ++
      (List.replicate 15 g.toWord).flatten ++ T)
    (hwordB : B.toWord = H ++ (List.replicate 15 g.toWord).flatten ++ V ++
      (List.replicate 15 g.toWord).flatten ++ T) :
    ∀ k l : ℕ,
      FreeGroup.mk (H ++ (List.replicate k ((List.replicate 15 g.toWord).flatten ++ V)).flatten ++
        (List.replicate 15 g.toWord).flatten ++
        (List.replicate l (W ++ (List.replicate 15 g.toWord).flatten)).flatten ++ T) ∈
            canonicalWords n r ∧
      FreeGroup.IsReduced (H ++ (List.replicate k ((List.replicate 15 g.toWord).flatten ++
          V)).flatten ++
        (List.replicate 15 g.toWord).flatten ++
        (List.replicate l (W ++ (List.replicate 15 g.toWord).flatten)).flatten ++ T) := by
  let G := (List.replicate 15 g.toWord).flatten
  have hdoubleA : FreeGroup.mk (H ++ G ++ W ++ G ++ T) ∈ canonicalWords n r ∧
      FreeGroup.IsReduced (H ++ G ++ W ++ G ++ T) := by
    rw [← hwordA, FreeGroup.mk_toWord]
    exact ⟨hA, FreeGroup.isReduced_toWord⟩
  have hdoubleB : FreeGroup.mk (H ++ G ++ V ++ G ++ T) ∈ canonicalWords n r ∧
      FreeGroup.IsReduced (H ++ G ++ V ++ G ++ T) := by
    rw [← hwordB, FreeGroup.mk_toWord]
    exact ⟨hB, FreeGroup.isReduced_toWord⟩
  have hbase := canonicalWords_marker_splice hCore g hg hnot
    H (W ++ G ++ T) (H ++ G ++ W) T
    (by simpa only [List.append_assoc] using hdoubleA)
    (by simpa only [List.append_assoc] using hdoubleA)
  have hsource := canonicalWords_periodic_pumping hCore g hg hnot H G W T
    (List.infix_refl _) hbase hdoubleA
  have htarget := canonicalWords_periodic_pumping hCore g hg hnot H G V T
    (List.infix_refl _) hbase hdoubleB
  intro k l
  have hRotate : H ++ G ++ (List.replicate k (V ++ G)).flatten ++ T =
      (H ++ (List.replicate k (G ++ V)).flatten) ++ G ++ T := by
    simpa only [List.append_assoc] using congrArg (fun w => H ++ w ++ T)
      (append_flatten_replicate_swap V G k)
  have hprefix := htarget k
  rw [hRotate] at hprefix
  simpa only [List.append_assoc] using canonicalWords_marker_splice hCore g hg hnot
    (H ++ (List.replicate k (G ++ V)).flatten) T H
    ((List.replicate l (W ++ G)).flatten ++ T) hprefix
    (by simpa only [List.append_assoc] using hsource l)

/-- The existing pumping and neighbour-locality theorems make every one-
block replacement in the mixed repeated source/output window an actual
turn of the SAME original body and aligned root. In particular two
successive replacements construct a literal doubled output period. -/
theorem exists_repeated_guarded_original_turn (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcores : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles)
    (A B a g : FreeGroup (Fin m)) (hg : IsPrimitive g)
    (hnot : g ^ n ∉ (⋃ i ≤ r, relators n i))
    (hA : A ∈ canonicalWords n r)
    (L u R : List (Fin m × Bool)) (K : ℕ)
    (hmax : IsMaximalRankOccurrence n (r + 1) A L u R)
    (ha : a ^ n ∈ relators n (r + 1))
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (H before after T V : List (Fin m × Bool))
    (hLeft : L = H ++ (List.replicate 15 g.toWord).flatten ++ before)
    (hRight : R = after ++ (List.replicate 15 g.toWord).flatten ++ T)
    (hValue : B = rankCanonicalForm n r
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R))
    (hWordB : B.toWord = H ++ (List.replicate 15 g.toWord).flatten ++ V ++
      (List.replicate 15 g.toWord).flatten ++ T)
    (k l : ℕ) :
    let G := (List.replicate 15 g.toWord).flatten;
    let W := before ++ u ++ after;
    let left := H ++ (List.replicate k (G ++ V)).flatten ++ G ++ before;
    let right := after ++ G ++ (List.replicate l (W ++ G)).flatten ++ T;
    ∃ S B' : FreeGroup (Fin m),
      S ∈ canonicalWords n r ∧ B' ∈ canonicalWords n r ∧
      S.toWord = left ++ u ++ right ∧
      B'.toWord = H ++ (List.replicate (k + 1) (G ++ V)).flatten ++ G ++
        (List.replicate l (W ++ G)).flatten ++ T ∧
      IsMaximalRankOccurrence n (r + 1) S left u right ∧
      IsRankTurn n (r + 1) S B' ∧
      B' = rankCanonicalForm n r (FreeGroup.mk left * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk
          right) := by
  let hCore := hcores r le_rfl
  let G := (List.replicate 15 g.toWord).flatten
  let W := before ++ u ++ after
  let left := H ++ (List.replicate k (G ++ V)).flatten ++ G ++ before
  let right := after ++ G ++ (List.replicate l (W ++ G)).flatten ++ T
  let output := H ++ (List.replicate k (G ++ V)).flatten ++ G ++ V ++ G ++
    (List.replicate l (W ++ G)).flatten ++ T
  have hWordA : A.toWord = H ++ G ++ W ++ G ++ T := by
    simpa only [hLeft, hRight, W, G, List.append_assoc] using
      ((isMaximalRankOccurrence_iff n (r + 1) A L u R).mp hmax).2.1
  have hB : B ∈ canonicalWords n r := by rw [hValue]; exact rankCanonicalForm_mem hCore _
  have hmixed := canonical_mixed_words_at_one_guard hCore g hg hnot A B hA hB H W V T hWordA hWordB
  change ∀ k l : ℕ,
    FreeGroup.mk (H ++ (List.replicate k (G ++ V)).flatten ++ G ++
      (List.replicate l (W ++ G)).flatten ++ T) ∈ canonicalWords n r ∧
    FreeGroup.IsReduced (H ++ (List.replicate k (G ++ V)).flatten ++ G ++
      (List.replicate l (W ++ G)).flatten ++ T) at hmixed
  have hInput : FreeGroup.mk (left ++ u ++ right) ∈ canonicalWords n r ∧
      FreeGroup.IsReduced (left ++ u ++ right) := by
    simpa only [left, right, W, List.replicate_succ, List.flatten_cons, List.append_assoc] using
        hmixed k (l + 1)
  have hOutput : FreeGroup.mk output ∈ canonicalWords n r ∧ FreeGroup.IsReduced output := by
    simpa only [output, List.replicate_succ', List.flatten_append, List.flatten_singleton,
      List.append_assoc] using hmixed (k + 1) l
  let S := FreeGroup.mk (left ++ u ++ right)
  let B' := FreeGroup.mk output
  have hSWord : S.toWord = left ++ u ++ right := FreeGroup.toWord_mk.trans hInput.2.reduce_eq
  have hB'Word : B'.toWord = output := FreeGroup.toWord_mk.trans hOutput.2.reduce_eq
  have hGne : G ≠ [] := by
    intro hz
    have hlen := congrArg List.length hz
    have hgPos : 0 < g.toWord.length := List.length_pos_iff.mpr (fun he =>
      hg.ne_one (FreeGroup.toWord_eq_nil_iff.mp he))
    simp only [G, PowerRemainder.length_flatten_replicate, List.length_nil] at hlen
    omega
  have hLeftNe : G ++ before ≠ [] := fun h => hGne (List.append_eq_nil_iff.mp h).1
  have hRightNe : after ++ G ≠ [] := fun h => hGne (List.append_eq_nil_iff.mp h).2
  have hLast : L.getLast? = left.getLast? := by
    have h : (H ++ (G ++ before)).getLast? =
        ((H ++ (List.replicate k (G ++ V)).flatten) ++ (G ++ before)).getLast? := by
      rw [List.getLast?_append_of_ne_nil H hLeftNe,
        List.getLast?_append_of_ne_nil (H ++ (List.replicate k (G ++ V)).flatten) hLeftNe]
    simpa only [hLeft, left, G, List.append_assoc] using h
  have hHead : R.head? = right.head? := by
    have h : ((after ++ G) ++ T).head? =
        ((after ++ G) ++ ((List.replicate l (W ++ G)).flatten ++ T)).head? := by
      rw [List.head?_append_of_ne_nil (after ++ G) hRightNe,
        List.head?_append_of_ne_nil (after ++ G) hRightNe]
    simpa only [hRight, right, G, List.append_assoc] using h
  have hSMax := hmax.of_same_neighbors m n hm hn hbound (r + 1)
    (fun i hi => hcores i (by omega)) A S L u R left right hSWord hLast hHead
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators (m := m) n i))
  have hClassOriginal : f B = f (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R) := by
    rw [hValue]
    exact rankCanonicalForm_preserves_coset hCore _
  have hVClass : f (FreeGroup.mk V) =
      f (FreeGroup.mk before * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk after) := by
    apply mul_left_cancel (a := f (FreeGroup.mk H) * f (g ^ 15))
    apply mul_right_cancel (b := f (g ^ 15) * f (FreeGroup.mk T))
    have hBGroup := congrArg FreeGroup.mk hWordB
    simp only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord] at hBGroup
    rw [hBGroup, hLeft, hRight] at hClassOriginal
    simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord,
      map_mul, mul_assoc] using hClassOriginal
  have hClassNew : f B' = f (FreeGroup.mk left * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk
      right) := by
    have hBGroup := congrArg FreeGroup.mk hB'Word
    simp only [output, ← FreeGroup.mul_mk, FreeGroup.mk_toWord] at hBGroup
    rw [hBGroup]
    simp only [left, right, G, ← FreeGroup.mul_mk, ← FreeGroup.pow_mk,
      FreeGroup.mk_toWord, map_mul, hVClass, mul_assoc]
  have hNewValue : B' = rankCanonicalForm n r
      (FreeGroup.mk left * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk right) := by
    have h := (hCore.classify B'
      (FreeGroup.mk left * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk right)).mpr hClassNew
    simpa only [hCore.fixed B' hOutput.1] using h
  refine ⟨S, B', hInput.1, hOutput.1, hSWord, ?_, hSMax, ?_, hNewValue⟩
  · change B'.toWord = H ++ (List.replicate (k + 1) (G ++ V)).flatten ++ G ++
      (List.replicate l (W ++ G)).flatten ++ T
    simpa only [output, List.replicate_succ', List.flatten_append, List.flatten_singleton,
      List.append_assoc] using hB'Word
  · apply (isRankTurn_iff n (r + 1) S B').mpr
    exact ⟨hInput.1, left, u, right, a, K, hSMax, ha, hu, by
      simpa only [Nat.add_sub_cancel] using hNewValue⟩

end BurnsideX.Proof
