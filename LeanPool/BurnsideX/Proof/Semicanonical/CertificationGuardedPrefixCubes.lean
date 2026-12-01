/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilySides
public import LeanPool.BurnsideX.Proof.Turns.FamilyOccurrenceStep
public import LeanPool.BurnsideX.Proof.Turns.SingleGuardPrefixClasses
public import LeanPool.BurnsideX.Proof.Turns.ComplementCommonPrefixUniqueness
public import LeanPool.BurnsideX.Proof.Turns.MarkedCuts
public import LeanPool.BurnsideX.Proof.Turns.MarkedEndpointUniqueness
public import LeanPool.BurnsideX.Proof.Turns.MaximalOrder
public import LeanPool.BurnsideX.Proof.Turns.SuffixDecomposition

/-! # Actual finite signed cubes inside a shared guarded prefix -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section OneFamily

variable {m n r N : ℕ} {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (h : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include h

/-- A mask entirely to the left of an unturned sentinel preserves its
actual right context and its right reserve, regardless of chosen cores. -/
theorem RankCertificationSignedFamilyHypotheses.right_context_and_cap_eq_empty_of_left_mask
    (j : Fin N) (T : Finset (Fin N)) (hleft : ∀ i ∈ T, i < j) :
    (signedOcc T j).2.2 = (signedOcc ∅ j).2.2 ∧ signedRight T j = signedRight ∅ j := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨rfl, rfl⟩
  | @insert i T hi ih =>
    have hij := hleft i (Finset.mem_insert_self i T)
    have ht := h.face T i hi j (ne_of_gt hij)
    have hrest := ih (fun k hk => hleft k (Finset.mem_insert_of_mem hk))
    exact ⟨((ht.after_context hij).1).trans hrest.1,
      ((ht.after_context hij).2).trans hrest.2⟩

/-- An actual endpoint guard lying within the sentinel's protected suffix
remains an actual suffix before the same outside tail at every left mask. -/
theorem RankCertificationSignedFamilyHypotheses.exists_prefix_at_left_mask_guard
    (j : Fin N) (guard : List (Fin m × Bool))
    (hguard : guard <:+ sideCores j false ++ signedRight ∅ j)
    (T : Finset (Fin N)) (hleft : ∀ i ∈ T, i < j) :
    ∃ P : List (Fin m × Bool),
      (words T).toWord = P ++ guard ++ (signedOcc ∅ j).2.2 := by
  obtain ⟨Q, hQ⟩ := hguard
  have hj : j ∉ T := fun hj => (lt_irrefl j) (hleft j hj)
  have hc := h.right_context_and_cap_eq_empty_of_left_mask j T hleft
  have hw := ((isMaximalRankOccurrence_iff n r _ _ _ _).mp (h.side T j).maximal).2.1
  rw [h.core_decomposition T j, ite_eq_right hj, hc.1, hc.2] at hw
  refine ⟨(signedOcc T j).1 ++ signedLeft T j ++ Q, ?_⟩
  simpa only [List.append_assoc, ← hQ] using hw

end OneFamily

section TwoFamilies

variable {m n r N M : ℕ}
    {E : Fin N → Fin N → Prop} {otherE : Fin M → Fin M → Prop}
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyOcc otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {otherFamilyRoots otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    (h : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hother : RankCertificationSignedFamilyHypotheses m n r M otherE otherLengths otherWords
      otherFamilyOcc otherFamilyRoots otherSignedOcc otherSignedRoots
      otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots)
    (hupper : ∀ T i, i ∉ T → (familyOcc T i).2.1.length ≤
      (n - 46) * (familyRoots T i).toWord.length)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)

include h hother hupper hm hn hbound hr hprev

private theorem guarded_prefix_own_mark_eq
    (T : Finset (Fin N)) (S : Finset (Fin M)) (i : Fin N) (j : Fin M)
    (hi : i ∉ T) (hj : j ∉ S)
    (hleft : (signedOcc T i).1 = (otherSignedOcc S j).1)
    (hbody : (signedOcc T i).2.1 = (otherSignedOcc S j).2.1)
    (hroot : signedRoots T i = otherSignedRoots S j)
    (common right right' : List (Fin m × Bool))
    (hword : (words (insert i T)).toWord = common ++ right)
    (hword' : (otherWords (insert j S)).toWord = common ++ right')
    (hinside : (signedOcc (insert i T) i).1.length +
      (signedOcc (insert i T) i).2.1.length < common.length) :
    (signedOcc (insert i T) i).1 = (otherSignedOcc (insert j S) j).1 ∧
      (signedOcc (insert i T) i).2.1 = (otherSignedOcc (insert j S) j).2.1 ∧
      signedRoots (insert i T) i = otherSignedRoots (insert j S) j := by
  have hside := h.side T i
  have hotherSide := hother.side S j
  have horig := hside.unprocessed hi
  have hotherOrig := hotherSide.unprocessed hj
  let a := signedRoots T i
  let V := (a ^ n)⁻¹ * FreeGroup.mk (signedOcc T i).2.1
  have ha : a ^ n ∈ relators n r := hside.relator
  have hahi := root_properties_of_pow_mem_relators n r (by omega) hr a ha
  obtain ⟨K, hu⟩ := hside.fractional
  have hshort : (signedOcc T i).2.1.length ≤ (n - 46) * a.toWord.length := by
    simpa only [horig.1, horig.2, a] using hupper T i hi
  obtain ⟨hVprefix, hVsum⟩ := complement_prefix_and_length a hahi.2 n
    (signedOcc T i).2.1 K hu
      (hshort.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 46))) V rfl
  have hn46 : (n - 46) * a.toWord.length + 46 * a.toWord.length = n * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 46 ≤ n)]
  have hVlong : 46 * a⁻¹.toWord.length ≤ V.toWord.length := by
    simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length]
    omega
  have haInv : a⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (a ^ n) ha
  obtain ⟨p₁, d₁₁, d₁₂, d₁₃, e₁, middle₁, tail₁, hdiag₁⟩ :=
    h.processed_diagram (insert i T) i (Finset.mem_insert_self i T)
  obtain ⟨p₂, d₂₁, d₂₂, d₂₃, e₂, middle₂, tail₂, hdiag₂⟩ :=
    hother.processed_diagram (insert j S) j (Finset.mem_insert_self j S)
  have h₁ : RankComplementDiagramHypotheses m n r (signedOcc T i).1 V.toWord
      (words (insert i T)) p₁ d₁₁ d₁₂ d₁₃ e₁ (signedRoots (insert i T) i)
      middle₁ tail₁ (signedOcc (insert i T) i) a.toWord.length := by
    simpa only [V, a, Finset.erase_insert hi, ← horig.1, ← horig.2,
      hside.period_length] using hdiag₁
  have h₂ : RankComplementDiagramHypotheses m n r (signedOcc T i).1 V.toWord
      (otherWords (insert j S)) p₂ d₂₁ d₂₂ d₂₃ e₂ (otherSignedRoots (insert j S) j)
      middle₂ tail₂ (otherSignedOcc (insert j S) j) a.toWord.length := by
    simpa only [V, a, hleft, hbody, hroot, Finset.erase_insert hj, ← hotherOrig.1,
      ← hotherOrig.2, hotherSide.period_length] using hdiag₂
  exact rank_complement_witness_prefix_data_eq m n hm hn hbound r hr hprev
    a⁻¹ haInv (signedOcc T i).1 V.toWord n hVprefix hVlong
      (words (insert i T)) (otherWords (insert j S)) (hother.side (insert j S) j).canonical
      common right right' hword hword'
      p₁ d₁₁ d₁₂ d₁₃ e₁ (signedRoots (insert i T) i)
      p₂ d₂₁ d₂₂ d₂₃ e₂ (otherSignedRoots (insert j S) j)
      middle₁ tail₁ middle₂ tail₂ (signedOcc (insert i T) i) (otherSignedOcc (insert j S) j)
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using h₁)
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using h₂) hinside

/-- Actual independently supplied suffix guards at every corner suffice
to compare the full signed prefix cubes. The guard locations and strict
interior bounds are physical word statements; no cross-word row or prefix
equality is part of these guard hypotheses. -/
theorem rank_signed_prefix_cubes_eq_of_guarded_suffixes_at_bases
    {K : ℕ} (f : Fin K → Fin N) (g : Fin K → Fin M)
    (hf : StrictMono f) (hg : StrictMono g)
    (base : Finset (Fin N)) (otherBase : Finset (Fin M))
    (hbaseDisjoint : ∀ k, f k ∉ base) (hotherBaseDisjoint : ∀ k, g k ∉ otherBase)
    (c : FreeGroup (Fin m)) (hc : IsPrimitive c)
    (hcnot : c ^ n ∉ (⋃ i ≤ r - 1, relators n i))
    (right right' : List (Fin m × Bool))
    (hguardAt : ∀ T : Finset (Fin K), ∃ Q : List (Fin m × Bool),
      (words (T.image f ∪ base)).toWord = Q ++ (List.replicate 15 c.toWord).flatten ++ right)
    (hotherGuardAt : ∀ T : Finset (Fin K), ∃ Q : List (Fin m × Bool),
      (otherWords (T.image g ∪ otherBase)).toWord = Q ++ (List.replicate 15 c.toWord).flatten ++
          right')
    (inside : ∀ (T : Finset (Fin K)) (Q : List (Fin m × Bool)),
      (words (T.image f ∪ base)).toWord = Q ++ (List.replicate 15 c.toWord).flatten ++ right →
      ∀ k, (signedOcc (T.image f ∪ base) (f k)).1.length + (signedOcc (T.image f ∪ base)
          (f k)).2.1.length <
        (Q ++ (List.replicate 15 c.toWord).flatten).length)
    (P : List (Fin m × Bool))
    (hbase : (words base).toWord = P ++ (List.replicate 15 c.toWord).flatten ++ right)
    (hotherBase : (otherWords otherBase).toWord = P ++ (List.replicate 15 c.toWord).flatten ++
        right')
    (hinitial : ∀ k, (signedOcc base (f k)).1 = (otherSignedOcc otherBase (g k)).1 ∧
      (signedOcc base (f k)).2.1 = (otherSignedOcc otherBase (g k)).2.1 ∧
      signedRoots base (f k) = otherSignedRoots otherBase (g k)) :
    ∀ T : Finset (Fin K), ∃ Q : List (Fin m × Bool),
      (words (T.image f ∪ base)).toWord = Q ++ (List.replicate 15 c.toWord).flatten ++ right ∧
      (otherWords (T.image g ∪ otherBase)).toWord = Q ++ (List.replicate 15 c.toWord).flatten ++
          right' ∧
      ∀ k, (signedOcc (T.image f ∪ base) (f k)).1 = (otherSignedOcc (T.image g ∪ otherBase)
          (g k)).1 ∧
        (signedOcc (T.image f ∪ base) (f k)).2.1 = (otherSignedOcc (T.image g ∪ otherBase)
            (g k)).2.1 ∧
        signedRoots (T.image f ∪ base) (f k) = otherSignedRoots (T.image g ∪ otherBase) (g k) := by
  classical
  let guard := (List.replicate 15 c.toWord).flatten
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨P, by simpa only [Finset.image_empty, Finset.empty_union] using hbase,
      by simpa only [Finset.image_empty, Finset.empty_union] using hotherBase,
      by simpa only [Finset.image_empty, Finset.empty_union] using hinitial⟩
  | @insert i T hi ih =>
    obtain ⟨Q, hword, hword', hmarks⟩ := ih
    let S := T.image f ∪ base
    let S' := T.image g ∪ otherBase
    have hiS : f i ∉ S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hImage | hBase
      · obtain ⟨k, hk, hki⟩ := Finset.mem_image.mp hImage
        exact hi ((hf.injective hki) ▸ hk)
      · exact hbaseDisjoint i hBase
    have hiS' : g i ∉ S' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hImage | hBase
      · obtain ⟨k, hk, hki⟩ := Finset.mem_image.mp hImage
        exact hi ((hg.injective hki) ▸ hk)
      · exact hotherBaseDisjoint i hBase
    obtain ⟨R, hnext⟩ := hguardAt (insert i T)
    obtain ⟨R', hnext'⟩ := hotherGuardAt (insert i T)
    have hnextS : (words (insert (f i) S)).toWord = R ++ guard ++ right := by
      simpa only [Finset.image_insert, Finset.insert_union, S] using hnext
    have hnextS' : (otherWords (insert (g i) S')).toWord = R' ++ guard ++ right' := by
      simpa only [Finset.image_insert, Finset.insert_union, S'] using hnext'
    let H := FreeGroup.mk (signedOcc S (f i)).1 * (signedRoots S (f i) ^ n)⁻¹ *
      (FreeGroup.mk (signedOcc S (f i)).1)⁻¹
    have hnormal : words (insert (f i) S) = rankCanonicalForm n (r - 1) (H * words S) := by
      have hw := ((isMaximalRankOccurrence_iff n r _ _ _ _).mp (h.side S (f i)).maximal).2.1
      have hfactor : words S = FreeGroup.mk (signedOcc S (f i)).1 *
          FreeGroup.mk (signedOcc S (f i)).2.1 * FreeGroup.mk (signedOcc S (f i)).2.2 := by
        simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hw
      rw [show words (insert (f i) S) = _ from by simpa only [ite_eq_right hiS] using (h.side S
          (f i)).output]
      congr 1
      simp only [H, hfactor, mul_assoc, inv_mul_cancel_left]
    have hnormal' : otherWords (insert (g i) S') =
        rankCanonicalForm n (r - 1) (H * otherWords S') := by
      have hw := ((isMaximalRankOccurrence_iff n r _ _ _ _).mp (hother.side S' (g i)).maximal).2.1
      have hfactor : otherWords S' = FreeGroup.mk (otherSignedOcc S' (g i)).1 *
          FreeGroup.mk (otherSignedOcc S' (g i)).2.1 * FreeGroup.mk (otherSignedOcc S'
              (g i)).2.2 := by
        simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hw
      rw [show otherWords (insert (g i) S') = _ from by
        simpa only [ite_eq_right hiS'] using (hother.side S' (g i)).output]
      congr 1
      simp only [H, hfactor, (hmarks i).1, (hmarks i).2.2, S, S', mul_assoc, inv_mul_cancel_left]
    have hclass := prefix_coset_of_normalized_left_action (hprev (r - 1) le_rfl)
      (words S) (words (insert (f i) S)) H Q R (guard ++ right)
      (by simpa only [S, guard, List.append_assoc] using hword)
      (by simpa only [List.append_assoc] using hnextS) hnormal
    have hclass' := prefix_coset_of_normalized_left_action (hprev (r - 1) le_rfl)
      (otherWords S') (otherWords (insert (g i) S')) H Q R' (guard ++ right')
      (by simpa only [S', guard, List.append_assoc] using hword')
      (by simpa only [List.append_assoc] using hnextS') hnormal'
    have hRR := literal_prefix_eq_at_one_canonical_guard_of_class_eq (hprev (r - 1) le_rfl)
      c hc hcnot (words (insert (f i) S)) (otherWords (insert (g i) S'))
      (h.side (insert (f i) S) (f i)).canonical
      (hother.side (insert (g i) S') (g i)).canonical R right R' right'
      hnextS hnextS' (hclass.trans hclass'.symm)
    rw [← hRR] at hnextS'
    have hnew : (words ((insert i T).image f ∪ base)).toWord = R ++ guard ++ right := hnext
    have hnew' : (otherWords ((insert i T).image g ∪ otherBase)).toWord = R ++ guard ++ right' := by
      simpa only [Finset.image_insert, Finset.insert_union, S'] using hnextS'
    refine ⟨R, hnew, hnew', ?_⟩
    intro k
    by_cases hki : k = i
    · subst k
      have hown := guarded_prefix_own_mark_eq h hother hupper hm hn hbound hr hprev
        S S' (f i) (g i) hiS hiS' (hmarks i).1 (hmarks i).2.1 (hmarks i).2.2
        (R ++ guard) right right'
        (by simpa only [List.append_assoc] using hnextS)
        (by simpa only [List.append_assoc] using hnextS')
        (by
          simpa only [Finset.image_insert, Finset.insert_union, S] using
            inside (insert i T) R hnew i)
      simpa only [Finset.image_insert, Finset.insert_union, S, S'] using hown
    · have hface := h.face S (f i) hiS (f k) (fun heq => hki (hf.injective heq))
      have hface' := hother.face S' (g i) hiS' (g k) (fun heq => hki (hg.injective heq))
      obtain ⟨tail, hcommon, _, hrightOld, _⟩ := (show IsMaximalRankOccurrence _ _ _ _ _ _ from
          (h.side S (f k)).maximal).in_common_prefix
        m n hm hn hbound r hprev (words S) (otherWords S')
          (signedOcc S (f k)).1 (signedOcc S (f k)).2.1 (signedOcc S (f k)).2.2
          (Q ++ guard) right right'
          (by simpa only [S, List.append_assoc] using hword)
          (by simpa only [S', List.append_assoc] using hword')
          (inside T Q hword k)
      have hrightOther : (otherSignedOcc S' (g k)).2.2 = tail ++ right' := by
        have hw := ((isMaximalRankOccurrence_iff n r _ _ _ _).mp (hother.side S' (g k)).maximal).2.1
        have heq : (otherSignedOcc S' (g k)).1 ++ (otherSignedOcc S' (g k)).2.1 ++
            (otherSignedOcc S' (g k)).2.2 =
            (otherSignedOcc S' (g k)).1 ++ (otherSignedOcc S' (g k)).2.1 ++ (tail ++ right') := by
          rw [← hw]
          have htailWord : (otherWords (T.image g ∪ otherBase)).toWord = (Q ++ guard) ++
              right' := by
            simpa only [List.append_assoc] using hword'
          rw [hcommon] at htailWord
          simpa only [S', ← (hmarks k).1, ← (hmarks k).2.1, List.append_assoc] using htailWord
        exact List.append_cancel_left heq
      obtain ⟨nextTail, _, _, hrightNext, hmax⟩ := (show IsMaximalRankOccurrence _ _ _ _ _ _ from
          (h.side (insert (f i) S) (f k)).maximal).in_common_prefix
        m n hm hn hbound r hprev (words (insert (f i) S)) (otherWords (insert (g i) S'))
          (signedOcc (insert (f i) S) (f k)).1 (signedOcc (insert (f i) S) (f k)).2.1
          (signedOcc (insert (f i) S) (f k)).2.2 (R ++ guard) right right'
          (by simpa only [List.append_assoc] using hnextS)
          (by simpa only [List.append_assoc] using hnextS')
          (by
            simpa only [Finset.image_insert, Finset.insert_union, S] using
              inside (insert i T) R hnew k)
      obtain ⟨K₁, hp₁⟩ := (h.side (insert (f i) S) (f k)).fractional
      obtain ⟨K₂, hp₂⟩ := (hother.side (insert (g i) S') (g k)).fractional
      have hctx : (signedOcc (insert (f i) S) (f k)).1 =
          (otherSignedOcc (insert (g i) S') (g k)).1 ∨
          nextTail ++ right' = (otherSignedOcc (insert (g i) S') (g k)).2.2 := by
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · exact Or.inl (((hface.before_context (hf hlt)).1).trans
            ((hmarks k).1.trans ((hface'.before_context (hg hlt)).1).symm))
        · have htailEq : nextTail = tail := by
            apply List.append_cancel_right (bs := right)
            rw [← hrightNext, (hface.after_context (hf hgt)).1, hrightOld]
          exact Or.inr (by rw [htailEq, (hface'.after_context (hg hgt)).1, hrightOther])
      have hdata := maximal_rank_occurrence_data_eq_of_common_context n r (by omega) hr
        (otherWords (insert (g i) S'))
        ((signedOcc (insert (f i) S) (f k)).1,
          (signedOcc (insert (f i) S) (f k)).2.1, nextTail ++ right')
        (otherSignedOcc (insert (g i) S') (g k))
        (signedRoots (insert (f i) S) (f k)) (otherSignedRoots (insert (g i) S') (g k)) K₁ K₂
        hmax (hother.side (insert (g i) S') (g k)).maximal
        (h.side (insert (f i) S) (f k)).relator (hother.side (insert (g i) S') (g k)).relator
        hp₁ hp₂ (by simpa only [(h.side (insert (f i) S) (f k)).period_length] using
          (h.side (insert (f i) S) (f k)).lower) hctx
      refine ⟨?_, ?_, ?_⟩
      · simpa only [Finset.image_insert, Finset.insert_union, S, S'] using
          congrArg (fun t => t.1) hdata.1
      · simpa only [Finset.image_insert, Finset.insert_union, S, S'] using
          congrArg (fun t => t.2.1) hdata.1
      · simpa only [Finset.image_insert, Finset.insert_union, S, S'] using hdata.2

/-- Preserve the original empty-base guarded-prefix cube interface. -/
theorem rank_signed_prefix_cubes_eq_of_guarded_suffixes
    {K : ℕ} (f : Fin K → Fin N) (g : Fin K → Fin M)
    (hf : StrictMono f) (hg : StrictMono g)
    (c : FreeGroup (Fin m)) (hc : IsPrimitive c)
    (hcnot : c ^ n ∉ (⋃ i ≤ r - 1, relators n i))
    (right right' : List (Fin m × Bool))
    (hguardAt : ∀ T : Finset (Fin K), ∃ Q : List (Fin m × Bool),
      (words (T.image f)).toWord = Q ++ (List.replicate 15 c.toWord).flatten ++ right)
    (hotherGuardAt : ∀ T : Finset (Fin K), ∃ Q : List (Fin m × Bool),
      (otherWords (T.image g)).toWord = Q ++ (List.replicate 15 c.toWord).flatten ++ right')
    (inside : ∀ (T : Finset (Fin K)) (Q : List (Fin m × Bool)),
      (words (T.image f)).toWord = Q ++ (List.replicate 15 c.toWord).flatten ++ right →
      ∀ k, (signedOcc (T.image f) (f k)).1.length + (signedOcc (T.image f) (f k)).2.1.length <
        (Q ++ (List.replicate 15 c.toWord).flatten).length)
    (P : List (Fin m × Bool))
    (hbase : (words ∅).toWord = P ++ (List.replicate 15 c.toWord).flatten ++ right)
    (hotherBase : (otherWords ∅).toWord = P ++ (List.replicate 15 c.toWord).flatten ++ right')
    (hinitial : ∀ k, (signedOcc ∅ (f k)).1 = (otherSignedOcc ∅ (g k)).1 ∧
      (signedOcc ∅ (f k)).2.1 = (otherSignedOcc ∅ (g k)).2.1 ∧
      signedRoots ∅ (f k) = otherSignedRoots ∅ (g k)) :
    ∀ T : Finset (Fin K), ∃ Q : List (Fin m × Bool),
      (words (T.image f)).toWord = Q ++ (List.replicate 15 c.toWord).flatten ++ right ∧
      (otherWords (T.image g)).toWord = Q ++ (List.replicate 15 c.toWord).flatten ++ right' ∧
      ∀ k, (signedOcc (T.image f) (f k)).1 = (otherSignedOcc (T.image g) (g k)).1 ∧
        (signedOcc (T.image f) (f k)).2.1 = (otherSignedOcc (T.image g) (g k)).2.1 ∧
        signedRoots (T.image f) (f k) = otherSignedRoots (T.image g) (g k) := by
  simpa only [Finset.union_empty] using
    rank_signed_prefix_cubes_eq_of_guarded_suffixes_at_bases h hother hupper hm hn hbound hr hprev
      f g hf hg ∅ ∅ (fun _ => Finset.notMem_empty _) (fun _ => Finset.notMem_empty _)
      c hc hcnot right right'
      (by simpa only [Finset.union_empty] using hguardAt)
      (by simpa only [Finset.union_empty] using hotherGuardAt)
      (by simpa only [Finset.union_empty] using inside)
      P hbase hotherBase hinitial

/-- A genuine unturned family sentinel constructs the suffix guards and
the strict endpoint bounds required by the cube comparison. -/
theorem rank_signed_prefix_cubes_eq_of_guarded_base
    {K : ℕ} (f : Fin K → Fin N) (g : Fin K → Fin M)
    (hf : StrictMono f) (hg : StrictMono g) (sentinel : Fin N) (otherSentinel : Fin M)
    (hbefore : ∀ k, f k < sentinel) (hotherBefore : ∀ k, g k < otherSentinel)
    (c : FreeGroup (Fin m)) (hc : IsPrimitive c)
    (hcnot : c ^ n ∉ (⋃ i ≤ r - 1, relators n i))
    (hguard : (List.replicate 15 c.toWord).flatten <:+
      sideCores sentinel false ++ signedRight ∅ sentinel)
    (hotherGuard : (List.replicate 15 c.toWord).flatten <:+
      otherSideCores otherSentinel false ++ otherSignedRight ∅ otherSentinel)
    (P : List (Fin m × Bool))
    (hbase : (words ∅).toWord = P ++ (List.replicate 15 c.toWord).flatten ++
      (signedOcc ∅ sentinel).2.2)
    (hotherBase : (otherWords ∅).toWord = P ++ (List.replicate 15 c.toWord).flatten ++
      (otherSignedOcc ∅ otherSentinel).2.2)
    (hinitial : ∀ k, (signedOcc ∅ (f k)).1 = (otherSignedOcc ∅ (g k)).1 ∧
      (signedOcc ∅ (f k)).2.1 = (otherSignedOcc ∅ (g k)).2.1 ∧
      signedRoots ∅ (f k) = otherSignedRoots ∅ (g k)) :
    ∀ T : Finset (Fin K), ∃ Q : List (Fin m × Bool),
      (words (T.image f)).toWord = Q ++ (List.replicate 15 c.toWord).flatten ++
        (signedOcc ∅ sentinel).2.2 ∧
      (otherWords (T.image g)).toWord = Q ++ (List.replicate 15 c.toWord).flatten ++
        (otherSignedOcc ∅ otherSentinel).2.2 ∧
      ∀ k, (signedOcc (T.image f) (f k)).1 = (otherSignedOcc (T.image g) (g k)).1 ∧
        (signedOcc (T.image f) (f k)).2.1 = (otherSignedOcc (T.image g) (g k)).2.1 ∧
        signedRoots (T.image f) (f k) = otherSignedRoots (T.image g) (g k) := by
  have hmask (T : Finset (Fin K)) : ∀ i ∈ T.image f, i < sentinel := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact hbefore k
  have hmask' (T : Finset (Fin K)) : ∀ i ∈ T.image g, i < otherSentinel := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact hotherBefore k
  apply rank_signed_prefix_cubes_eq_of_guarded_suffixes h hother hupper hm hn hbound hr hprev
    f g hf hg c hc hcnot (signedOcc ∅ sentinel).2.2 (otherSignedOcc ∅ otherSentinel).2.2
    (fun T => h.exists_prefix_at_left_mask_guard sentinel _ hguard (T.image f) (hmask T))
    (fun T => hother.exists_prefix_at_left_mask_guard otherSentinel _ hotherGuard (T.image g)
        (hmask' T))
    _ P hbase hotherBase hinitial
  intro T Q hword k
  have hctx := h.right_context_and_cap_eq_empty_of_left_mask sentinel (T.image f) (hmask T)
  have hj := ((isMaximalRankOccurrence_iff n r _ _ _ _).mp
    (h.side (T.image f) sentinel).maximal).2.1
  have hjlen := congrArg List.length hj
  have hwlen := congrArg List.length hword
  have hend := (show IsMaximalRankOccurrence _ _ _ _ _ _ from (h.side (T.image f)
      (f k)).maximal).end_lt_of_start_lt _ _ _ _ _ _ _
    (h.side (T.image f) sentinel).maximal ((h.ordered (T.image f)) (hbefore k))
  simp only [List.length_append, hctx.1] at hjlen hwlen ⊢
  omega

/-- A matching actual unturned sentinel supplies the guard itself. Its
last fifteen periods fit in BOTH independently selected protected suffixes
because each fixed core has sixteen periods. Thus the preceding cube
comparison needs no additional common-core or guard-existence hypothesis. -/
theorem rank_signed_prefix_cubes_eq_of_marked_sentinel
    {K : ℕ} (f : Fin K → Fin N) (g : Fin K → Fin M)
    (hf : StrictMono f) (hg : StrictMono g) (sentinel : Fin N) (otherSentinel : Fin M)
    (hbefore : ∀ k, f k < sentinel) (hotherBefore : ∀ k, g k < otherSentinel)
    (hsentinel : (signedOcc ∅ sentinel).1 = (otherSignedOcc ∅ otherSentinel).1 ∧
      (signedOcc ∅ sentinel).2.1 = (otherSignedOcc ∅ otherSentinel).2.1 ∧
      signedRoots ∅ sentinel = otherSignedRoots ∅ otherSentinel)
    (hinitial : ∀ k, (signedOcc ∅ (f k)).1 = (otherSignedOcc ∅ (g k)).1 ∧
      (signedOcc ∅ (f k)).2.1 = (otherSignedOcc ∅ (g k)).2.1 ∧
      signedRoots ∅ (f k) = otherSignedRoots ∅ (g k)) :
    ∀ T : Finset (Fin K), ∃ Q : List (Fin m × Bool),
      (words (T.image f)).toWord = Q ++ (signedOcc ∅ sentinel).2.2 ∧
      (otherWords (T.image g)).toWord = Q ++ (otherSignedOcc ∅ otherSentinel).2.2 ∧
      ∀ k, (signedOcc (T.image f) (f k)).1 = (otherSignedOcc (T.image g) (g k)).1 ∧
        (signedOcc (T.image f) (f k)).2.1 = (otherSignedOcc (T.image g) (g k)).2.1 ∧
        signedRoots (T.image f) (f k) = otherSignedRoots (T.image g) (g k) := by
  have hside := h.side ∅ sentinel
  obtain ⟨J, hperiod⟩ := hside.fractional
  obtain ⟨c, k, t, hc, hclen, _, htshort, hbody, _⟩ :=
    exists_rank_period_suffix_decomposition m n hm hn hbound r hr hprev
      (signedRoots ∅ sentinel) hside.relator (signedOcc ∅ sentinel).2.1 J hperiod
  have hcprim := (root_properties_of_pow_mem_relators n r (by omega) hr c hc).1
  have hdpos : 0 < c.toWord.length :=
    List.length_pos_iff.mpr (fun hz => hcprim.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  have hlong : 16 * c.toWord.length ≤ (signedOcc ∅ sentinel).2.1.length := by
    simpa only [hclen, hside.period_length] using hside.lower
  have hlen := congrArg List.length hbody
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hlen
  have hk : 15 ≤ k := by
    by_contra hsmall
    have hmul := Nat.mul_le_mul_right c.toWord.length (show k ≤ 14 by omega)
    omega
  let guard := (List.replicate 15 c.toWord).flatten
  have hguardLen : guard.length = 15 * c.toWord.length := by
    simp only [guard, PowerRemainder.length_flatten_replicate]
  have hguardSuffix : guard <:+ (signedOcc ∅ sentinel).2.1 := by
    have hsplit : (List.replicate k c.toWord).flatten =
        (List.replicate (k - 15) c.toWord).flatten ++ guard := by
      dsimp only [guard]
      rw [← List.flatten_append, ← List.replicate_add, Nat.sub_add_cancel hk]
    refine ⟨t ++ (List.replicate (k - 15) c.toWord).flatten, ?_⟩
    rw [hbody, hsplit]
    simp only [List.append_assoc]
  have hguardOld : guard <:+ sideCores sentinel false ++ signedRight ∅ sentinel := by
    have hsuffix : sideCores sentinel false ++ signedRight ∅ sentinel <:+
        (signedOcc ∅ sentinel).2.1 := by
      refine ⟨signedLeft ∅ sentinel, ?_⟩
      simpa only [Finset.notMem_empty, ite_false, List.append_assoc] using
        (h.core_decomposition ∅ sentinel).symm
    apply List.suffix_of_suffix_length_le hguardSuffix hsuffix
    have hcore := h.core_long sentinel false
    simp only [hguardLen, List.length_append, hclen, hside.period_length]
    omega
  have hguardOther : guard <:+ otherSideCores otherSentinel false ++ otherSignedRight ∅
      otherSentinel := by
    have hsuffix : otherSideCores otherSentinel false ++ otherSignedRight ∅ otherSentinel <:+
        (otherSignedOcc ∅ otherSentinel).2.1 := by
      refine ⟨otherSignedLeft ∅ otherSentinel, ?_⟩
      simpa only [Finset.notMem_empty, ite_false, List.append_assoc] using
        (hother.core_decomposition ∅ otherSentinel).symm
    apply List.suffix_of_suffix_length_le (by simpa only [hsentinel.2.1] using hguardSuffix) hsuffix
    have hcore := hother.core_long otherSentinel false
    simp only [hguardLen, List.length_append, hclen, hsentinel.2.2,
      (hother.side ∅ otherSentinel).period_length]
    omega
  obtain ⟨oldPrefix, hprefix⟩ := hguardSuffix
  have hword := ((isMaximalRankOccurrence_iff n r _ _ _ _).mp hside.maximal).2.1
  have hword' := ((isMaximalRankOccurrence_iff n r _ _ _ _).mp
    (hother.side ∅ otherSentinel).maximal).2.1
  have hbase : (words ∅).toWord = ((signedOcc ∅ sentinel).1 ++ oldPrefix) ++ guard ++
      (signedOcc ∅ sentinel).2.2 := by
    simpa only [← hprefix, List.append_assoc] using hword
  have hbase' : (otherWords ∅).toWord = ((signedOcc ∅ sentinel).1 ++ oldPrefix) ++ guard ++
      (otherSignedOcc ∅ otherSentinel).2.2 := by
    simpa only [← hsentinel.1, ← hsentinel.2.1, ← hprefix, List.append_assoc] using hword'
  have hnot := relator_not_mem_earlier_of_definition n r (by omega) hr (c ^ n) hc
  intro T
  obtain ⟨Q, hQ, hQ', hmarks⟩ := rank_signed_prefix_cubes_eq_of_guarded_base
    h hother hupper hm hn hbound hr hprev f g hf hg sentinel otherSentinel hbefore hotherBefore
    c hcprim hnot hguardOld hguardOther ((signedOcc ∅ sentinel).1 ++ oldPrefix) hbase hbase'
        hinitial T
  exact ⟨Q ++ guard, hQ, hQ', hmarks⟩

end TwoFamilies

end BurnsideX.Proof
