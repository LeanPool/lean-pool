/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationGuardedPrefixCubes
public import Mathlib.Order.Cover
public import LeanPool.BurnsideX.Proof.Turns.ComplementCommonMiddleUniqueness

/-! # Actual finite signed cubes between two retained periodic guards -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Cancelling the ACTUAL external head and tail removes its conjugation
from a normalized left action. The action inside the window is the same
even when a different containing word has a different external head. -/
theorem guarded_window_middle_coset_of_normalized_left_action {m n r : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n r triangles)
    (A B G : FreeGroup (Fin m))
    (head leftGuard middle newMiddle rightGuard tail : List (Fin m × Bool))
    (hA : A.toWord = head ++ leftGuard ++ middle ++ rightGuard ++ tail)
    (hB : B.toWord = head ++ leftGuard ++ newMiddle ++ rightGuard ++ tail)
    (hnormal : B = rankCanonicalForm n r
      (FreeGroup.mk head * G * (FreeGroup.mk head)⁻¹ * A)) :
    let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators (m := m) n i))
    f (FreeGroup.mk leftGuard) * f (FreeGroup.mk newMiddle) =
      f G * f (FreeGroup.mk leftGuard) * f (FreeGroup.mk middle) := by
  have hclass := prefix_coset_of_normalized_left_action hcore A B
    (FreeGroup.mk head * G * (FreeGroup.mk head)⁻¹)
    (head ++ leftGuard ++ middle) (head ++ leftGuard ++ newMiddle) (rightGuard ++ tail)
    (by simpa only [List.append_assoc] using hA)
    (by simpa only [List.append_assoc] using hB) hnormal
  simp only [← FreeGroup.mul_mk, map_mul, mul_assoc, inv_mul_cancel_left] at hclass
  simpa only [mul_assoc] using mul_left_cancel hclass

section OneFamilySentinels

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

theorem RankCertificationSignedFamilyHypotheses.left_context_and_cap_eq_empty_of_right_mask
    (j : Fin N) (T : Finset (Fin N)) (hright : ∀ i ∈ T, j < i) :
    (signedOcc T j).1 = (signedOcc ∅ j).1 ∧ signedLeft T j = signedLeft ∅ j := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨rfl, rfl⟩
  | @insert i T hi ih =>
    have hji := hright i (Finset.mem_insert_self i T)
    have ht := h.face T i hi j (ne_of_lt hji)
    have hrest := ih (fun k hk => hright k (Finset.mem_insert_of_mem hk))
    exact ⟨((ht.before_context hji).1).trans hrest.1,
      ((ht.before_context hji).2).trans hrest.2⟩

theorem rank_exists_guarded_middle_at_separated_sentinels
    (hn : 0 < n) (leftSentinel rightSentinel : Fin N)
    (leftGuard rightGuard : List (Fin m × Bool))
    (hleftGuard : leftGuard <+: signedLeft ∅ leftSentinel ++ sideCores leftSentinel false)
    (hrightGuard : rightGuard <:+ sideCores rightSentinel false ++ signedRight ∅ rightSentinel)
    (T : Finset (Fin N))
    (hbetween : ∀ i ∈ T, leftSentinel < i ∧ i < rightSentinel)
    (hsep : IsRankIsolatedToRight n r (words T) (signedOcc T leftSentinel) (signedOcc T
        rightSentinel)) :
    ∃ middle : List (Fin m × Bool), (words T).toWord =
      (signedOcc ∅ leftSentinel).1 ++ leftGuard ++ middle ++ rightGuard ++
        (signedOcc ∅ rightSentinel).2.2 := by
  have hleft := h.left_context_and_cap_eq_empty_of_right_mask leftSentinel T
    (fun i hi => (hbetween i hi).1)
  have hright := h.right_context_and_cap_eq_empty_of_left_mask rightSentinel T
    (fun i hi => (hbetween i hi).2)
  have hlnot : leftSentinel ∉ T := fun hi => (lt_irrefl _) (hbetween _ hi).1
  have hrnot : rightSentinel ∉ T := fun hi => (lt_irrefl _) (hbetween _ hi).2
  have hleftBody := h.core_decomposition T leftSentinel
  rw [ite_eq_right hlnot, hleft.2] at hleftBody
  have hbodyPrefix : leftGuard <+: (signedOcc T leftSentinel).2.1 := by
    exact hleftGuard.trans ⟨signedRight T leftSentinel, hleftBody.symm⟩
  have hleftWord := ((isMaximalRankOccurrence_iff n r _ _ _ _).mp
    (h.side T leftSentinel).maximal).2.1
  have hprefix : (signedOcc ∅ leftSentinel).1 ++ leftGuard <+: (words T).toWord := by
    obtain ⟨Q, hQ⟩ := hbodyPrefix
    refine ⟨Q ++ (signedOcc T leftSentinel).2.2, ?_⟩
    simpa only [hleft.1, ← hQ, List.append_assoc] using hleftWord.symm
  obtain ⟨P, hP⟩ := h.exists_prefix_at_left_mask_guard rightSentinel rightGuard hrightGuard T
    (fun i hi => (hbetween i hi).2)
  have hrightBody := h.core_decomposition T rightSentinel
  rw [ite_eq_right hrnot, hright.2] at hrightBody
  have hguardRightBody : rightGuard <:+ (signedOcc T rightSentinel).2.1 :=
    hrightGuard.trans ⟨signedLeft T rightSentinel, by
      simpa only [List.append_assoc] using hrightBody.symm⟩
  have hRlen := hguardRightBody.length_le
  have hLlen := hbodyPrefix.length_le
  have hrightWord := congrArg List.length
    (((isMaximalRankOccurrence_iff n r _ _ _ _).mp (h.side T rightSentinel).maximal).2.1)
  have hPlen := congrArg List.length hP
  have hgap := hsep.end_lt_start hn
  have hprefixLen : ((signedOcc ∅ leftSentinel).1 ++ leftGuard).length ≤ P.length := by
    simp only [List.length_append, hright.1] at hrightWord hPlen
    simp only [List.length_append, ← hleft.1]
    omega
  have hPprefix : P <+: (words T).toWord :=
    ⟨rightGuard ++ (signedOcc ∅ rightSentinel).2.2, by simpa only [List.append_assoc] using hP.symm⟩
  obtain ⟨middle, hmiddle⟩ := List.prefix_of_prefix_length_le hprefix hPprefix hprefixLen
  refine ⟨middle, ?_⟩
  simpa only [← hmiddle, List.append_assoc] using hP

theorem rank_signed_mark_inside_sentinel_window
    (leftSentinel rightSentinel j : Fin N) (T : Finset (Fin N))
    (hbetween : ∀ i ∈ T, leftSentinel < i ∧ i < rightSentinel)
    (hlj : leftSentinel < j) (hjr : j < rightSentinel)
    (common : List (Fin m × Bool))
    (hword : (words T).toWord = (signedOcc ∅ leftSentinel).1 ++ common ++
      (signedOcc ∅ rightSentinel).2.2) :
    (signedOcc ∅ leftSentinel).1.length < (signedOcc T j).1.length ∧
      (signedOcc T j).1.length + (signedOcc T j).2.1.length <
        (signedOcc ∅ leftSentinel).1.length + common.length := by
  have hleft := h.left_context_and_cap_eq_empty_of_right_mask leftSentinel T
    (fun i hi => (hbetween i hi).1)
  have hright := h.right_context_and_cap_eq_empty_of_left_mask rightSentinel T
    (fun i hi => (hbetween i hi).2)
  refine ⟨by simpa only [hleft.1] using (h.ordered T) hlj, ?_⟩
  have hend := (show IsMaximalRankOccurrence _ _ _ _ _ _ from (h.side T
      j).maximal).end_lt_of_start_lt _ _ _ _ _ _ _
    (h.side T rightSentinel).maximal ((h.ordered T) hjr)
  have hrightWord := congrArg List.length
    (((isMaximalRankOccurrence_iff n r _ _ _ _).mp (h.side T rightSentinel).maximal).2.1)
  have hlen := congrArg List.length hword
  simp only [List.length_append, hright.1] at hrightWord hlen
  omega

end OneFamilySentinels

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

private theorem guarded_window_own_mark_eq
    (T : Finset (Fin N)) (S : Finset (Fin M)) (i : Fin N) (j : Fin M)
    (hi : i ∉ T) (hj : j ∉ S)
    (head head' before : List (Fin m × Bool))
    (hleft : (signedOcc T i).1 = head ++ before)
    (hleft' : (otherSignedOcc S j).1 = head' ++ before)
    (hbody : (signedOcc T i).2.1 = (otherSignedOcc S j).2.1)
    (hroot : signedRoots T i = otherSignedRoots S j)
    (common right right' : List (Fin m × Bool))
    (hword : (words (insert i T)).toWord = head ++ common ++ right)
    (hword' : (otherWords (insert j S)).toWord = head' ++ common ++ right')
    (hinside : head.length < (signedOcc (insert i T) i).1.length ∧
      (signedOcc (insert i T) i).1.length + (signedOcc (insert i T) i).2.1.length <
        head.length + common.length)
    (hinside' : head'.length < (otherSignedOcc (insert j S) j).1.length ∧
      (otherSignedOcc (insert j S) j).1.length + (otherSignedOcc (insert j S) j).2.1.length <
        head'.length + common.length) :
    ∃ P : List (Fin m × Bool),
      (signedOcc (insert i T) i).1 = head ++ P ∧
      (otherSignedOcc (insert j S) j).1 = head' ++ P ∧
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
  have h₁ : RankComplementDiagramHypotheses m n r (head ++ before) V.toWord
      (words (insert i T)) p₁ d₁₁ d₁₂ d₁₃ e₁ (signedRoots (insert i T) i)
      middle₁ tail₁ (signedOcc (insert i T) i) a.toWord.length := by
    simpa only [V, a, Finset.erase_insert hi, ← horig.1, ← horig.2,
      hside.period_length, hleft] using hdiag₁
  have h₂ : RankComplementDiagramHypotheses m n r (head' ++ before) V.toWord
      (otherWords (insert j S)) p₂ d₂₁ d₂₂ d₂₃ e₂ (otherSignedRoots (insert j S) j)
      middle₂ tail₂ (otherSignedOcc (insert j S) j) a.toWord.length := by
    simpa only [V, a, hbody, hroot, Finset.erase_insert hj, ← hotherOrig.1,
      ← hotherOrig.2, hotherSide.period_length, hleft'] using hdiag₂
  let B := fun t : Bool => if t then otherWords (insert j S) else words (insert i T)
  let H := fun t : Bool => if t then head' else head
  let R := fun t : Bool => if t then right' else right
  let observer := fun t : Bool => if t then otherSignedOcc (insert j S) j else signedOcc (insert i
      T) i
  let root := fun t : Bool => if t then otherSignedRoots (insert j S) j else signedRoots (insert i
      T) i
  obtain ⟨P, _Q, _, hall⟩ := rank_complement_witness_middle_data_eq
    m n hm hn hbound r hr hprev a⁻¹ haInv before V.toWord common n hVprefix hVlong B
    (h.side (insert i T) i).canonical H R
    (fun t => by cases t <;> simp only [B, H, R, Bool.false_eq_true, ite_false, ite_true] <;>
        assumption)
    (fun t => if t then p₂ else p₁) (fun t => if t then d₂₁ else d₁₁)
    (fun t => if t then d₂₂ else d₁₂) (fun t => if t then d₂₃ else d₁₃)
    (fun t => if t then e₂ else e₁) root
    (fun t => if t then middle₂ else middle₁) (fun t => if t then tail₂ else tail₁) observer
    (fun t => by
      cases t
      · simpa only [B, H, root, observer, Bool.false_eq_true, ite_false,
          FreeGroup.toWord_inv, FreeGroup.invRev_length] using h₁
      · simpa only [B, H, root, observer, ite_true,
          FreeGroup.toWord_inv, FreeGroup.invRev_length] using h₂)
    (fun t => by cases t with
      | false => exact hinside.1
      | true => exact hinside'.1)
    (fun t => by cases t with
      | false => exact hinside.2
      | true => exact hinside'.2)
  have hfalse := hall false
  have htrue := hall true
  simp only [observer, H, R, root, Bool.false_eq_true, ite_false, ite_true] at hfalse htrue
  exact ⟨P, congrArg (fun t => t.1) hfalse.1, congrArg (fun t => t.1) htrue.1,
    (congrArg (fun t => t.2.1) htrue.1).symm, htrue.2.symm⟩

/-- The two external heads may differ by a nontrivial period displacement.
Actual guards at every corner retain only the local window. Relative source
cuts give the same conjugated action INSIDE that window, so old quotient
classification and IH11 identify its central word, and actual maximal
endpoint/diagram uniqueness identifies every signed marked row. -/
theorem rank_signed_window_cubes_eq_of_guarded_contexts
    {K : ℕ} (f : Fin K → Fin N) (g : Fin K → Fin M)
    (hf : StrictMono f) (hg : StrictMono g)
    (b c : FreeGroup (Fin m)) (hb : IsPrimitive b) (hc : IsPrimitive c)
    (hbnot : b ^ n ∉ (⋃ i ≤ r - 1, relators n i))
    (hcnot : c ^ n ∉ (⋃ i ≤ r - 1, relators n i))
    (head head' right right' : List (Fin m × Bool))
    (hguardAt : ∀ T : Finset (Fin K), ∃ Q : List (Fin m × Bool),
      (words (T.image f)).toWord = head ++ (List.replicate 15 b.toWord).flatten ++
        Q ++ (List.replicate 15 c.toWord).flatten ++ right)
    (hotherGuardAt : ∀ T : Finset (Fin K), ∃ Q : List (Fin m × Bool),
      (otherWords (T.image g)).toWord = head' ++ (List.replicate 15 b.toWord).flatten ++
        Q ++ (List.replicate 15 c.toWord).flatten ++ right')
    (inside : ∀ (T : Finset (Fin K)) (Q : List (Fin m × Bool)),
      (words (T.image f)).toWord = head ++ (List.replicate 15 b.toWord).flatten ++
        Q ++ (List.replicate 15 c.toWord).flatten ++ right →
      ∀ k, head.length < (signedOcc (T.image f) (f k)).1.length ∧
        (signedOcc (T.image f) (f k)).1.length + (signedOcc (T.image f) (f k)).2.1.length <
          head.length + ((List.replicate 15 b.toWord).flatten ++ Q ++
            (List.replicate 15 c.toWord).flatten).length)
    (otherInside : ∀ (T : Finset (Fin K)) (Q : List (Fin m × Bool)),
      (otherWords (T.image g)).toWord = head' ++ (List.replicate 15 b.toWord).flatten ++
        Q ++ (List.replicate 15 c.toWord).flatten ++ right' →
      ∀ k, head'.length < (otherSignedOcc (T.image g) (g k)).1.length ∧
        (otherSignedOcc (T.image g) (g k)).1.length + (otherSignedOcc (T.image g)
            (g k)).2.1.length <
          head'.length + ((List.replicate 15 b.toWord).flatten ++ Q ++
            (List.replicate 15 c.toWord).flatten).length)
    (P : List (Fin m × Bool))
    (hbase : (words ∅).toWord = head ++ (List.replicate 15 b.toWord).flatten ++
      P ++ (List.replicate 15 c.toWord).flatten ++ right)
    (hotherBase : (otherWords ∅).toWord = head' ++ (List.replicate 15 b.toWord).flatten ++
      P ++ (List.replicate 15 c.toWord).flatten ++ right')
    (hinitial : ∀ k, ∃ U : List (Fin m × Bool),
      (signedOcc ∅ (f k)).1 = head ++ U ∧ (otherSignedOcc ∅ (g k)).1 = head' ++ U ∧
      (signedOcc ∅ (f k)).2.1 = (otherSignedOcc ∅ (g k)).2.1 ∧
      signedRoots ∅ (f k) = otherSignedRoots ∅ (g k)) :
    ∀ T : Finset (Fin K), ∃ Q : List (Fin m × Bool),
      (words (T.image f)).toWord = head ++ (List.replicate 15 b.toWord).flatten ++
        Q ++ (List.replicate 15 c.toWord).flatten ++ right ∧
      (otherWords (T.image g)).toWord = head' ++ (List.replicate 15 b.toWord).flatten ++
        Q ++ (List.replicate 15 c.toWord).flatten ++ right' ∧
      ∀ k, ∃ U : List (Fin m × Bool),
        (signedOcc (T.image f) (f k)).1 = head ++ U ∧
        (otherSignedOcc (T.image g) (g k)).1 = head' ++ U ∧
        (signedOcc (T.image f) (f k)).2.1 = (otherSignedOcc (T.image g) (g k)).2.1 ∧
        signedRoots (T.image f) (f k) = otherSignedRoots (T.image g) (g k) := by
  classical
  let leftGuard := (List.replicate 15 b.toWord).flatten
  let rightGuard := (List.replicate 15 c.toWord).flatten
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨P, by simpa only [Finset.image_empty] using hbase,
      by simpa only [Finset.image_empty] using hotherBase,
      by simpa only [Finset.image_empty] using hinitial⟩
  | @insert i T hi ih =>
    obtain ⟨Q, hword, hword', hmarks⟩ := ih
    let S := T.image f
    let S' := T.image g
    have hiS : f i ∉ S := by
      intro hmem
      obtain ⟨k, hk, hki⟩ := Finset.mem_image.mp hmem
      exact hi ((hf.injective hki) ▸ hk)
    have hiS' : g i ∉ S' := by
      intro hmem
      obtain ⟨k, hk, hki⟩ := Finset.mem_image.mp hmem
      exact hi ((hg.injective hki) ▸ hk)
    obtain ⟨R, hnext⟩ := hguardAt (insert i T)
    obtain ⟨R', hnext'⟩ := hotherGuardAt (insert i T)
    have hnextS : (words (insert (f i) S)).toWord =
        head ++ leftGuard ++ R ++ rightGuard ++ right := by
      simpa only [Finset.image_insert, S] using hnext
    have hnextS' : (otherWords (insert (g i) S')).toWord =
        head' ++ leftGuard ++ R' ++ rightGuard ++ right' := by
      simpa only [Finset.image_insert, S'] using hnext'
    obtain ⟨U, hLi, hLi', hbodyi, hrooti⟩ := hmarks i
    have hLiS : (signedOcc S (f i)).1 = head ++ U := hLi
    let G := FreeGroup.mk U * (signedRoots S (f i) ^ n)⁻¹ * (FreeGroup.mk U)⁻¹
    have hnormal : words (insert (f i) S) = rankCanonicalForm n (r - 1)
        (FreeGroup.mk head * G * (FreeGroup.mk head)⁻¹ * words S) := by
      have hw := ((isMaximalRankOccurrence_iff n r _ _ _ _).mp (h.side S (f i)).maximal).2.1
      have hfactor : words S = FreeGroup.mk (signedOcc S (f i)).1 *
          FreeGroup.mk (signedOcc S (f i)).2.1 * FreeGroup.mk (signedOcc S (f i)).2.2 := by
        simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hw
      rw [show words (insert (f i) S) = _ from by
        simpa only [ite_eq_right hiS] using (h.side S (f i)).output]
      congr 1
      simp only [G, hfactor, hLiS, ← FreeGroup.mul_mk, mul_assoc, inv_mul_cancel_left]
    have hnormal' : otherWords (insert (g i) S') = rankCanonicalForm n (r - 1)
        (FreeGroup.mk head' * G * (FreeGroup.mk head')⁻¹ * otherWords S') := by
      have hw := ((isMaximalRankOccurrence_iff n r _ _ _ _).mp (hother.side S' (g i)).maximal).2.1
      have hfactor : otherWords S' = FreeGroup.mk (otherSignedOcc S' (g i)).1 *
          FreeGroup.mk (otherSignedOcc S' (g i)).2.1 * FreeGroup.mk (otherSignedOcc S'
              (g i)).2.2 := by
        simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hw
      rw [show otherWords (insert (g i) S') = _ from by
        simpa only [ite_eq_right hiS'] using (hother.side S' (g i)).output]
      congr 1
      simp only [G, hfactor, hLi', hrooti, S, S', ← FreeGroup.mul_mk,
        mul_assoc, inv_mul_cancel_left]
    have hclass := guarded_window_middle_coset_of_normalized_left_action (hprev (r - 1) le_rfl)
      (words S) (words (insert (f i) S)) G head leftGuard Q R rightGuard right
      hword hnextS hnormal
    have hclass' := guarded_window_middle_coset_of_normalized_left_action (hprev (r - 1) le_rfl)
      (otherWords S') (otherWords (insert (g i) S')) G head' leftGuard Q R' rightGuard right'
      hword' hnextS' hnormal'
    have hRR := literal_middle_eq_of_two_canonical_guards_and_class_eq (hprev (r - 1) le_rfl)
      b c hb hc hbnot hcnot (words (insert (f i) S)) (otherWords (insert (g i) S'))
      (h.side (insert (f i) S) (f i)).canonical (hother.side (insert (g i) S') (g i)).canonical
      head R right head' R' right' hnextS hnextS' (mul_left_cancel (hclass.trans hclass'.symm))
    rw [← hRR] at hnextS'
    have hnew : (words ((insert i T).image f)).toWord =
        head ++ leftGuard ++ R ++ rightGuard ++ right := hnext
    have hnew' : (otherWords ((insert i T).image g)).toWord =
        head' ++ leftGuard ++ R ++ rightGuard ++ right' := by
      simpa only [Finset.image_insert, S'] using hnextS'
    refine ⟨R, hnew, hnew', ?_⟩
    intro k
    by_cases hki : k = i
    · subst k
      have hown := guarded_window_own_mark_eq h hother hupper hm hn hbound hr hprev
        S S' (f i) (g i) hiS hiS' head head' U hLi hLi' hbodyi hrooti
        (leftGuard ++ R ++ rightGuard) right right'
        (by simpa only [List.append_assoc] using hnextS)
        (by simpa only [List.append_assoc] using hnextS')
        (by simpa only [Finset.image_insert, S] using inside (insert i T) R hnew i)
        (by simpa only [Finset.image_insert, S'] using otherInside (insert i T) R hnew' i)
      simpa only [Finset.image_insert, S, S'] using hown
    · obtain ⟨oldU, hLold, hLother, hbodyOld, _⟩ := hmarks k
      have hLotherS : (otherSignedOcc S' (g k)).1 = head' ++ oldU := hLother
      have hface := h.face S (f i) hiS (f k) (fun heq => hki (hf.injective heq))
      have hface' := hother.face S' (g i) hiS' (g k) (fun heq => hki (hg.injective heq))
      obtain ⟨oldP, oldQ, hcommon, _, _, hLP, hRQ, _⟩ := (show IsMaximalRankOccurrence _ _ _ _ _ _
          from (h.side S (f k)).maximal).in_common_middle
        m n hm hn hbound r hprev (words S) (otherWords S')
        (signedOcc S (f k)).1 (signedOcc S (f k)).2.1 (signedOcc S (f k)).2.2
        head right head' right' (leftGuard ++ Q ++ rightGuard)
        (by simpa only [List.append_assoc] using hword)
        (by simpa only [List.append_assoc] using hword')
        (inside T Q hword k).1 (inside T Q hword k).2
      have hPU : oldP = oldU := List.append_cancel_left (hLP.symm.trans hLold)
      have hrightOther : (otherSignedOcc S' (g k)).2.2 = oldQ ++ right' := by
        have hw := ((isMaximalRankOccurrence_iff n r _ _ _ _).mp (hother.side S' (g k)).maximal).2.1
        have hw' : (otherWords S').toWord = ((head' ++ oldU) ++
            (otherSignedOcc S' (g k)).2.1) ++ (otherSignedOcc S' (g k)).2.2 := by
          simpa only [hLotherS] using hw
        apply List.append_cancel_left (as := (head' ++ oldU) ++ (otherSignedOcc S' (g k)).2.1)
        rw [← hw']
        calc
          _ = head' ++ (leftGuard ++ Q ++ rightGuard) ++ right' := by
            simpa only [List.append_assoc] using hword'
          _ = _ := by rw [hcommon, hPU, hbodyOld]; simp only [S', List.append_assoc]
      obtain ⟨newP, newQ, _, _, _, hLnew, hRnew, hmax⟩ :=
        (show IsMaximalRankOccurrence _ _ _ _ _ _ from (h.side (insert (f i) S)
            (f k)).maximal).in_common_middle
          m n hm hn hbound r hprev (words (insert (f i) S)) (otherWords (insert (g i) S'))
          (signedOcc (insert (f i) S) (f k)).1 (signedOcc (insert (f i) S) (f k)).2.1
          (signedOcc (insert (f i) S) (f k)).2.2 head right head' right'
          (leftGuard ++ R ++ rightGuard)
          (by simpa only [List.append_assoc] using hnextS)
          (by simpa only [List.append_assoc] using hnextS')
          (by simpa only [Finset.image_insert, S] using (inside (insert i T) R hnew k).1)
          (by simpa only [Finset.image_insert, S] using (inside (insert i T) R hnew k).2)
      have hctx : head' ++ newP = (otherSignedOcc (insert (g i) S') (g k)).1 ∨
          newQ ++ right' = (otherSignedOcc (insert (g i) S') (g k)).2.2 := by
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · have hnewP : newP = oldU := List.append_cancel_left
            (hLnew.symm.trans (((hface.before_context (hf hlt)).1).trans hLold))
          exact Or.inl (by rw [hnewP, (hface'.before_context (hg hlt)).1, hLother])
        · have hnewQ : newQ = oldQ := by
            apply List.append_cancel_right (bs := right)
            rw [← hRnew, (hface.after_context (hf hgt)).1, hRQ]
          exact Or.inr (by rw [hnewQ, (hface'.after_context (hg hgt)).1, hrightOther])
      obtain ⟨K₁, hp₁⟩ := (h.side (insert (f i) S) (f k)).fractional
      obtain ⟨K₂, hp₂⟩ := (hother.side (insert (g i) S') (g k)).fractional
      have hdata := maximal_rank_occurrence_data_eq_of_common_context n r (by omega) hr
        (otherWords (insert (g i) S'))
        (head' ++ newP, (signedOcc (insert (f i) S) (f k)).2.1, newQ ++ right')
        (otherSignedOcc (insert (g i) S') (g k))
        (signedRoots (insert (f i) S) (f k)) (otherSignedRoots (insert (g i) S') (g k)) K₁ K₂
        hmax (hother.side (insert (g i) S') (g k)).maximal
        (h.side (insert (f i) S) (f k)).relator (hother.side (insert (g i) S') (g k)).relator
        hp₁ hp₂ (by simpa only [(h.side (insert (f i) S) (f k)).period_length] using
          (h.side (insert (f i) S) (f k)).lower) hctx
      exact ⟨newP, by simpa only [Finset.image_insert, S] using hLnew,
        by simpa only [Finset.image_insert, S'] using (congrArg (fun t => t.1) hdata.1).symm,
        by simpa only [Finset.image_insert, S, S'] using congrArg (fun t => t.2.1) hdata.1,
        by simpa only [Finset.image_insert, S, S'] using hdata.2⟩

/-- Genuine unturned nonadjacent family sentinels construct every guard
window and every strict endpoint bound used above. In particular their
actual isolation proves disjointness of the retained two guards; a
concatenation of independently retained guards is never assumed. -/
theorem rank_signed_window_cubes_eq_of_family_sentinels
    [DecidableRel E] [DecidableRel otherE]
    {A otherA : FreeGroup (Fin m)}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {otherCores : Fin M → List (Fin m × Bool)} {otherCoreRoots : Fin M → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {otherFamilyLeft otherFamilyRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    (hCert : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hOtherCert : RankCertificationFamilyHypotheses m n r M otherA otherE otherLengths otherCores
        otherCoreRoots
      otherWords otherFamilyOcc otherFamilyRoots otherFamilyLeft otherFamilyRight otherSideOcc
          otherSideRoots)
    {K : ℕ} (f : Fin K → Fin N) (g : Fin K → Fin M)
    (hf : StrictMono f) (hg : StrictMono g)
    (leftSentinel rightSentinel : Fin N) (otherLeftSentinel otherRightSentinel : Fin M)
    (horder : leftSentinel < rightSentinel) (hotherOrder : otherLeftSentinel < otherRightSentinel)
    (hnonedge : ¬E leftSentinel rightSentinel)
    (hotherNonedge : ¬otherE otherLeftSentinel otherRightSentinel)
    (hbetween : ∀ k, leftSentinel < f k ∧ f k < rightSentinel)
    (hotherBetween : ∀ k, otherLeftSentinel < g k ∧ g k < otherRightSentinel)
    (b c : FreeGroup (Fin m)) (hb : IsPrimitive b) (hc : IsPrimitive c)
    (hbnot : b ^ n ∉ (⋃ i ≤ r - 1, relators n i))
    (hcnot : c ^ n ∉ (⋃ i ≤ r - 1, relators n i))
    (hleftGuard : (List.replicate 15 b.toWord).flatten <+:
      signedLeft ∅ leftSentinel ++ sideCores leftSentinel false)
    (hrightGuard : (List.replicate 15 c.toWord).flatten <:+
      sideCores rightSentinel false ++ signedRight ∅ rightSentinel)
    (hotherLeftGuard : (List.replicate 15 b.toWord).flatten <+:
      otherSignedLeft ∅ otherLeftSentinel ++ otherSideCores otherLeftSentinel false)
    (hotherRightGuard : (List.replicate 15 c.toWord).flatten <:+
      otherSideCores otherRightSentinel false ++ otherSignedRight ∅ otherRightSentinel)
    (P : List (Fin m × Bool))
    (hbase : (words ∅).toWord = (signedOcc ∅ leftSentinel).1 ++
      (List.replicate 15 b.toWord).flatten ++ P ++ (List.replicate 15 c.toWord).flatten ++
        (signedOcc ∅ rightSentinel).2.2)
    (hotherBase : (otherWords ∅).toWord = (otherSignedOcc ∅ otherLeftSentinel).1 ++
      (List.replicate 15 b.toWord).flatten ++ P ++ (List.replicate 15 c.toWord).flatten ++
        (otherSignedOcc ∅ otherRightSentinel).2.2)
    (hinitial : ∀ k, ∃ U : List (Fin m × Bool),
      (signedOcc ∅ (f k)).1 = (signedOcc ∅ leftSentinel).1 ++ U ∧
      (otherSignedOcc ∅ (g k)).1 = (otherSignedOcc ∅ otherLeftSentinel).1 ++ U ∧
      (signedOcc ∅ (f k)).2.1 = (otherSignedOcc ∅ (g k)).2.1 ∧
      signedRoots ∅ (f k) = otherSignedRoots ∅ (g k)) :
    ∀ T : Finset (Fin K), ∃ Q : List (Fin m × Bool),
      (words (T.image f)).toWord = (signedOcc ∅ leftSentinel).1 ++
        (List.replicate 15 b.toWord).flatten ++ Q ++ (List.replicate 15 c.toWord).flatten ++
          (signedOcc ∅ rightSentinel).2.2 ∧
      (otherWords (T.image g)).toWord = (otherSignedOcc ∅ otherLeftSentinel).1 ++
        (List.replicate 15 b.toWord).flatten ++ Q ++ (List.replicate 15 c.toWord).flatten ++
          (otherSignedOcc ∅ otherRightSentinel).2.2 ∧
      ∀ k, ∃ U : List (Fin m × Bool),
        (signedOcc (T.image f) (f k)).1 = (signedOcc ∅ leftSentinel).1 ++ U ∧
        (otherSignedOcc (T.image g) (g k)).1 = (otherSignedOcc ∅ otherLeftSentinel).1 ++ U ∧
        (signedOcc (T.image f) (f k)).2.1 = (otherSignedOcc (T.image g) (g k)).2.1 ∧
        signedRoots (T.image f) (f k) = otherSignedRoots (T.image g) (g k) := by
  classical
  have hmask (T : Finset (Fin K)) : ∀ i ∈ T.image f, leftSentinel < i ∧ i < rightSentinel := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact hbetween k
  have hmask' (T : Finset (Fin K)) : ∀ i ∈ T.image g,
      otherLeftSentinel < i ∧ i < otherRightSentinel := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact hotherBetween k
  have hsep (T : Finset (Fin K)) : IsRankIsolatedToRight n r (words (T.image f))
      (signedOcc (T.image f) leftSentinel) (signedOcc (T.image f) rightSentinel) := by
    have hl : leftSentinel ∉ T.image f := fun hi => (lt_irrefl _) (hmask T _ hi).1
    have hr : rightSentinel ∉ T.image f := fun hi => (lt_irrefl _) (hmask T _ hi).2
    have hposl := (h.side (T.image f) leftSentinel).unprocessed hl
    have hposr := (h.side (T.image f) rightSentinel).unprocessed hr
    have hs := (hCert.stage (T.image f)).separated leftSentinel
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hl⟩) rightSentinel
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩) horder hnonedge
    simpa only [← hposl.1, ← hposr.1] using hs
  have hsep' (T : Finset (Fin K)) : IsRankIsolatedToRight n r (otherWords (T.image g))
      (otherSignedOcc (T.image g) otherLeftSentinel) (otherSignedOcc (T.image g)
          otherRightSentinel) := by
    have hl : otherLeftSentinel ∉ T.image g := fun hi => (lt_irrefl _) (hmask' T _ hi).1
    have hr : otherRightSentinel ∉ T.image g := fun hi => (lt_irrefl _) (hmask' T _ hi).2
    have hposl := (hother.side (T.image g) otherLeftSentinel).unprocessed hl
    have hposr := (hother.side (T.image g) otherRightSentinel).unprocessed hr
    have hs := (hOtherCert.stage (T.image g)).separated otherLeftSentinel
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hl⟩) otherRightSentinel
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩) hotherOrder hotherNonedge
    simpa only [← hposl.1, ← hposr.1] using hs
  apply rank_signed_window_cubes_eq_of_guarded_contexts h hother hupper hm hn hbound hr hprev
    f g hf hg b c hb hc hbnot hcnot (signedOcc ∅ leftSentinel).1
      (otherSignedOcc ∅ otherLeftSentinel).1 (signedOcc ∅ rightSentinel).2.2
      (otherSignedOcc ∅ otherRightSentinel).2.2
      (fun T => rank_exists_guarded_middle_at_separated_sentinels h (by omega) leftSentinel
          rightSentinel
        _ _ hleftGuard hrightGuard (T.image f) (hmask T) (hsep T))
      (fun T => rank_exists_guarded_middle_at_separated_sentinels hother (by omega)
          otherLeftSentinel otherRightSentinel
        _ _ hotherLeftGuard hotherRightGuard (T.image g) (hmask' T) (hsep' T))
      _ _ P hbase hotherBase hinitial
  · intro T Q hword k
    exact rank_signed_mark_inside_sentinel_window h leftSentinel rightSentinel (f k) (T.image f)
      (hmask T) (hbetween k).1 (hbetween k).2 _ (by simpa only [List.append_assoc] using hword)
  · intro T Q hword k
    exact rank_signed_mark_inside_sentinel_window hother otherLeftSentinel otherRightSentinel
        (g k) (T.image g)
      (hmask' T) (hotherBetween k).1 (hotherBetween k).2 _ (by simpa only [List.append_assoc]
          using hword)

end TwoFamilies

end BurnsideX.Proof
