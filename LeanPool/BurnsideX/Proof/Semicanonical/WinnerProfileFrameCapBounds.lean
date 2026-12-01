/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationSignedCosts

/-! # One-sided profile endpoints vary by fewer than thirty-one periods -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- If at most one label affects a word, two finite corners differ by less
than one face's bound. Comparing each corner separately with the empty
corner would incorrectly charge the single relevant label twice. -/
theorem finite_single_neighbour_word_diameter {ι α : Type*} [DecidableEq ι]
    (p : ι → Prop) (S : Finset ι) (word : Finset ι → List α)
    (d : ℕ) (hd : 0 < d)
    (hunique : ∀ i ∈ S, ∀ k ∈ S, p i → p k → i = k)
    (hlocal : ∀ T ⊆ S, ∀ i ∈ S \ T, ¬p i → word (insert i T) = word T)
    (hstep : ∀ i ∈ S, p i →
      (word ∅).length < (word {i}).length + 31 * d ∧
      (word {i}).length < (word ∅).length + 31 * d)
    (T U : Finset ι) (hT : T ⊆ S) (hU : U ⊆ S) :
    (word T).length < (word U).length + 31 * d ∧
      (word U).length < (word T).length + 31 * d := by
  classical
  by_cases hp : ∃ i ∈ S, p i
  · obtain ⟨i, hi, hpi⟩ := hp
    have hfilter (V : Finset ι) (hV : V ⊆ S) :
        V.filter p = if i ∈ V then {i} else ∅ := by
      ext k
      by_cases hiV : i ∈ V
      · simp only [ite_eq_left hiV, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun hk => (hunique k (hV hk.1) i hi hk.2 hpi), fun hki => hki ▸ ⟨hiV, hpi⟩⟩
      · simp only [ite_eq_right hiV, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hk hpk
        exact hiV ((hunique k (hV hk) i hi hpk hpi) ▸ hk)
    have hTword := (finite_subset_locality p S word hlocal T hT).trans
      (congrArg word (hfilter T hT))
    have hUword := (finite_subset_locality p S word hlocal U hU).trans
      (congrArg word (hfilter U hU))
    rw [hTword, hUword]
    have hbound := hstep i hi hpi
    by_cases hiT : i ∈ T <;> by_cases hiU : i ∈ U <;>
      simp only [hiT, hiU, ite_true, ite_false] <;> omega
  · have hfalse : ∀ i ∈ S, ¬p i := fun i hi hpi => hp ⟨i, hi, hpi⟩
    have hempty (V : Finset ι) (hV : V ⊆ S) : V.filter p = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro i hi
      exact hfalse i (hV hi)
    have hTword := (finite_subset_locality p S word hlocal T hT).trans (congrArg word (hempty T hT))
    have hUword := (finite_subset_locality p S word hlocal U hU).trans (congrArg word (hempty U hU))
    rw [hTword, hUword]
    constructor <;> omega

section

variable {m n r N : ℕ} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)

include hSigned hE

omit [DecidableRel E] in
/-- A left cap ignores every label other than the actual predecessor, and
a right cap ignores every label other than the actual successor. -/
theorem rank_signed_profile_cap_face_locality (j : Fin N) (T : Finset (Fin N))
    (hT : T ⊆ Finset.univ.erase j) (i : Fin N) (hi : i ∈ Finset.univ.erase j \ T) :
    (¬i ⋖ j → signedLeft (insert i T) j = signedLeft T j) ∧
      (¬j ⋖ i → signedRight (insert i T) j = signedRight T j) := by
  have ht := rank_certification_signed_face_at_fixed_side hSigned false j T hT i hi
  simp only [Bool.false_eq_true, ite_false] at ht
  have hij : i ≠ j := Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hi).1
  rcases lt_or_gt_of_ne hij with hij | hji
  · refine ⟨?_, fun _ => (ht.after_context hij).2⟩
    intro hnot
    have hnotE : ¬E i j := by
      intro he
      rcases (hE i j).mp he with hc | hc
      · exact hnot hc
      · exact lt_asymm hij hc.lt
    exact (ht.noninteracting hnotE).2.2.1
  · refine ⟨fun _ => (ht.before_context hji).2, ?_⟩
    intro hnot
    have hnotE : ¬E i j := by
      intro he
      rcases (hE i j).mp he with hc | hc
      · exact lt_asymm hji hc.lt
      · exact hnot hc
    exact (ht.noninteracting hnotE).2.2.2

omit [DecidableRel E] in
/-- The actual left and right caps each vary by fewer than thirty-one
periods across any two unprocessed profile corners. Each axis charges only
its own single neighbouring label. -/
theorem rank_signed_profile_cap_diameter (hn : 0 < n) (hr : 0 < r)
    (j : Fin N) (T U : Finset (Fin N)) (hjT : j ∉ T) (hjU : j ∉ U) :
    ((signedLeft T j).length < (signedLeft U j).length + 31 * lengths j ∧
      (signedLeft U j).length < (signedLeft T j).length + 31 * lengths j) ∧
      ((signedRight T j).length < (signedRight U j).length + 31 * lengths j ∧
        (signedRight U j).length < (signedRight T j).length + 31 * lengths j) := by
  classical
  have hd := rank_certification_signed_period_length_pos hSigned hn hr j
  have hT : T ⊆ Finset.univ.erase j := fun i hi =>
    Finset.mem_erase.mpr ⟨fun heq => hjT (heq ▸ hi), Finset.mem_univ i⟩
  have hU : U ⊆ Finset.univ.erase j := fun i hi =>
    Finset.mem_erase.mpr ⟨fun heq => hjU (heq ▸ hi), Finset.mem_univ i⟩
  have hstep (i : Fin N) (hi : i ∈ Finset.univ.erase j) :=
    rank_certification_signed_face_at_fixed_side hSigned false j ∅ (Finset.empty_subset _) i
      (by simpa only [Finset.sdiff_empty] using hi)
  have hcore₀ := hSigned.core_decomposition ∅ j
  simp only [Finset.notMem_empty, ite_false] at hcore₀
  have hcore₁ (i : Fin N) (hi : i ∈ Finset.univ.erase j) :
      (signedOcc {i} j).2.1 = signedLeft {i} j ++ sideCores j false ++ signedRight {i} j := by
    have hne : j ≠ i := (Finset.ne_of_mem_erase hi).symm
    simpa only [Finset.mem_singleton, hne, ite_false] using hSigned.core_decomposition {i} j
  constructor
  · apply finite_single_neighbour_word_diameter (fun i => i ⋖ j) (Finset.univ.erase j)
      (fun V => signedLeft V j) (lengths j) hd
      (fun i _ k _ hi hk => hi.unique_left hk)
      (fun V hV i hi hnot => (rank_signed_profile_cap_face_locality hSigned hE j V hV i hi).1 hnot)
      ?_ T U hT hU
    intro i hi hij
    have ht := hstep i hi
    simp only [Bool.false_eq_true, ite_false, Finset.insert_empty] at ht
    have hsame := congrArg List.length (ht.after_context hij.lt).2
    have hzero := congrArg List.length hcore₀
    have hone := congrArg List.length (hcore₁ i hi)
    simp only [List.length_append] at hzero hone
    have hlo := ht.length_lower_change
    have hhi := ht.length_upper_change
    constructor <;> omega
  · apply finite_single_neighbour_word_diameter (fun i => j ⋖ i) (Finset.univ.erase j)
      (fun V => signedRight V j) (lengths j) hd
      (fun i _ k _ hi hk => hi.unique_right hk)
      (fun V hV i hi hnot => (rank_signed_profile_cap_face_locality hSigned hE j V hV i hi).2 hnot)
      ?_ T U hT hU
    intro i hi hji
    have ht := hstep i hi
    simp only [Bool.false_eq_true, ite_false, Finset.insert_empty] at ht
    have hsame := congrArg List.length (ht.before_context hji.lt).2
    have hzero := congrArg List.length hcore₀
    have hone := congrArg List.length (hcore₁ i hi)
    simp only [List.length_append] at hzero hone
    have hlo := ht.length_lower_change
    have hhi := ht.length_upper_change
    constructor <;> omega

end

end BurnsideX.Proof
