/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped054MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped138SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumPublic
public import LeanPool.Freely290.Candidate23CompactSmallNaturalTargets
public import LeanPool.Freely290.Candidate23CyclicGrouped286LargePublic
public import LeanPool.Freely290.Candidate23IndexedGrouped066SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible070LargePublic

/-! # Candidate 23 compact coset dispatch 29

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch29 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 928 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨928 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 134 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 134).target.val = 928 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 134).target = ⟨928 + 0, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped138Small_universal_of_comp 16 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 135 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 135).target.val = 930 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 135).target = ⟨928 + 2, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 195 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 195).target.val = 931 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 195).target = ⟨928 + 3, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 196 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 196).target.val = 932 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 196).target = ⟨928 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 136 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 136).target.val = 933 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 136).target = ⟨928 + 5, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 95 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 197 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 197).target.val = 935 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 197).target = ⟨928 + 7, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CompactNatural936_universal_of_comp hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 198 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 198).target.val = 937 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 198).target = ⟨928 + 9, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 137 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 137).target.val = 938 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 137).target = ⟨928 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 96 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 199 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 199).target.val = 940 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 199).target = ⟨928 + 12, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 200 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 200).target.val = 941 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 200).target = ⟨928 + 13, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 201 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 201).target.val = 942 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 201).target = ⟨928 + 14, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 138 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 138).target.val = 943 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 138).target = ⟨928 + 15, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 202 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 202).target.val = 944 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 202).target = ⟨928 + 16, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 203 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 203).target.val = 945 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 203).target = ⟨928 + 17, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 139 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 139).target.val = 946 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 139).target = ⟨928 + 18, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped138Small_universal_of_comp 17 hc f hf
  · exact candidate23CyclicGrouped286Large_universal_of_comp 7 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 140 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 140).target.val = 949 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 140).target = ⟨928 + 21, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped066Small_universal_of_comp 12 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 97 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 141 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 141).target.val = 952 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 141).target = ⟨928 + 24, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped138Small_universal_of_comp 18 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 204 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 204).target.val = 954 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 204).target = ⟨928 + 26, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 142 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 142).target.val = 955 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 142).target = ⟨928 + 27, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 98 hc f hf
  · exact candidate23IndexedDivisible070Large_universal_of_comp 2 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 205 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 205).target.val = 958 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 205).target = ⟨928 + 30, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 206 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 206).target.val = 959 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 206).target = ⟨928 + 31, hl⟩
      from Fin.ext indexMatches]
    exact hf

end Freely290
