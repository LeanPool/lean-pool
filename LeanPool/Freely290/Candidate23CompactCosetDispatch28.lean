/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped054MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible042SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible138SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped286SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped110SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped066SmallPublic

/-! # Candidate 23 compact coset dispatch 28

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch28 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 896 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨896 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 121 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 121).target.val = 896 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 121).target = ⟨896 + 0, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 90 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 91 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 186 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 186).target.val = 899 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 186).target = ⟨896 + 3, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 187 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 187).target.val = 900 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 187).target = ⟨896 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedDivisible042Small_universal_of_comp 21 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 122 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 122).target.val = 902 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 122).target = ⟨896 + 6, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 188 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 188).target.val = 903 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 188).target = ⟨896 + 7, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 123 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 123).target.val = 904 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 123).target = ⟨896 + 8, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 124 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 124).target.val = 905 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 124).target = ⟨896 + 9, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 189 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 189).target.val = 906 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 189).target = ⟨896 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 125 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 125).target.val = 907 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 125).target = ⟨896 + 11, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 126 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 126).target.val = 908 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 126).target = ⟨896 + 12, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedDivisible138Small_universal_of_comp 2 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 92 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 127 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 127).target.val = 911 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 127).target = ⟨896 + 15, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 37 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 93 hc f hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 39 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 128 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 128).target.val = 915 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 128).target = ⟨896 + 19, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 190 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 190).target.val = 916 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 190).target = ⟨896 + 20, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 191 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 191).target.val = 917 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 191).target = ⟨896 + 21, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 129 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 129).target.val = 918 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 129).target = ⟨896 + 22, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped066Small_universal_of_comp 11 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 192 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 192).target.val = 920 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 192).target = ⟨896 + 24, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 130 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 130).target.val = 921 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 130).target = ⟨896 + 25, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 131 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 131).target.val = 922 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 131).target = ⟨896 + 26, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 193 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 193).target.val = 923 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 193).target = ⟨896 + 27, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 132 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 132).target.val = 924 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 132).target = ⟨896 + 28, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 94 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 194 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 194).target.val = 926 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 194).target = ⟨896 + 30, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 133 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 133).target.val = 927 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 133).target = ⟨896 + 31, hl⟩
      from Fin.ext indexMatches]
    exact hf

end Freely290
