/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped054MicroPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped286SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped286LargePublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped110SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible042SmallPublic
public import LeanPool.Freely290.Candidate23CompactSmallNaturalTargets
public import LeanPool.Freely290.Candidate23IndexedGrouped138SmallPublic

/-! # Candidate 23 compact coset dispatch 13

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch13 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 416 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨416 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 126 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 126).target.val = 416 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 126).target = ⟨416 + 0, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 60 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 60).target.val = 417 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 60).target = ⟨416 + 1, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 61 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 61).target.val = 418 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 61).target = ⟨416 + 2, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 62 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 62).target.val = 419 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 62).target = ⟨416 + 3, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 127 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 127).target.val = 420 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 127).target = ⟨416 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 63 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 63).target.val = 421 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 63).target = ⟨416 + 5, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 12 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 128 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 128).target.val = 423 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 128).target = ⟨416 + 7, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 129 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 129).target.val = 424 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 129).target = ⟨416 + 8, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 13 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 64 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 64).target.val = 426 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 64).target = ⟨416 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped286Large_universal_of_comp 2 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 32 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 65 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 65).target.val = 429 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 65).target = ⟨416 + 13, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 130 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 130).target.val = 430 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 130).target = ⟨416 + 14, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 33 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 34 hc f hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 17 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 66 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 66).target.val = 434 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 66).target = ⟨416 + 18, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedDivisible042Small_universal_of_comp 10 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 131 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 131).target.val = 436 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 131).target = ⟨416 + 20, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 67 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 67).target.val = 437 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 67).target = ⟨416 + 21, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 132 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 132).target.val = 438 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 132).target = ⟨416 + 22, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 133 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 133).target.val = 439 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 133).target = ⟨416 + 23, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 14 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 134 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 134).target.val = 441 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 134).target = ⟨416 + 25, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 135 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 135).target.val = 442 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 135).target = ⟨416 + 26, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CompactNatural443_universal_of_comp hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 35 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 68 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 68).target.val = 445 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 68).target = ⟨416 + 29, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 136 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 136).target.val = 446 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 136).target = ⟨416 + 30, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped138Small_universal_of_comp 5 hc f hf

end Freely290
