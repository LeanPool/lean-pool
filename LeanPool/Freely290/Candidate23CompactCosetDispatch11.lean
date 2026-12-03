/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped042MicroPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped054MicroPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MicroPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped138SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped182LargePublic
public import LeanPool.Freely290.Candidate23IndexedGrouped110SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped182SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible042SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible070SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped238SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped286SmallPublic

/-! # Candidate 23 compact coset dispatch 11

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch11 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 352 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨352 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 41 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 107 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 107).target.val = 353 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 107).target = ⟨352 + 1, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped070Micro_universal_of_comp 59 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 108 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 108).target.val = 355 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 108).target = ⟨352 + 3, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 23 hc f hf
  · exact candidate23IndexedGrouped070Micro_universal_of_comp 60 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 109 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 109).target.val = 358 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 109).target = ⟨352 + 6, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped138Small_universal_of_comp 3 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 50 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 50).target.val = 360 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 50).target = ⟨352 + 8, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped182Large_universal_of_comp 1 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 110 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 110).target.val = 362 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 110).target = ⟨352 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 111 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 111).target.val = 363 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 111).target = ⟨352 + 11, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 51 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 51).target.val = 364 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 51).target = ⟨352 + 12, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 112 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 112).target.val = 365 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 112).target = ⟨352 + 13, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 24 hc f hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 15 hc f hf
  · exact candidate23CyclicGrouped182Small_universal_of_comp 8 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 113 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 113).target.val = 369 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 113).target = ⟨352 + 17, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 114 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 114).target.val = 370 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 114).target = ⟨352 + 18, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedDivisible042Small_universal_of_comp 8 hc f hf
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 42 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 115 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 115).target.val = 373 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 115).target = ⟨352 + 21, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 52 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 52).target.val = 374 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 52).target = ⟨352 + 22, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 43 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 116 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 116).target.val = 376 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 116).target = ⟨352 + 24, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped070Micro_universal_of_comp 61 hc f hf
  · exact candidate23IndexedGrouped138Small_universal_of_comp 4 hc f hf
  · exact candidate23IndexedDivisible070Small_universal_of_comp 6 hc f hf
  · exact candidate23CyclicGrouped238Small_universal_of_comp 4 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 117 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 117).target.val = 381 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 117).target = ⟨352 + 29, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 10 hc f hf
  · exact candidate23IndexedGrouped070Micro_universal_of_comp 62 hc f hf

end Freely290
