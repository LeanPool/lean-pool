/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23CyclicGrouped286SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped054MicroPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MicroPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped238SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MicroPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible070SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped110SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped182LargePublic
public import LeanPool.Freely290.Candidate23CyclicGrouped182SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible042SmallPublic

/-! # Candidate 23 compact coset dispatch 12

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch12 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 384 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨384 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate23CyclicGrouped286Small_universal_of_comp 11 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 25 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 118 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 118).target.val = 386 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 118).target = ⟨384 + 2, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 26 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 53 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 53).target.val = 388 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 53).target = ⟨384 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 119 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 119).target.val = 389 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 119).target = ⟨384 + 5, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped070Micro_universal_of_comp 63 hc f hf
  · exact candidate23CyclicGrouped238Small_universal_of_comp 5 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 54 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 54).target.val = 392 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 54).target = ⟨384 + 8, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 120 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 120).target.val = 393 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 120).target = ⟨384 + 9, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 27 hc f hf
  · exact candidate23IndexedGrouped070Micro_universal_of_comp 64 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 121 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 121).target.val = 396 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 121).target = ⟨384 + 12, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 44 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 55 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 55).target.val = 398 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 55).target = ⟨384 + 14, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 122 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 122).target.val = 399 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 122).target = ⟨384 + 15, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 123 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 123).target.val = 400 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 123).target = ⟨384 + 16, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 28 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 29 hc f hf
  · exact candidate23IndexedDivisible070Small_universal_of_comp 7 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 56 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 56).target.val = 404 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 56).target = ⟨384 + 20, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 30 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 57 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 57).target.val = 406 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 57).target = ⟨384 + 22, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 16 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 58 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 58).target.val = 408 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 58).target = ⟨384 + 24, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped182Large_universal_of_comp 2 hc f hf
  · exact candidate23CyclicGrouped182Small_universal_of_comp 9 hc f hf
  · exact candidate23IndexedDivisible042Small_universal_of_comp 9 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 124 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 124).target.val = 412 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 124).target = ⟨384 + 28, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 31 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 59 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 59).target.val = 414 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 59).target = ⟨384 + 30, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 125 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 125).target.val = 415 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 125).target = ⟨384 + 31, hl⟩
      from Fin.ext indexMatches]
    exact hf

end Freely290
