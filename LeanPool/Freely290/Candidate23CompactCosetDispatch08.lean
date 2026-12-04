/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MicroPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped054MicroPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped110SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MicroPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped182SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible138SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible070SmallPublic

/-! # Candidate 23 compact coset dispatch 08

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch08 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 256 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨256 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 13 hc f hf
  · exact candidate23IndexedGrouped070Micro_universal_of_comp 52 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 77 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 77).target.val = 258 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 77).target = ⟨256 + 2, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 10 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 78 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 78).target.val = 260 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 78).target = ⟨256 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 31 hc f hf
  · exact candidate23IndexedGrouped070Micro_universal_of_comp 53 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 79 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 79).target.val = 263 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 79).target = ⟨256 + 7, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 30 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 30).target.val = 264 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 30).target = ⟨256 + 8, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 32 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 31 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 31).target.val = 266 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 31).target = ⟨256 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 80 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 80).target.val = 267 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 80).target = ⟨256 + 11, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 81 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 81).target.val = 268 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 81).target = ⟨256 + 12, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped182Small_universal_of_comp 5 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 82 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 82).target.val = 270 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 82).target = ⟨256 + 14, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 32 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 32).target.val = 271 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 32).target = ⟨256 + 15, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 33 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 33).target.val = 272 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 33).target = ⟨256 + 16, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped182Small_universal_of_comp 6 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 83 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 83).target.val = 274 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 83).target = ⟨256 + 18, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 84 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 84).target.val = 275 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 84).target = ⟨256 + 19, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedDivisible138Small_universal_of_comp 0 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 14 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 85 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 85).target.val = 278 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 85).target = ⟨256 + 22, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 15 hc f hf
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 33 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 86 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 86).target.val = 281 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 86).target = ⟨256 + 25, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 34 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 34).target.val = 282 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 34).target = ⟨256 + 26, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 16 hc f hf
  · exact candidate23IndexedDivisible070Small_universal_of_comp 4 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 35 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 35).target.val = 285 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 35).target = ⟨256 + 29, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 87 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 87).target.val = 286 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 87).target = ⟨256 + 30, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 17 hc f hf

end Freely290
