/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped182SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped054MicroPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MicroPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumProperBatch00
public import LeanPool.Freely290.Candidate23IndexedGrouped066SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped494SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible070SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped286LargePublic
public import LeanPool.Freely290.Candidate23IndexedGrouped110SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible054SmallPublic

/-! # Candidate 23 compact coset dispatch 06

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch06 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 192 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨192 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 12 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 12).target.val = 192 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 12).target = ⟨192 + 0, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped182Small_universal_of_comp 3 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 13 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 13).target.val = 194 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 13).target = ⟨192 + 2, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 9 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 58 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 58).target.val = 196 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 58).target = ⟨192 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 27 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 14 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 14).target.val = 198 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 14).target = ⟨192 + 6, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 59 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 59).target.val = 199 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 59).target = ⟨192 + 7, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 10 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 15 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 15).target.val = 201 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 15).target = ⟨192 + 9, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 16 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 16).target.val = 202 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 16).target = ⟨192 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 60 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 60).target.val = 203 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 60).target = ⟨192 + 11, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped070MediumProperBatch00Target204 hc f hf
  · exact candidate23IndexedGrouped066Small_universal_of_comp 0 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 61 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 61).target.val = 206 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 61).target = ⟨192 + 14, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped070MediumProperBatch00Target207 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 17 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 17).target.val = 208 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 17).target = ⟨192 + 16, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 62 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 62).target.val = 209 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 62).target = ⟨192 + 17, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 63 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 63).target.val = 210 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 63).target = ⟨192 + 18, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped494Small_universal_of_comp 1 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 18 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 18).target.val = 212 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 18).target = ⟨192 + 20, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedDivisible070Small_universal_of_comp 3 hc f hf
  · exact candidate23CyclicGrouped286Large_universal_of_comp 0 hc f hf
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 28 hc f hf
  · exact candidate23IndexedGrouped070MediumProperBatch00Target216 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 19 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 19).target.val = 217 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 19).target = ⟨192 + 25, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 11 hc f hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 9 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 20 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 20).target.val = 220 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 20).target = ⟨192 + 28, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedDivisible054Small_universal_of_comp 2 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 64 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 64).target.val = 222 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 64).target = ⟨192 + 30, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 21 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 21).target.val = 223 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 21).target = ⟨192 + 31, hl⟩
      from Fin.ext indexMatches]
    exact hf

end Freely290
