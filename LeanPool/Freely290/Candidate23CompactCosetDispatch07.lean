/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23CyclicGrouped286SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped054MicroPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MicroPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumProperBatch00
public import LeanPool.Freely290.Candidate23CyclicGrouped286LargePublic
public import LeanPool.Freely290.Candidate23CyclicGrouped238SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MicroPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible042SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped182SmallPublic

/-! # Candidate 23 compact coset dispatch 07

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch07 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 224 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨224 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate23CyclicGrouped286Small_universal_of_comp 7 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 65 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 65).target.val = 225 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 65).target = ⟨224 + 1, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 66 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 66).target.val = 226 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 66).target = ⟨224 + 2, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 22 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 22).target.val = 227 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 22).target = ⟨224 + 3, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 29 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 23 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 23).target.val = 229 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 23).target = ⟨224 + 5, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 67 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 67).target.val = 230 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 67).target = ⟨224 + 6, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 12 hc f hf
  · exact candidate23IndexedGrouped070MediumProperBatch00Target232 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 68 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 68).target.val = 233 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 68).target = ⟨224 + 9, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 69 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 69).target.val = 234 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 69).target = ⟨224 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 24 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 24).target.val = 235 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 24).target = ⟨224 + 11, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 25 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 25).target.val = 236 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 25).target = ⟨224 + 12, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 26 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 26).target.val = 237 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 26).target = ⟨224 + 13, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 27 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 27).target.val = 238 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 27).target = ⟨224 + 14, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped286Large_universal_of_comp 1 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 70 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 70).target.val = 240 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 70).target = ⟨224 + 16, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 30 hc f hf
  · exact candidate23IndexedGrouped070MediumProperBatch00Target242 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 28 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 28).target.val = 243 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 28).target = ⟨224 + 19, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped238Small_universal_of_comp 2 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 71 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 71).target.val = 245 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 71).target = ⟨224 + 21, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 8 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 72 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 72).target.val = 247 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 72).target = ⟨224 + 23, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 73 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 73).target.val = 248 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 73).target = ⟨224 + 24, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped070Micro_universal_of_comp 51 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 74 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 74).target.val = 250 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 74).target = ⟨224 + 26, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 75 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 75).target.val = 251 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 75).target = ⟨224 + 27, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedDivisible042Small_universal_of_comp 5 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 29 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 29).target.val = 253 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 29).target = ⟨224 + 29, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped182Small_universal_of_comp 4 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 76 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 76).target.val = 255 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 76).target = ⟨224 + 31, hl⟩
      from Fin.ext indexMatches]
    exact hf

end Freely290
