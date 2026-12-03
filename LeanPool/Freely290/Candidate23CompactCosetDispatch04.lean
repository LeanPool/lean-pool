/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumProperBatch00
public import LeanPool.Freely290.Candidate23IndexedGrouped054MicroPublic
public import LeanPool.Freely290.Candidate23FullUpgradeTargetProof132
public import LeanPool.Freely290.Candidate23IndexedGrouped042MicroPublic
public import LeanPool.Freely290.Candidate23ClosedTernarySubforms
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped110SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped154SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible042SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped182LargePublic

/-! # Candidate 23 compact coset dispatch 04

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch04 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 128 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨128 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate23IndexedGrouped070MediumProperBatch00Target128 hc f hf
  · exact candidate23IndexedGrouped070MediumProperBatch00Target129 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 36 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 36).target.val = 130 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 36).target = ⟨128 + 2, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 37 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 37).target.val = 131 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 37).target = ⟨128 + 3, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23FullUpgradeQuadTarget132_universal_of_comp hQ hc f hf
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 20 hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 87 hQ hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 38 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 38).target.val = 135 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 38).target = ⟨128 + 7, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 88 hQ hc f hf
  · exact candidate23IndexedGrouped070MediumProperBatch00Target137 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 39 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 39).target.val = 138 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 39).target = ⟨128 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 89 hQ hc f hf
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 22 hc f hf
  · exact candidate23IndexedGrouped070MediumProperBatch00Target141 hc f hf
  · exact candidate23IndexedGrouped070MediumProperBatch00Target142 hc f hf
  · exact candidate23IndexedGrouped070MediumProperBatch00Target143 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 7 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 7).target.val = 144 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 7).target = ⟨128 + 16, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 41 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 41).target.val = 145 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 41).target = ⟨128 + 17, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 6 hc f hf
  · exact candidate23IndexedGrouped070MediumProperBatch00Target147 hc f hf
  · exact candidate23IndexedGrouped154Small_universal_of_comp 1 hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 90 hQ hc f hf
  · exact candidate23IndexedDivisible042Small_universal_of_comp 2 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 42 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 42).target.val = 151 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 42).target = ⟨128 + 23, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped182Large_universal_of_comp 0 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 43 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 43).target.val = 153 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 43).target = ⟨128 + 25, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 91 hQ hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 44 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 44).target.val = 155 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 44).target = ⟨128 + 27, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 45 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 45).target.val = 156 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 45).target = ⟨128 + 28, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 92 hQ hc f hf
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 23 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 9 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 9).target.val = 159 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 9).target = ⟨128 + 31, hl⟩
      from Fin.ext indexMatches]
    exact hf

end Freely290
