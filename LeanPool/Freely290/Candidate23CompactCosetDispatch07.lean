/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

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
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 224 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨224 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate23CyclicGrouped286Small_universal_of_comp 7 hc f hf
  · exact candidate23IndexedGrouped054Micro_universal_of_comp 65 hc f hf
  · exact candidate23IndexedGrouped054Micro_universal_of_comp 66 hc f hf
  · exact candidate23IndexedGrouped070Medium_universal_of_comp 22 hc f hf
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 29 hc f hf
  · exact candidate23IndexedGrouped070Medium_universal_of_comp 23 hc f hf
  · exact candidate23IndexedGrouped054Micro_universal_of_comp 67 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 12 hc f hf
  · exact candidate23IndexedGrouped070MediumProperBatch00Target232 hc f hf
  · exact candidate23IndexedGrouped054Micro_universal_of_comp 68 hc f hf
  · exact candidate23IndexedGrouped054Micro_universal_of_comp 69 hc f hf
  · exact candidate23IndexedGrouped070Medium_universal_of_comp 24 hc f hf
  · exact candidate23IndexedGrouped070Medium_universal_of_comp 25 hc f hf
  · exact candidate23IndexedGrouped070Medium_universal_of_comp 26 hc f hf
  · exact candidate23IndexedGrouped070Medium_universal_of_comp 27 hc f hf
  · exact candidate23CyclicGrouped286Large_universal_of_comp 1 hc f hf
  · exact candidate23IndexedGrouped054Micro_universal_of_comp 70 hc f hf
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 30 hc f hf
  · exact candidate23IndexedGrouped070MediumProperBatch00Target242 hc f hf
  · exact candidate23IndexedGrouped070Medium_universal_of_comp 28 hc f hf
  · exact candidate23CyclicGrouped238Small_universal_of_comp 2 hc f hf
  · exact candidate23IndexedGrouped054Micro_universal_of_comp 71 hc f hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 8 hc f hf
  · exact candidate23IndexedGrouped054Micro_universal_of_comp 72 hc f hf
  · exact candidate23IndexedGrouped054Micro_universal_of_comp 73 hc f hf
  · exact candidate23IndexedGrouped070Micro_universal_of_comp 51 hc f hf
  · exact candidate23IndexedGrouped054Micro_universal_of_comp 74 hc f hf
  · exact candidate23IndexedGrouped054Micro_universal_of_comp 75 hc f hf
  · exact candidate23IndexedDivisible042Small_universal_of_comp 5 hc f hf
  · exact candidate23IndexedGrouped070Medium_universal_of_comp 29 hc f hf
  · exact candidate23CyclicGrouped182Small_universal_of_comp 4 hc f hf
  · exact candidate23IndexedGrouped054Micro_universal_of_comp 76 hc f hf

end Freely290
