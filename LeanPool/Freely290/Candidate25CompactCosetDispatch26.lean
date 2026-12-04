/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MediumPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MicroPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170SmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped442SmallPublic
public import LeanPool.Freely290.Candidate25BinaryWindow847

/-! # Candidate 25 compact coset dispatch 26

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CompactCosetDispatch26 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 832 + t.val < 848) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate25FullUpgradeQuadTarget ⟨832 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 234 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 234).target.val = 832 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 234).target = ⟨832 + 0, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 235 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 235).target.val = 833 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 235).target = ⟨832 + 1, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 236 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 236).target.val = 834 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 236).target = ⟨832 + 2, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 48 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 237 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 237).target.val = 836 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 237).target = ⟨832 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 238 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 238).target.val = 837 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 238).target = ⟨832 + 5, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 49 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 62 hc f hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 41 hc f hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 50 hc f hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 50 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 239 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 239).target.val = 843 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 239).target = ⟨832 + 11, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped442Small_universal_of_comp 14 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 240 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 240).target.val = 845 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 240).target = ⟨832 + 13, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 241 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 241).target.val = 846 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 241).target = ⟨832 + 14, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25SharedWindow847_universal_of_comp hc f hf
  · exact False.elim ((by decide : ¬848 < 848) hl)
  · exact False.elim ((by decide : ¬849 < 848) hl)
  · exact False.elim ((by decide : ¬850 < 848) hl)
  · exact False.elim ((by decide : ¬851 < 848) hl)
  · exact False.elim ((by decide : ¬852 < 848) hl)
  · exact False.elim ((by decide : ¬853 < 848) hl)
  · exact False.elim ((by decide : ¬854 < 848) hl)
  · exact False.elim ((by decide : ¬855 < 848) hl)
  · exact False.elim ((by decide : ¬856 < 848) hl)
  · exact False.elim ((by decide : ¬857 < 848) hl)
  · exact False.elim ((by decide : ¬858 < 848) hl)
  · exact False.elim ((by decide : ¬859 < 848) hl)
  · exact False.elim ((by decide : ¬860 < 848) hl)
  · exact False.elim ((by decide : ¬861 < 848) hl)
  · exact False.elim ((by decide : ¬862 < 848) hl)
  · exact False.elim ((by decide : ¬863 < 848) hl)

end Freely290
