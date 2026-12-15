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
public import LeanPool.Freely290.Candidate23IndexedGrouped066SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped138SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped110SmallPublic
public import LeanPool.Freely290.Candidate23FullWindow876
public import LeanPool.Freely290.Candidate23CyclicGrouped286SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible054SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped154SmallPublic

/-! # Candidate 23 compact coset dispatch 27

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch27 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 864 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨864 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 113 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 113).target.val = 864 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 113).target = ⟨864 + 0, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 87 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 176 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 176).target.val = 866 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 176).target = ⟨864 + 2, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 114 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 114).target.val = 867 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 114).target = ⟨864 + 3, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 115 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 115).target.val = 868 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 115).target = ⟨864 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped066Small_universal_of_comp 10 hc f hf
  · exact candidate23IndexedGrouped138Small_universal_of_comp 15 hc f hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 37 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 88 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 177 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 177).target.val = 873 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 177).target = ⟨864 + 9, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 178 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 178).target.val = 874 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 178).target = ⟨864 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 179 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 179).target.val = 875 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 179).target = ⟨864 + 11, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23SharedWindow876_universal_of_comp hc f hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 33 hc f hf
  · exact candidate23IndexedDivisible054Small_universal_of_comp 10 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 116 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 116).target.val = 879 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 116).target = ⟨864 + 15, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 34 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 180 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 180).target.val = 881 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 180).target = ⟨864 + 17, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 117 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 117).target.val = 882 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 117).target = ⟨864 + 18, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 118 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 118).target.val = 883 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 118).target = ⟨864 + 19, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 181 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 181).target.val = 884 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 181).target = ⟨864 + 20, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 182 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 182).target.val = 885 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 182).target = ⟨864 + 21, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 183 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 183).target.val = 886 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 183).target = ⟨864 + 22, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 119 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 119).target.val = 887 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 119).target = ⟨864 + 23, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 184 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 184).target.val = 888 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 184).target = ⟨864 + 24, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped154Small_universal_of_comp 2 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 120 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 120).target.val = 890 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 120).target = ⟨864 + 26, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 89 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 185 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 185).target.val = 892 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 185).target = ⟨864 + 28, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 35 hc f hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 36 hc f hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 38 hc f hf

end Freely290
