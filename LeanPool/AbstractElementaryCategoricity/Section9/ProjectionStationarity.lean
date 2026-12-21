/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.Infra9Part1Remaining

/-! # Projection stationarity -/

@[expose] public section

namespace AEC.SchemeProjection

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
  {C : WorkingScheme K S} {D : WorkingScheme K S'} (P : SchemeProjection C D)

/-- On a sufficiently closed eligible tail, the two clauses of
`StationaryPrescription.TiedAlongGeneral` are reflected and preserved by projection for
retained representatives. The type clause is exact-position: the same index equivalence is used
on both sides. The restricted projected tuple is the projection of the retained tuple restricted
along the source arrow. -/
theorem tiedAlongArrow_iff_toProj [CategoricalUnbounded K]
    (hC : IsWorkingPackage C) (hD : IsWorkingPackage D) (hP : P.Comparison)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass C.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧ ∃ hT : Tail C.eligible T,
      ∀ μ (hμ : μ ∈ T) ν (hν : ν ∈ T), μ ≤ ν →
        ∀ (X : C.Object μ (Tail.mem hT hμ)) (Y : C.Object ν (Tail.mem hT hν))
          (f : SystemArrow K S (C.asSystem (Tail.mem hT hμ) X)
            (C.asSystem (Tail.mem hT hν) Y))
          (hf : C.permitted (X := X) (Y := Y) f)
          (p : P.RetainedOver (Tail.mem hT hμ) X)
          (q : P.RetainedOver (Tail.mem hT hν) Y) (e : p.idx ≃ q.idx),
          p.ν = μ → q.ν = ν → #p.idx < μ →
          ((SameGaloisType p.toFull (q.toFull.restrict f hf) e (Equiv.refl _) ∧
              General.IsTiedFreeMixed f p.toFull q.toFull e) ↔
            (SameGaloisType p.toProj
                (TupleOver.restrict (P.arr X Y f hf) (P.arr_permitted X Y f hf) q.toProj)
                e (Equiv.refl _) ∧
              General.IsTiedFreeMixed (P.arr X Y f hf) p.toProj q.toProj e)) := by
  obtain ⟨T, hT5', hTail, _, _, hRestriction, hFree, _⟩ :=
    infra_9_1_remaining C D hC hD P hP T5 hT5
  refine ⟨T, hT5', hTail, ?_⟩
  intro μ hμ ν hν hle X Y f hf p q e hp hq hidx
  have hqidx : #q.idx < μ := (Cardinal.mk_congr e).symm.trans_lt hidx
  have hType := hRestriction μ hμ ν hν X Y f hf p q e hp hqidx
  have hTied := hFree μ hμ ν hν hle X Y f hf p q e hp hq hidx
  exact ⟨fun ⟨htype, hfree⟩ => ⟨hType.mp htype, hTied.mp hfree⟩,
    fun ⟨htype, hfree⟩ => ⟨hType.mpr htype, hTied.mpr hfree⟩⟩

end AEC.SchemeProjection

end
