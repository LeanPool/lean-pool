/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82OrbitSameLevelMarkEmpty
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedMarkPos

/-!
Tied freeness of a mark along a mixed-level marked arrow.
An empty mark is the diagram of the parameters. A nonempty mark is a separate tip.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_82_mixed_mark {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
      (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
        M.μ ∈ R → θ ≤ M.μ → N.μ ∈ R → M.μ < N.μ →
        AEC.General.IsTiedFreeMixed f.onX
          (asTuple M.incl M.incl_arrow M.b)
          (asTuple N.incl N.incl_arrow (fun k => N.b (f.markMap k)))
          (Equiv.refl M.bIdx) := by
  obtain ⟨θ, hpos⟩ :=
    infra_82_mixed_mark_pos W P hpack harr hiso hTA R hR
  refine ⟨θ, ?_⟩
  intro M N f hMR _hθ hNR hlt
  by_cases hE : IsEmpty M.bIdx
  · exact infra_82_orbit_same_level_mark_empty W P hpack harr hiso R hR M N f hMR
      (le_of_lt hlt) hE
  · exact hpos M N f hMR _hθ hNR hlt (not_isEmpty_iff.mp hE)

end
end AEC
