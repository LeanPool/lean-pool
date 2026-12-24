/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra86Correspond
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra86Arrows

/-!
# Hole tip `infra_86_remaining`

Theorem 8.6: the doubled scheme, and the correspondence of its objects and arrows with
marked pairs.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_86_remaining {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (P : StationaryPrescription K S W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    (hfix : DDFixedPres W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible) :
    Theorem86Conclusion W DD P R := by
  obtain ⟨W', hpack, hsub, hne'⟩ := infra_86_scheme W hW harr hne P R hR hfix hiso hTA hcompIso
    hElig
  have harr' : Section8Arrows W'.scheme (W'.data DD) := infra_86_arrows W P harr W'
  obtain ⟨hobj, hpair, harr2⟩ := infra_86_correspond W P W'
  exact ⟨W', hpack, hsub, harr', hne', hobj, hpair, harr2⟩

end
end AEC
