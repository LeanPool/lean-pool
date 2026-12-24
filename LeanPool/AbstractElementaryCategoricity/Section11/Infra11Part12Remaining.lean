/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12Finite
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12Bounded
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12Chosen
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11Remaining

/-!
# Hole tip `infra_11_12_remaining`

Claim 11.12 in `G_L`: the levels of Claim 11.11 (4482 "Refine the levels using Proposition 11.7"),
refined for the finite, bounded and chosen assertions in order (4528, 4536, 4538).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_12_remaining (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (hT5 : ∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass W.eligible T ∧ ∃ hT : Tail W.eligible T,
      FiniteRankCost K S W Gd T hT ∧ BoundedRankCost K S W Gd T hT ∧
        ChosenRankCost K S W Gd T hT := by
  obtain ⟨T1, hE1, hT1, hfresh, -, -⟩ := infra_11_11_remaining K S W hpack Gd hD hls0 hT5
  obtain ⟨T2, hE2, hT2, hfin⟩ := infra_11_12_finite K S W hpack Gd hD hls0 T1 hE1 hT1 hfresh
  have hE2' : EligibleSubclass W.eligible T2 := EligibleSubclass.trans hE2 hE1
  obtain ⟨T3, hE3, hT3, hbd⟩ := infra_11_12_bounded K S W hpack Gd hD hls0 T2 hE2' hT2 hfin
  have hE3' : EligibleSubclass W.eligible T3 := EligibleSubclass.trans hE3 hE2'
  obtain ⟨T4, hE4, hT4, hch⟩ := infra_11_12_chosen K S W hpack Gd hD hls0 T3 hE3' hT3 hbd
  exact ⟨T4, EligibleSubclass.trans hE4 hE3', hT4,
    hfin.mono (fun x hx => hE3.1 (hE4.1 hx)), hbd.mono hE4.1, hch⟩

end
end AEC
