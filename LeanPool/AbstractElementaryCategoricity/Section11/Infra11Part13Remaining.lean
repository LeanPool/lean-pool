/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11Remaining
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part13Dominated
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part13Embed

/-!
# Claim 11.13

Both clauses on one eligible subclass of the scheme's levels: Claim 11.11's levels, refined by
Theorem 7.9's (the claims of Theorem 11.9's proof are proved in order on the refined levels,
aec.tex 4482 "Refine the levels using Proposition 11.7 ... The rest of the proof is given in four
claims").
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_11_13_assemble`. -/
theorem infra_11_13_remaining (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (hT5 : ∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass W.eligible T ∧ ∃ hT : Tail W.eligible T,
      ComplementsAllDominated K S W Gd T hT ∧ ComplementsEmbed K S W Gd T hT := by
  obtain ⟨T1, hE1, hT1, -, -, hhull⟩ := infra_11_11_remaining K S W hpack Gd hD hls0 hT5
  obtain ⟨T2, hE2, hT2, hdom⟩ :=
    infra_11_13_dominated K S W hpack Gd hD hD0 hls0 T1 hE1 hT1 hhull
  have hE2' : EligibleSubclass W.eligible T2 := EligibleSubclass.trans hE2 hE1
  obtain ⟨T3, hE3, hT3, hemb⟩ :=
    infra_11_13_embed K S W hpack Gd T2 hE2' hT2 (hhull.mono hE2.1) hdom
  exact ⟨T3, EligibleSubclass.trans hE3 hE2', hT3, hdom.mono hE3.1, hemb⟩

end
end AEC
