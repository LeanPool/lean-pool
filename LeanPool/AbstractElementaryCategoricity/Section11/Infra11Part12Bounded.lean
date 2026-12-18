/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12BdSucc
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12BdLimit
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12BdRecursion

/-!
- result: Claim 11.12, second assertion, in `G_L`
- source: source/openai-tex/build/sections/11-geometric-systems.tex:802-809
- step: "For a bounded list of cardinality τ, include its entries successively by this finite
  construction, with the preceding subextension as base, and take unions at limit stages. There are
  finitely many labels. At most τ finite increments therefore add at most κ = max(τ, ℵ₀) < µ
  coordinates in total. All objects continue to have size µ, and their unions have total size µ."
- assembly: limit step at the levels of Lemma 11.5's union clause (`infra_11_12_bd_limit`),
  successor step from the finite assertion (`infra_11_12_bd_succ`), recursion
  (`infra_11_12_bd_recursion`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Claim 11.12, second assertion, from the first. -/
theorem infra_11_12_bounded (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T)
    (hfin : FiniteRankCost K S W Gd T hT) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      BoundedRankCost K S W Gd T' hT' := by
  obtain ⟨T2, hE2, hT2, hlim⟩ := infra_11_12_bd_limit K S W hpack Gd hD hls0 T hTe hT
  exact ⟨T2, hE2, hT2, infra_11_12_bd_recursion K S W Gd T2 hT2
    (infra_11_12_bd_succ K S W Gd T2 hT2 (hfin.mono hE2.1)) hlim⟩

end
end AEC
