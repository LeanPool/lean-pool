/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5RestrictAdmissible
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5RestrictSystems

/-!
- result: Lemma 11.5 (Structural properties and the last-axis description), restriction to a subset
  of the axes
- excerpt: aec.tex 4364 "Restriction to any subset of axes preserves systems and arrows"; 4371 "On
  restricting to axes B ⊆ A, retain the pieces whose labels are contained in B. They are a basis of
  P(X_B) and satisfy the required span identities."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_5_restrict (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ → Lemma115Restrict D n L μ :=
  ⟨D.lam0, fun μ hμ {_m} ι => ⟨infra_11_5_restrict_admissible hL ι,
    infra_11_5_restrict_systems K D hD hls0 hL ι (infra_11_5_restrict_admissible hL ι) μ hμ⟩⟩

end
end AEC
