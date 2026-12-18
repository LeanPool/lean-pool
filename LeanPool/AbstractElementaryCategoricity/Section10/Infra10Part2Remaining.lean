/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part2Base
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part2Type
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part2Product
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part2Delta

/-!
# Proposition 10.2

Assemble a closed level, a minimal type, its products, and the stabilized diagram of `M₀`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_10_2_assemble`. -/
theorem infra_10_2_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] :
    ∃ D : MinimalData K, aleph0 ≤ D.lam0 ∧ D.LamClosed := by
  obtain ⟨lam0, hlam, hcl, M0, hM, hcard⟩ := infra_10_2_base K
  obtain ⟨realizes, hnon, hex, huniq, -, -⟩ := infra_10_2_type K hcl hM hcard
  obtain ⟨productCopies, hsing, hempty⟩ := infra_10_2_product K realizes
  obtain ⟨Delta, hDelta, hDeltaS, hDeltaR⟩ := infra_10_2_delta K M0 hM
  exact ⟨
    { lam0 := lam0
      M0 := M0
      inM0 := hM
      card_eq := hcard
      realizes := realizes
      productCopies := productCopies
      nonalgebraic := hnon
      singleton := hsing
      empty := hempty
      exists_ext := hex
      unique_ext := huniq
      Delta := Delta
      Delta_base := hDelta
      Delta_strong := hDeltaS
      Delta_reflect := hDeltaR },
    hlam, hcl⟩

end
end AEC
