/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5GlueSystem
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5GluePointed

/-!
- result: Lemma 11.5 (Structural properties and the last-axis description), last-axis description,
  arrow to system
- excerpt: aec.tex 4372 "Conversely, extend pieces of X to pieces of Y along such an arrow, give
  the old pieces labels s and their complements labels s ∪ {k}, and use X and Y as the two layers.
  The span identities give a system of shape L'."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_5_glue (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ → ∀ (Q : Set (Finset (Fin n))) (hQ : Q ⊆ L),
      UpwardClosed L Q → Lemma115Glue D hL hQ μ := by
  -- aec.tex 4372: glue the two layers (`infra_11_5_glue_system`), then point the glued system by
  -- the copies of `X` and `Y` (`infra_11_5_glue_pointed`).
  refine ⟨0, fun μ _ Q hQ hQu X Y PX PY hX hY f hfP C hC hCQ hCn => ?_⟩
  obtain ⟨Z, a, b, hZ⟩ :=
    infra_11_5_glue_system K D hD hls0 hL μ Q hQ hQu X Y hX hY f C hC hCQ hCn
  obtain ⟨PZ, hPZ⟩ :=
    infra_11_5_glue_pointed K D hD hls0 hL Q hQ hQu X Y f C hC hCn PX PY hfP Z a b hZ.2
  obtain ⟨hU, hla, hlb, hab, -, -, -, -, hpa, hpb⟩ := hZ
  exact ⟨Z, PZ, hU, a, b, hla, hlb, hab, hPZ, hpa, hpb⟩

end
end AEC
