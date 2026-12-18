/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5UnionPieces
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5UnionSystem
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5UnionUpper

/-!
- result: Lemma 11.5 (Structural properties and the last-axis description), unions of same-level
  chains and the common upper bound
- excerpt: aec.tex 4362 "Same-level chains of total size the level have unions in G_L, with the
  common-upperbound clause also for arrows into a larger eligible level"; 4368 "For a continuous
  chain, extend witnessing pieces successively using Lemma 11.4, and take their unions at limit
  stages ... so all pieces still have size µ"; 4370 "If each stage maps by an arrow into Z ... The
  componentwise AEC common-upper-bound axiom supplies the strong maps, so the union map is an
  arrow. This argument also permits a larger level for Z."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_5_union (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ → Lemma115Union D n L μ := by
  refine ⟨D.lam0, fun μ hμ I _ _ _ hI X P hX f hf => ?_⟩
  obtain ⟨R, hR, hRf⟩ := infra_11_5_union_pieces K D hD hls0 hL μ hμ I X P hX f hf
  obtain ⟨U, PU, g, hU, hg, hcov, hpiece⟩ :=
    infra_11_5_union_system K D hD hls0 hL μ hμ I X P hX f hf (Or.inl hI) R hR hRf
  exact ⟨U, PU, g, hU, hg, hcov,
    infra_11_5_union_upper K D hD hls0 hL μ hμ I X P hX f hf R hR hRf U PU g hU hg hcov hpiece⟩

end
end AEC
