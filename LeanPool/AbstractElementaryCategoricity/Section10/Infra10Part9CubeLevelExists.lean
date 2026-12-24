/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part9CubeLevelOfChain

/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:415-418
- step: Choose λ at a common level for all finite marked constructions for these descriptors. ...
  It follows by induction that the P-points in the top of every $ C_{n} $ object are precisely
  those in its root.
- excerpt: Take the set of anchored descriptors from Lemma 10.8. Choose λ at a common level for all
  finite marked constructions for these descriptors, using Theorem 13.5. Require also all the
  relevant single-model and pointed bounds, and $ λ > λ_{0} + $ β. This is a choice uniform in the
  possible descriptor. In particular the choice does not depend on a pair that might later be
  assumed to exist. Suppose toward a contradiction that $ A <_{K} B $ is such a pair, and choose
  $a \in B \setminus A$. Apply Lemma 10.8 to r = tp(a/A) and name its list c. ... Every one-step
  all-dominated increment of this scheme has no new P-points. ... It follows by induction that the
  P-points in the top of every $ C_{n} $ object are precisely those in its root.
- note: the cube part of the proof of Theorem 10.9 (text.md 132–150): the uniform choice of `λ` and
  the marked constructions `C_n` at `λ`, packaged as a `CubeLevel`. Assembly: the named chain
  (`infra_10_9_named_chain`) and the reading of its `CubeLevel` (`NamedChainAt.toCubeLevel`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **The marked constructions at a uniform level (Theorem 10.9).** There is `λ > λ₀`, chosen
uniformly before any pair, such that every proper strong pointed pair of size `λ` with unchanged
points yields the marked constructions `C_n` at `λ` (`CubeLevel`). -/
theorem infra_10_9_cube_level_exists (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧ ls K ≤ lam ∧
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy →
        Model.card A.M = lam → Model.card B.M = lam →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        ¬ Function.Surjective f →
        Nonempty (CubeLevel K D lam) := by
  obtain ⟨lam, h1, h2, h3⟩ := infra_10_9_named_chain K D hD hD0
  exact ⟨lam, h1, h2, fun A B f hf hc hA hB hP hs =>
    let ⟨N⟩ := h3 A B f hf hc hA hB hP hs
    ⟨N.toCubeLevel hD hD0.closedLevel.ls_lt.le⟩⟩

end
end AEC
