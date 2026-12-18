/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part9CubeLevelExists
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part9Faces

/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:415-418
- step: Choose λ at a common level for all finite marked constructions for these descriptors. ...
  We next construct coherent finite systems.
- excerpt: Take the set of anchored descriptors from Lemma 10.8. Choose λ at a common level for all
  finite marked constructions for these descriptors, using Theorem 13.5. Require also all the
  relevant single-model and pointed bounds, and $ λ > λ_{0} + $ β. This is a choice uniform in the
  possible descriptor. In particular the choice does not depend on a pair that might later be
  assumed to exist. Suppose toward a contradiction that $ A <_{K} B $ is such a pair, and choose
  $a \in B \setminus A$. Apply Lemma 10.8 to r = tp(a/A) and name its list c. ... Every one-step
  all-dominated increment of this scheme has no new P-points. ... It follows by induction that the
  P-points in the top of every $ C_{n} $ object are precisely those in its root. ... We next
  construct coherent finite systems. ... This constructs every $ e_{n,s} $ with the asserted
  commutation.
- note: the cube part of the proof of Theorem 10.9 (text.md 132–154), from the uniform choice of
  `λ` to the coherent finite systems, read at the top vertices (`PointedFaceSystem`). Assembled from
  the marked constructions at `λ` (`infra_10_9_cube_level_exists`) and the construction of the
  coherent systems from them (`infra_10_9_faces`).
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- **The coherent finite systems (Theorem 10.9).** There is `λ > λ₀`, chosen uniformly before any
pair, such that every proper strong pointed pair of size `λ` with unchanged points yields coherent
finite marked systems whose top vertices have size at most `λ`. -/
theorem infra_10_9_coherent (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧ ls K ≤ lam ∧
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy →
        Model.card A.M = lam → Model.card B.M = lam →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        ¬ Function.Surjective f →
        ∃ F : PointedFaceSystem K D, ∀ n, Model.card (F.obj n).M ≤ lam := by
  obtain ⟨lam, hlam, hls, hcube⟩ := infra_10_9_cube_level_exists K D hD hD0
  refine ⟨lam, hlam, hls, fun A B f hf hcopy hA hB hP hns => ?_⟩
  obtain ⟨C⟩ := hcube A B f hf hcopy hA hB hP hns
  exact infra_10_9_faces C

end
end AEC
