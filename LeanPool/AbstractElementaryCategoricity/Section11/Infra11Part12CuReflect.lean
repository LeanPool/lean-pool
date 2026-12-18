/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma114Support

/-!
- result: Claim 11.12, final assertion: spans reflect along the union map
- source: source/openai-tex/build/sections/11-geometric-systems.tex:827-830
- step: "They span every union vertex over its old pieces: an element occurs at a stage, is spanned
  there by the gained pieces and the old pieces, and the finite target supports of those gained
  pieces were requested at the next stage." The span is computed in `Y` (the target supports) and
  read back in the union vertex: aec.tex 4012 "Strong embeddings over M₀ preserve and reflect both
  membership in P and finite independence"; 4340 "All closures and independence assertions are
  computed in a common containing pointed model."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_12_cu_reflect {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {U Y : GeometricSystem K n L} {PU : U.IsPointed D}
    {PY : Y.IsPointed D} (h : PointedSystemMap PU PY) (hU : U.LargeVertices D)
    (hY : Y.LargeVertices D) (t : Finset (Fin n)) {B : Set (U.vertex t).carrier}
    (hB : B ⊆ U.inP t) {z : (U.vertex t).carrier}
    (hz : h.onVertex t z ∈ PointClosureOf (Y.indep t) (h.onVertex t '' B)) :
    z ∈ PointClosureOf (U.indep t) B := by
  have hBimage : h.onVertex t '' B ⊆ Y.inP t := by
    rintro _ ⟨x, hx, rfl⟩
    rw [PY.inP_eq t]
    exact point_image K D hD (U.vertex t) (Y.vertex t) (PU.copy t) (PY.copy t)
      (h.onVertex t) (U.inK t) (Y.inK t) (PU.copy_strong t) (h.onVertex_strong t)
      (h.pointed t) (by simpa only [PU.inP_eq t, Set.mem_ofPred_eq] using hB hx)
  have htarget :
      h.onVertex t z ∈ (PY.mat hD hls0 hY t).closure (h.onVertex t '' B) := by
    rw [← PY.pcl_eq hD hls0 hY t hBimage]
    exact hz
  have hsource : z ∈ (PU.mat hD hls0 hU t).closure B := by
    rw [h.toEmb.mat_comap hD hls0 hU hY t, Matroid.comap_closure_eq]
    exact htarget
  rw [PU.pcl_eq hD hls0 hU t hB]
  exact hsource

end
end AEC
