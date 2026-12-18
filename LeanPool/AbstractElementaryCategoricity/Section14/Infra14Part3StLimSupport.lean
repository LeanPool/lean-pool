/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.LiftStage
public import LeanPool.AbstractElementaryCategoricity.Section11.PointBasis

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:279-289
- step: Every point in a union vertex occurs at some stage and has a finite support in that stage's
  selected pieces.
- excerpt: Every point in a union vertex occurs at some stage and has a finite support in that
  stage’s selected pieces, so the union pieces span.

A point of the ambient vertex that lies in the image of a pointed subsystem has a finite support in
the images of the subsystem's pieces, which lie in the fixed partition (aec.tex 5274). REPAIR OF
STUB DECOMPOSITION: piece of `infra_14_3_st_limit`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_3_st_lim_support {K : AbstractElementaryClass.{u}}
    {D : MinimalData K} (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    {X U : GeometricSystem K n L} (PU : U.IsPointed D)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier) (ι : GeometricArrow K U (X.repiece HX))
    (t : Finset (Fin n)) (z : (U.vertex t).carrier) (hz : ι.onVertex t z ∈ X.inP t) :
    InClosure (X.indep t)
      {w | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z', z' ∈ HX s hs ∧ z' ∈ Set.range (ι.onVertex s) ∧
        X.le hst z' = w} (ι.onVertex t z) := by
  have hpres := ι.indep_image t
  have hxpt : X.indep t {ι.onVertex t z} := by
    rw [X.span_lower t] at hz
    exact hz.1
  have hzpt : U.indep t {z} := (hpres {z}).2 (by rw [Set.image_singleton]; exact hxpt)
  have hzP : z ∈ U.inP t := by
    rw [PU.inP_eq t]
    exact (pointIndep_singleton_iff D hD _ _ (U.inK t) z).1 ((PU.indep_eq t {z}).1 hzpt)
  rw [U.span_lower t] at hzP
  have hcl := InClosure.image (ι.onVertex t) (ι.onVertex t).injective hpres hzP.2
  refine InClosure.mono ?_ hcl
  rintro _ ⟨_, ⟨s, hs, hst, y, hy, rfl⟩, rfl⟩
  have hc := DFunLike.congr_fun (ι.comm hst) y
  simp only [Language.Embedding.comp_apply] at hc
  exact ⟨s, hs, hst, ι.onVertex s y, ι.extends_piece s hs ⟨y, hy, rfl⟩, ⟨y, rfl⟩, hc.symm⟩

end
end AEC
