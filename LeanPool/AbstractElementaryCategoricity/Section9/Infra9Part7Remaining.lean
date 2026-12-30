/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.Infra9Part7Above

/-!
# Hole tip `infra_9_7_remaining`

Lemma 9.7 on the tail of eligible levels above its threshold.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_9_7_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ)
    (C : CubeScheme K n)
    (hC : C.IsMarked) {W : WorkingScheme K oneVertexShape} {r : StationaryPrescription K _ W}
    {p : StationaryPrescription K _ C.W} (hIter : CubeScheme.IteratedIncrement W r n C p) :
    ∃ T, ∃ hT : Tail C.W.eligible T,
      ∀ μ (hμ : μ ∈ T) (J : C.W.Object μ (Tail.mem hT hμ)) {α : Type u}
        (z : α → Occurrence K (cubeShape.{u} n) (C.W.asSystem _ J)) (σ : Cardinal.{u}),
        #α < μ → aleph0 ≤ σ → σ < μ →
        ∃ (β : Type u) (a : β → BoundaryElt (C.faces _ J)), #β < μ ∧
          ∀ (h : BoundaryMap K (C.faces _ J) (C.faces _ J)), IsBoundaryIso h →
            (∀ i, h.onFace (a i).1.property (a i).2 = (a i).2) →
            ∀ {ι : Type u} (t : ι → BoundaryElt (C.faces _ J)), #ι ≤ σ →
              C.W.DiagramEq (X := J) (Y := J)
                (Sum.elim z (fun k => C.boundaryOcc J (t k).1.val (t k).2))
                (Sum.elim z (fun k => C.boundaryOcc J (t k).1.val
                  (h.onFace (t k).1.property (t k).2))) := by
  obtain ⟨T, hT, H⟩ := infra_9_7_above K n C hC hIter
  refine ⟨T, ⟨hT.1, hT.2.1⟩, ?_⟩
  intro μ hμ J α z σ hα hAleph hσ
  exact H μ hμ J z σ hα hAleph hσ

end
end AEC
