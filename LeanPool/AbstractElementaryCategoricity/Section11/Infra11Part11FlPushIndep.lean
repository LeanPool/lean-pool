/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part4CriterionFwd

/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:715-716
- step: a pointed geometric arrow carries a finite set independent over D_s to one independent over
  D_s.
- excerpt: aec.tex 4454 "Since X → V is an arrow, this tuple remains independent modulo D_s(V).";
  4338 "each finite tuple from P(X_t) independent over D_t(X) remains independent over D_t(Y)"
- note: proved (Dec 15). Stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of
  `infra_11_11_fl_approx` (see HOLES-NOTES "infra_11_11_fl_approx split").
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Independence modulo the lower span moves along an arrow (aec.tex 4454, Definition 11.1). -/
theorem infra_11_11_fl_push_indep (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {X V : GeometricSystem K n L} (PX : X.IsPointed D)
    (PV : V.IsPointed D) (g : GeometricArrow K X V) (hg : g.IsPointed PX PV)
    (s : Finset (Fin n)) (F : Set (X.vertex s).carrier) (hF : F.Finite) (h : X.IndepOver s F) :
    V.IndepOver s (g.onVertex s '' F) := by
  have hX : X.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PX.copy t).injective
  have hV : V.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PV.copy t).injective
  let e : PointedSystemEmb PX PV :=
    { onVertex := g.onVertex
      onVertex_strong := g.onVertex_strong
      comm := g.comm
      pointed := hg }
  have harr : e.IsArrow :=
    ⟨X.piece, V.piece, PX.piece_witnessing, PV.piece_witnessing, g.extends_piece⟩
  exact infra_11_4_criterion_fwd K D hD hls0 X V PX PV hX hV e harr s F hF h

end
end AEC
