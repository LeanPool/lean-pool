/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11FlIsoClosure

/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:723-724
- step: a pointed system map carries points to points.
- excerpt: aec.tex 4456 "It carries every lower vertex onto its counterpart and preserves the
  pointed closure"
- note: proved (Dec 15). Stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of
  `infra_11_11_fl_approx` (see HOLES-NOTES "infra_11_11_fl_approx split").
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A pointed system map carries points of a vertex to points (aec.tex 4456). -/
theorem infra_11_11_fl_point_map (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {Y V : GeometricSystem K n L} (PY : Y.IsPointed D)
    (PV : V.IsPointed D) (E : PointedSystemMap PY PV) (t : Finset (Fin n))
    (x : (Y.vertex t).carrier) (hx : x ∈ Y.inP t) : E.onVertex t x ∈ V.inP t := by
  classical
  have hY : Y.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PY.copy t).injective
  have hV : V.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PV.copy t).injective
  have hpres : ∀ (S : Set (Y.vertex t).carrier), Y.indep t S ↔ V.indep t (E.onVertex t '' S) :=
    fun S => by
      rw [PY.indep_eq, PV.indep_eq]
      exact pointIndep_map_iff K D hD _ _ (PY.copy t) (PV.copy t) (E.onVertex t) (Y.inK t)
        (V.inK t) (PY.copy_strong t) (E.onVertex_strong t) (E.pointed t) (hY t) hls0 S
  have h1 : Y.indep t {x} := by rw [Y.span t] at hx; exact hx.1
  have h2 : V.indep t {E.onVertex t x} := by simpa [Set.image_singleton] using (hpres {x}).1 h1
  rw [← PV.mat_E hD hls0 hV t]
  exact ((PV.indep_iff hD hls0 hV t {E.onVertex t x}).1 h2).2.subset_ground (Set.mem_singleton _)

end
end AEC
