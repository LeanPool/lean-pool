/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.TopOnlyTile
public import LeanPool.AbstractElementaryCategoricity.Section12.PrescribedBoundaryIso
public import LeanPool.AbstractElementaryCategoricity.Section11.TiledPresentation

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:437-439
- step: (r1) the boundary layout: every boundary occurrence, read in the target top, has a
  representing term whose positions lie in its face's vertex order, hence outside the top-only
  tile.
- excerpt: aec.tex 4770 "Every proper face is generated on the fixed point positions, all buffers,
  and its designated tiles, so its chosen representations omit the top-only tile."; 4784 "All
  boundary supports avoid the top-only tile"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_fw_realize` (representing
  terms of the boundary occurrences avoiding the top-only tile `infra_12_2_rl_layout`, the testing
  bound of Lemma 12.5 for this layout `infra_12_2_rl_bound`, the K-diagram match (15) from the
  realized placement `infra_12_2_rl_match`, and the assembly, which applies Lemma 12.6 to the
  strip); no hypothesis beyond `infra_12_2_fw_realize`'s own, except the outputs of the earlier
  steps of the same proof.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_2_rl_layout {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    (Tm : PointedOrderTemplate D) {n : ℕ} {L : Set (Finset (Fin n))} {σ' : ActiveLabel L ↪ ℕ}
    (htop : (Finset.univ : Finset (Fin n)) ∈ L) (d : TiledOrders Tm.J₀ σ')
    {X Y : GeometricSystem K n L} {PY : Y.IsPointed D} (h : PrescribedBoundaryIso K X Y)
    (pY : TiledPresentation Tm d PY) :
    ∃ q0 : (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.val).carrier) →
      SupportTerm Tm.E.lab Tm.E.arity (d.Vertex Finset.univ),
      (∀ o, Tm.E.realize (q0 o) =
        pY.iso Finset.univ (Y.le (Finset.subset_univ _) (h.onFace o.1.val o.1.property o.2))) ∧
      ∀ o k, d.tileOf ((q0 o).pos k).val ≠ some (topSlot σ' htop) := by
  classical
  have hrep : ∀ o : (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ}, (X.vertex s.val).carrier),
      ∃ r : SupportTerm Tm.E.lab Tm.E.arity (d.Vertex o.1.val),
        Tm.E.realize r = pY.iso o.1.val (h.onFace o.1.val o.1.property o.2) :=
    fun o => Tm.E.realize_surjective _
  choose r hr using hrep
  refine ⟨fun o => SupportTerm.along (d.incl (Finset.subset_univ o.1.val)) (r o), fun o => ?_,
    fun o k hk => ?_⟩
  · rw [← Tm.E.realize_along, hr]
    exact (pY.comm _ _).symm
  · have hret : (topSlot σ' htop).val ⊆ o.1.val := ((r o).pos k).property (topSlot σ' htop) hk
    exact o.1.property (Finset.univ_subset_iff.mp hret)

end
end AEC
