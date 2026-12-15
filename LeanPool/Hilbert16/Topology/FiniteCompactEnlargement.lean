/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Topology.FiniteCompactSeparation

/-! # Compact enlargements with interior margins

Source: §2.4, lines 269–280 of the source paper; PROOF_ROUTE Section 2 items 4–5.
This supplies compact supports, rather than just open neighborhoods, in a proper
metric space. The finite conflict relation permits incident pieces to overlap.
-/

@[expose] public section

namespace Metric

/-- Enlarge finitely many compact sets into compact sets with interior margins,
respecting prescribed open domains, closed obstacles and forbidden intersections.

Source: the omitted support construction in §2.4, lines 269–280. Proof: intersect
each allowed domain with the open unit thickening of its compact core. Apply finite
compact separation in these smaller domains, and take the closures of the resulting
open thickenings. Their containment in the closed unit thickenings proves compactness
by properness. Each original compact core lies in an open subset of its enlargement,
so lies in its interior. All separations follow directly from the closure clauses.
Empty index types, empty cores and arbitrary (even diagonal) conflict relations are
allowed under the displayed separation hypotheses. -/
theorem exists_finite_compact_enlargement {X ι : Type*}
    [MetricSpace X] [ProperSpace X] [Finite ι]
    (K O F : ι → Set X) (R : ι → ι → Prop)
    (hK : ∀ i, IsCompact (K i)) (hO : ∀ i, IsOpen (O i))
    (hKO : ∀ i, K i ⊆ O i) (hF : ∀ i, IsClosed (F i))
    (hKF : ∀ i, Disjoint (K i) (F i))
    (hR : ∀ i j, R i j → Disjoint (K i) (K j)) :
    ∃ L : ι → Set X,
      (∀ i, IsCompact (L i) ∧ K i ⊆ interior (L i) ∧ L i ⊆ O i ∧
        Disjoint (L i) (F i)) ∧
      (∀ i j, R i j → Disjoint (L i) (L j)) := by
  obtain ⟨δ, hδ, hlocal, hpair⟩ := exists_finite_compact_separation K
    (fun i ↦ O i ∩ thickening 1 (K i)) F R hK
    (fun i ↦ (hO i).inter isOpen_thickening)
    (fun i ↦ Set.subset_inter (hKO i) (self_subset_thickening zero_lt_one _)) hF hKF hR
  refine ⟨fun i ↦ closure (thickening δ (K i)), ?_, hpair⟩
  intro i
  have hsub := (hlocal i).2.2.1
  refine ⟨(hK i).cthickening.of_isClosed_subset isClosed_closure
    ((hsub.trans Set.inter_subset_right).trans (thickening_subset_cthickening 1 _)),
    ?_, hsub.trans Set.inter_subset_left, (hlocal i).2.2.2⟩
  exact (self_subset_thickening hδ _).trans
    (isOpen_thickening.subset_interior_iff.mpr subset_closure)

end Metric
