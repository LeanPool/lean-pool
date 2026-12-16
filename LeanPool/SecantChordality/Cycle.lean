/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.SecantChordality.Definitions
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-! # Induced cycles in connected graphs of degree two -/

public section

namespace ChoeJung2502

/-- A connected finite graph in which every vertex has exactly two neighbors is an induced cycle. -/
theorem hasInducedCycle_of_two_regular_connected {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n))
    (hdeg : ∀ v : Fin n, ∃ u w : Fin n, u ≠ w ∧ ∀ z : Fin n, G.Adj v z ↔ z = u ∨ z = w)
    (hcut : ∀ S : Finset (Fin n), S.Nonempty → S ⊂ Finset.univ →
      ∃ a ∈ S, ∃ b ∉ S, G.Adj a b) :
    HasInducedCycle G n := by
  classical
  have degree (v : Fin n) : (G.neighborSet v).ncard = 2 := by
    obtain ⟨a, b, hab, h⟩ := hdeg v
    have heq : G.neighborSet v = {a, b} := Set.ext h
    rw [heq, Set.ncard_pair hab]
  let v : Fin n := ⟨0, by omega⟩
  let C := G.connectedComponentMk v
  obtain ⟨a, b, hab, hv⟩ := hdeg v
  obtain ⟨p, hp, hs⟩ :=
    (show G.IsCycles from fun {w} _ ↦ degree w)
      |>.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := C) SimpleGraph.ConnectedComponent.connectedComponentMk_mem ⟨a, (hv a).2 (.inl rfl)⟩
  have hfull : C.supp = Set.univ := by
    by_contra h
    let S := C.supp.toFinset
    have hS (x : Fin n) : x ∈ S ↔ x ∈ C.supp := Set.mem_toFinset
    have hproper : S ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ h ?_⟩
      exact Set.eq_univ_of_forall fun x ↦ (hS x).mp (heq ▸ Finset.mem_univ x)
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      hcut S ⟨v, (hS v).mpr SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩ hproper
    exact hy ((hS y).mpr ((C.mem_supp_congr_adj hxy).mp ((hS x).mp hx)))
  have hham : p.IsHamiltonianCycle :=
    SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
      ⟨hp, fun w ↦ p.mem_verts_toSubgraph.mp (by rw [hs, hfull]; exact Set.mem_univ _)⟩
  have hlen : p.length = n := by simpa using hham.length_eq
  obtain ⟨f⟩ := (SimpleGraph.cycleGraph_isContained_iff (by omega)).mpr ⟨v, p, hp, hlen⟩
  refine ⟨hn, f, f.injective, fun i j ↦ ?_⟩
  have cycle_degree (i : Fin n) : ((SimpleGraph.cycleGraph n).neighborSet i).ncard = 2 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [SimpleGraph.ncard_neighborSet, SimpleGraph.cycleGraph_degree_three_le]
  have himage : f '' (SimpleGraph.cycleGraph n).neighborSet i = G.neighborSet (f i) := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact f.toHom.map_adj hw
    · rw [degree, Set.ncard_image_of_injective _ (show Function.Injective (⇑f) from f.injective),
        cycle_degree]
  have hreflect : G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph n).Adj i j := by
    refine ⟨fun hij ↦ ?_, f.toHom.map_adj⟩
    have hmem : f j ∈ G.neighborSet (f i) := hij
    rw [← himage] at hmem
    obtain ⟨w, hw, h⟩ := hmem
    exact f.injective h ▸ hw
  let : NeZero n := ⟨by omega⟩
  have hone : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have step (i j : Fin n) : (j - i).val = 1 ↔ j.val = (i.val + 1) % n := calc
    _ ↔ j - i = 1 := by rw [Fin.ext_iff, hone]
    _ ↔ j = 1 + i := sub_eq_iff_eq_add
    _ ↔ _ := by rw [add_comm (1 : Fin n), Fin.ext_iff, Fin.val_add, hone]
  rw [hreflect, SimpleGraph.cycleGraph_adj', step, step]
  exact or_comm

end ChoeJung2502
