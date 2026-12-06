/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C180ProjectedJet.C180ReviewModel.ProjectedJet
public import LeanPool.C180ProjectedJet.C180Anchor.Schedule

/-! Actual partition by positions within each occupied ray. There are
exactly m nonempty layers, where m is the largest payload - ray population.
The construction is for arbitrary finite signed - pair representatives. -/

@[expose] public section

noncomputable section
open Set Finset Submodule
open scoped BigOperators

namespace C180.Anchor

/-- Zero-based rank of a label in one ray fiber. -/
def rayRank {d : ℕ} (S : Finset (Lattice d)) (P : Submodule ℝ (Space d))
    (h : rayFiber S P) : ℕ :=
  (Fintype.equivFin (rayFiber S P) h).val

/-- Rank of a support label within its real-line fiber. -/
def rankLabel {d : ℕ} (S : Finset (Lattice d)) (h : S) : ℕ :=
  rayRank S (ray h.val) ⟨h.val, by classical exact Finset.mem_filter.2 ⟨h.property, rfl⟩⟩

theorem rankLabel_under_fixed_ray {d : ℕ} (S : Finset (Lattice d))
    {P : Submodule ℝ (Space d)} {h : Lattice d} (hh : h ∈ S) (ep : ray h = P) :
    rankLabel S ⟨h, hh⟩=rayRank S P ⟨h, by classical exact Finset.mem_filter.2 ⟨hh, ep⟩⟩ := by
  subst P
  rfl

theorem rankLabel_lt {d : ℕ} (S : Finset (Lattice d)) (h : S) :
    rankLabel S h < maxRayMultiplicity S := by
  have hm : (rayFiber S (ray h.val)).card ≤ maxRayMultiplicity S :=
    Finset.le_sup (f := fun h => (rayFiber S (ray h)).card) h.property
  unfold rankLabel rayRank
  apply LT.lt.trans_le (Fin.isLt _)
  simpa only [Fintype.card_coe] using hm

/-- The labels at the specified rank across all occupied lines. -/
def directionLayer {d : ℕ} (S : Finset (Lattice d)) (i : Fin (maxRayMultiplicity S)) :
    Finset (Lattice d) :=
  by classical exact S.filter (fun h => ∃ hh : h ∈ S, rankLabel S ⟨h, hh⟩=i.val)

theorem directionLayer_mem {d : ℕ} (S : Finset (Lattice d)) (i : Fin (maxRayMultiplicity S))
    (h : Lattice d) : h ∈ directionLayer S i ↔ ∃ hh : h ∈ S, rankLabel S ⟨h, hh⟩=i.val := by
  classical
  unfold directionLayer
  rw [Finset.mem_filter]
  exact ⟨And.right, fun ⟨hh, hr⟩ => ⟨hh, ⟨hh, hr⟩⟩⟩

theorem same_ray_ranks_injective {d : ℕ} (S : Finset (Lattice d)) {h k : S}
    (r : ray h.val = ray k.val) (e : rankLabel S h = rankLabel S k) : h = k := by
  classical
  let P := ray h.val
  let u : rayFiber S P := ⟨h.val, Finset.mem_filter.2 ⟨h.property, rfl⟩⟩
  let v : rayFiber S P := ⟨k.val, Finset.mem_filter.2 ⟨k.property, r.symm⟩⟩
  have equality : rayRank S P u = rayRank S P v :=
    (rankLabel_under_fixed_ray S h.property rfl).symm.trans
      (e.trans (rankLabel_under_fixed_ray S k.property r.symm))
  have xy := (Fintype.equivFin (rayFiber S P)).injective (Fin.ext equality)
  apply Subtype.ext
  exact congrArg (fun w : rayFiber S P => w.val) xy

theorem directionLayer_nonempty {d : ℕ} (S : Finset (Lattice d)) (i : Fin (maxRayMultiplicity S)) :
    (directionLayer S i).Nonempty := by
  classical
  have sn : S.Nonempty := by
    by_contra e
    have z := Finset.not_nonempty_iff_eq_empty.mp e
    have k : maxRayMultiplicity S = 0 := by simp [maxRayMultiplicity, z]
    have w : i.val < maxRayMultiplicity S := i.isLt
    exact Nat.not_lt_zero i.val (lt_of_lt_of_eq w k)
  obtain ⟨h, hh, rh⟩ := Finset.sup_mem_of_nonempty (s := S)
    (f := fun h => (rayFiber S (ray h)).card) sn
  let P := ray h
  have sz : Fintype.card (rayFiber S P) = maxRayMultiplicity S := by
    change Fintype.card (rayFiber S (ray h)) = S.sup (fun k => (rayFiber S (ray k)).card)
    simpa only [Fintype.card_coe] using rh
  have jlt : i.val < Fintype.card (rayFiber S P) := lt_of_lt_of_eq i.isLt sz.symm
  let j : Fin (Fintype.card (rayFiber S P)) := ⟨i.val, jlt⟩
  let e := Fintype.equivFin (rayFiber S P)
  let k := e.symm j
  have hk : k.val ∈ S ∧ ray k.val = P := Finset.mem_filter.1 k.property
  have er : rankLabel S ⟨k.val, hk.1⟩=i.val := by
    rw [rankLabel_under_fixed_ray S hk.1 hk.2]
    change (e (e.symm j)).val = i.val
    rw [e.apply_symm_apply]
  exact ⟨k.val, (directionLayer_mem S i _).mpr ⟨hk.1, er⟩⟩

theorem directionLayer_legal {d : ℕ} {S : Finset (Lattice d)} (s0 : (0 : Lattice d) ∉ S)
    (i : Fin (maxRayMultiplicity S)) : admissibleLayer S (directionLayer S i) := by
  have sub : directionLayer S i ⊆ S := by
    intro h hh
    obtain ⟨hn, _⟩ := (directionLayer_mem S i h).mp hh
    exact hn
  have nonempty : (directionLayer S i).Nonempty := directionLayer_nonempty S i
  refine ⟨sub, nonempty, ?_⟩
  intro h hh k hk ne kr
  obtain ⟨hr, hi⟩ := (directionLayer_mem S i h).1 hh
  obtain ⟨ks, ki⟩ := (directionLayer_mem S i k).1 hk
  have k0 : k ≠ 0 := fun eq => s0 (eq ▸ ks)
  have hmem : physical h ∈ ray k := reverse_ray (a := k) (b := h) k0 kr
  have re : ray h = ray k := le_antisymm
    (ray_le_from_point (a := h) (P := ray k) hmem) (ray_le_from_point (a := k) (P := ray h) kr)
  have eq := same_ray_ranks_injective S (h := ⟨h, hr⟩) (k := ⟨k, ks⟩) re (hi.trans ki.symm)
  exact ne (congrArg (fun w : S => w.val) eq.symm)

theorem direction_layer_partition {d : ℕ} (S : Finset (Lattice d)) :
    (Finset.univ.biUnion (directionLayer S)) = S ∧
      (∑ i, (directionLayer S i).card) = S.card := by
  classical
  have eq : (Finset.univ.biUnion (directionLayer S)) = S := by
    ext h
    constructor
    · intro hh
      obtain ⟨i, _, hm⟩ := Finset.mem_biUnion.1 hh
      exact ((directionLayer_mem S i h).1 hm).choose
    · intro hh
      let i : Fin (maxRayMultiplicity S) := ⟨rankLabel S ⟨h, hh⟩, rankLabel_lt S ⟨h, hh⟩⟩
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (directionLayer_mem S i h).2 ⟨hh, rfl⟩⟩
  refine ⟨eq, ?_⟩
  have dis : ((Finset.univ : Finset (Fin (maxRayMultiplicity S))) : Set (Fin (maxRayMultiplicity
    S))).PairwiseDisjoint
      (directionLayer S) := by
    intro i hi j hj ij
    apply Finset.disjoint_left.mpr
    intro h h₁ h₂
    obtain ⟨ht, e₁⟩ := (directionLayer_mem S i h).1 h₁
    obtain ⟨hs, e₂⟩ := (directionLayer_mem S j h).1 h₂
    exact ij (Fin.ext (e₁.symm.trans e₂))
  rw [←Finset.card_biUnion dis, eq]

theorem original_two_bank_arbitrary_support {d : ℕ} (hd : 3 ≤ d)
    (S : Finset (Lattice d)) (s0 : (0 : Lattice d) ∉ S) :
    ∃ (R : Finset (Lattice d)) (rows : Finset (Row d)) (a : S → Bool → Lattice d),
      ValidBank S R rows ∧ R.card = 2 * S.card + 2 * maxRayMultiplicity S ∧
      (∀ h q, (h.val, a h q) ∈ rows) ∧ (∀ h, a h false ≠ a h true) := by
  classical
  let ls := List.ofFn (directionLayer S)
  have legal : ∀ G ∈ ls, admissibleLayer S G := by
    intro G hg
    obtain ⟨i, rfl⟩ := (List.mem_ofFn.1 hg)
    exact directionLayer_legal s0 i
  have covers : ∀ h ∈ S, ∃ G ∈ ls, h ∈ G := by
    intro h hh
    have he : h ∈ Finset.univ.biUnion (directionLayer S) := by rwa [(direction_layer_partition
      S).1]
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 he
    exact ⟨directionLayer S i, List.mem_ofFn.2 ⟨i, rfl⟩, hi⟩
  have b : referenceBudget ls = S.card + maxRayMultiplicity S := by
    unfold referenceBudget ls
    rw [List.map_ofFn, List.sum_ofFn]
    change (∑ i, ((directionLayer S i).card + 1)) = S.card + maxRayMultiplicity S
    rw [Finset.sum_add_distrib, (direction_layer_partition S).2]
    simp
  obtain ⟨R, rows, a, vg, cb, ar, ra⟩ := two_actual_banks_for_layers hd s0 ls legal covers
  refine ⟨R, rows, a, vg, ?_, ar, ra⟩
  rw [cb, b, mul_add]

end C180.Anchor
