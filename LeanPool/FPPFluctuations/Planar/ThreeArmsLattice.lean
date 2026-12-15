/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Planar.Defs
import LeanPool.FPPFluctuations.Planar.Lattice.Tripod
import LeanPool.FPPFluctuations.Planar.Lattice.Junction

/-!
# The lattice three-arms obstruction

A tripod in the first inner set supplies the junction for three walks to the second inner set.
For each pair of walks, the remaining arm supplies a walk from the unused neighbour to the
exterior, where winding vanishes. The winding obstruction at the junction rules this out.
-/

public section

namespace FPPFluctuations.Planar

open SimpleGraph

private theorem latticeBox_as_interval (N : ℤ) :
    LatBox N = Set.Icc (-N, -N) (N, N) := by
  ext z
  simp only [LatBox, Set.mem_ofPred_eq, abs_le, Set.mem_Icc, Prod.le_def]
  tauto

private theorem latticeBox_inner_subset (N : ℤ) : LatBox (N - 1) ⊆ LatBox N := by
  intro z hz
  change |z.1| ≤ N - 1 ∧ |z.2| ≤ N - 1 at hz
  exact ⟨by omega, by omega⟩

private theorem latticeBox_exists_outward_neighbour {N : ℤ} {z : ℤ × ℤ}
    (hz : z ∉ LatBox (N - 1)) :
    ∃ e, squareLattice.Adj z e ∧ e ∉ LatBox N := by
  simp only [LatBox, Set.mem_ofPred_eq, abs_le, not_and_or, not_le] at hz
  rcases hz with (hz | hz) | (hz | hz)
  · refine ⟨(z.1 - 1, z.2), squareLattice_adj_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), ?_⟩
    intro he
    have := (abs_le.mp he.1).1
    change -N ≤ z.1 - 1 at this
    omega
  · refine ⟨(z.1 + 1, z.2), squareLattice_adj_iff.mpr (Or.inl ⟨rfl, rfl⟩), ?_⟩
    intro he
    have := (abs_le.mp he.1).2
    change z.1 + 1 ≤ N at this
    omega
  · refine ⟨(z.1, z.2 - 1), squareLattice_adj_iff.mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), ?_⟩
    intro he
    have := (abs_le.mp he.2).1
    change -N ≤ z.2 - 1 at this
    omega
  · refine ⟨(z.1, z.2 + 1), squareLattice_adj_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
    intro he
    have := (abs_le.mp he.2).2
    change z.2 + 1 ≤ N at this
    omega

private theorem latticeArms_fin_ne (i : Fin 3) : i + 2 ≠ i ∧ i + 2 ≠ i + 1 := by
  revert i
  decide

/-- Three disjoint lattice arms cannot all join both inner sets to the boundary ring. -/
theorem latticeNoThreeArms : LatticeNoThreeArms := by
  classical
  intro N B₁ B₂ K hB₁ hB₂ hbox₁ hbox₂ hBB hK hboxK hKK hKB htouch₁ htouch₂ hring
  choose x₁ hx₁ y₁ hy₁ he₁ using htouch₁
  choose x₂ hx₂ y₂ hy₂ he₂ using htouch₂
  choose z hz hzring using hring
  choose e he heout using fun i => latticeBox_exists_outward_neighbour (hzring i)
  obtain ⟨a, ha, l, hl, hlB, hll⟩ := latticeConnected_exists_tripod hB₁ y₁ hy₁
  have hKB₁ (i : Fin 3) : Disjoint (K i) B₁ :=
    (hKB i).mono_right Set.subset_union_left
  have hBB₁ (v : ℤ × ℤ) (hv : v ∈ B₂) : v ∉ B₁ :=
    fun hv' => Set.disjoint_left.mp hBB hv' hv
  let s (i : Fin 3) := (l i).concat (squareLattice_adj.mpr (he₁ i)).symm
  have hsPath (i : Fin 3) : (s i).IsPath :=
    (hl i).concat (fun hx => Set.disjoint_left.mp (hKB₁ i) (hx₁ i) (hlB i _ hx)) _
  have hsNil (i : Fin 3) : ¬ (s i).Nil :=
    Walk.not_nil_of_ne (fun h => Set.disjoint_left.mp (hKB₁ i) (hx₁ i) (h ▸ ha))
  have hsMem (i : Fin 3) (v : ℤ × ℤ) (hv : v ∈ (s i).tail.support) :
      (v ∈ (l i).support ∧ v ≠ a) ∨ v ∈ K i := by
    rw [Walk.support_tail_of_not_nil _ (hsNil i)] at hv
    have hn : v ≠ a := by
      intro h
      subst v
      have hd := (hsPath i).support_nodup
      rw [← (s i).cons_tail_support, List.nodup_cons] at hd
      exact hd.1 hv
    have hvs := List.mem_of_mem_tail hv
    change v ∈ ((l i).concat _).support at hvs
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hvs
    exact hvs.elim (fun h => Or.inl ⟨h, hn⟩) (fun h => Or.inr (h.symm ▸ hx₁ i))
  have hsDisj {i j : Fin 3} (hij : i ≠ j) (v : ℤ × ℤ)
      (hi : v ∈ (s i).tail.support) (hj : v ∈ (s j).tail.support) : False := by
    rcases hsMem i v hi with ⟨hi, hne⟩ | hi <;> rcases hsMem j v hj with ⟨hj, _⟩ | hj
    · exact hne (hll hij hi hj)
    · exact Set.disjoint_left.mp (hKB₁ j) hj (hlB i _ hi)
    · exact Set.disjoint_left.mp (hKB₁ i) hi (hlB j _ hj)
    · exact Set.disjoint_left.mp (hKK hij) hi hj
  choose t ht using fun i => latticeConnected_exists_walk (hK i) (hx₁ i) (hx₂ i)
  choose u hu using fun i => latticeConnected_exists_walk hB₂ (hy₂ i) (hy₂ 0)
  choose r hr using fun i => latticeConnected_exists_walk (hK i) (hx₁ i) (hz i)
  let v (i : Fin 3) := (s i).snd
  let p (i : Fin 3) : squareLattice.Walk (v i) (y₂ 0) :=
    (s i).tail.append ((t i).append ((u i).cons (squareLattice_adj.mpr (he₂ i))))
  let q (i : Fin 3) : squareLattice.Walk (v i) (e i) :=
    (s i).tail.append ((r i).concat (he i))
  have hpMem (i : Fin 3) (w : ℤ × ℤ) (hw : w ∈ (p i).support) :
      (w ∈ (l i).support ∧ w ≠ a) ∨ w ∈ K i ∨ w ∈ B₂ := by
    simp only [p, Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hw
    rcases hw with hw | hw | rfl | hw
    · exact (hsMem i w hw).imp_right Or.inl
    · exact Or.inr (Or.inl (ht i _ hw))
    · exact Or.inr (Or.inl (hx₂ i))
    · exact Or.inr (Or.inr (hu i _ hw))
  have hpAvoid (i : Fin 3) : a ∉ (p i).support := by
    intro h
    rcases hpMem i a h with ⟨_, hn⟩ | h | h
    · exact hn rfl
    · exact Set.disjoint_left.mp (hKB₁ i) h ha
    · exact hBB₁ a h ha
  have hqMem (i : Fin 3) (w : ℤ × ℤ) (hw : w ∈ (q i).support) :
      (w ∈ (l i).support ∧ w ≠ a) ∨ w ∈ K i ∨ w = e i := by
    simp only [q, Walk.mem_support_append_iff, Walk.support_concat, List.mem_append,
      List.mem_singleton] at hw
    rcases hw with hw | hw | hw
    · exact (hsMem i w hw).imp_right Or.inl
    · exact Or.inr (Or.inl (hr i _ hw))
    · exact Or.inr (Or.inr hw)
  have hpBox (i : Fin 3) (w : ℤ × ℤ) (hw : w ∈ (p i).support) : w ∈ LatBox N := by
    rcases hpMem i w hw with ⟨h, _⟩ | h | h
    · exact latticeBox_inner_subset N (hbox₁ (hlB i w h))
    · exact hboxK i h
    · exact latticeBox_inner_subset N (hbox₂ h)
  have hqDisj {i j : Fin 3} (hij : i ≠ j) (w : ℤ × ℤ)
      (hq : w ∈ (q i).support) (hp : w ∈ (p j).support) : False := by
    rcases hqMem i w hq with ⟨hq, hn⟩ | hq | rfl
    · rcases hpMem j w hp with ⟨hp, _⟩ | hp | hp
      · exact hn (hll hij hq hp)
      · exact Set.disjoint_left.mp (hKB₁ j) hp (hlB i _ hq)
      · exact hBB₁ w hp (hlB i _ hq)
    · rcases hpMem j w hp with ⟨hp, _⟩ | hp | hp
      · exact Set.disjoint_left.mp (hKB₁ i) hq (hlB j _ hp)
      · exact Set.disjoint_left.mp (hKK hij) hq hp
      · exact Set.disjoint_left.mp (hKB i) hq (Or.inr hp)
    · exact heout i (hpBox j _ hp)
  have hqAvoid (i : Fin 3) : a ∉ (q i).support := by
    intro hw
    rcases hqMem i a hw with ⟨_, hn⟩ | hm | heq
    · exact hn rfl
    · exact Set.disjoint_left.mp (hKB₁ i) hm ha
    · exact heout i (heq ▸ latticeBox_inner_subset N (hbox₁ ha))
  let h (i : Fin 3) := (s i).adj_snd (hsNil i)
  have hinj : Function.Injective v := by
    intro i j eij
    by_contra hij
    have hm (k : Fin 3) : v k ∈ (s k).tail.support := by
      rw [Walk.support_tail_of_not_nil _ (hsNil k)]
      exact (s k).snd_mem_tail_support (hsNil k)
    exact hsDisj hij (v i) (hm i) (eij.symm ▸ hm j)
  let c (i : Fin 3) := ((p i).cons (h i)).append ((p (i + 1)).cons (h (i + 1))).reverse
  have hcMem (i : Fin 3) (w : ℤ × ℤ) (hw : w ∈ (c i).support) :
      w = a ∨ w ∈ (p i).support ∨ w ∈ (p (i + 1)).support := by
    simp only [c, Walk.mem_support_append_iff, Walk.support_cons, Walk.support_reverse,
      List.mem_reverse, List.mem_cons] at hw
    tauto
  have hqOff (i : Fin 3) (w : ℤ × ℤ) (hw : w ∈ (q (i + 2)).support) : w ∉ (c i).support := by
    intro hc
    rcases hcMem i w hc with rfl | hc | hc
    · exact hqAvoid (i + 2) hw
    · exact hqDisj (latticeArms_fin_ne i).1 w hw hc
    · exact hqDisj (latticeArms_fin_ne i).2 w hw hc
  refine latticeJunction_winding_obstruction h p hpAvoid hinj
    (fun i => hqOff i _ (q (i + 2)).start_mem_support) ?_
  intro i
  change winding (c i) (v (i + 2)) = 0
  rw [winding_eq_of_walk (c i) (q (i + 2)) (hqOff i)]
  refine winding_eq_zero_of_notMem_Icc (a := (-N, -N)) (b := (N, N)) _ ?_ ?_
  · rw [← latticeBox_as_interval]
    intro w hw
    rcases hcMem i w hw with rfl | hw | hw
    · exact latticeBox_inner_subset N (hbox₁ ha)
    · exact hpBox i w hw
    · exact hpBox (i + 1) w hw
  · rw [← latticeBox_as_interval]
    exact heout (i + 2)

end FPPFluctuations.Planar
