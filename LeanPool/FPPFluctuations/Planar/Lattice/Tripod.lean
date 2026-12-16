/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Planar.Defs
public import LeanPool.FPPFluctuations.Planar.Lattice.Lattice
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Walks and tripods in connected lattice sets

Three marked vertices of a connected set can be joined to a common vertex by paths that
intersect only at that vertex. A marked vertex may itself be the junction.
-/

public section

namespace FPPFluctuations.Planar

open SimpleGraph

private theorem latticeWalk_of_sequence {S : Set (ℤ × ℤ)} (f : ℕ → ℤ × ℤ) (n : ℕ)
    (hm : ∀ i ≤ n, f i ∈ S) (he : ∀ i < n, LatAdj (f i) (f (i + 1))) :
    ∃ p : squareLattice.Walk (f 0) (f n), ∀ z ∈ p.support, z ∈ S := by
  induction n with
  | zero =>
    exact ⟨.nil, fun z hz => (Walk.mem_support_nil_iff.mp hz).symm ▸ hm 0 (Nat.le_refl _)⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih (fun i hi => hm i (Nat.le_succ_of_le hi))
      (fun i hi => he i (Nat.lt_succ_of_lt hi))
    refine ⟨p.concat (squareLattice_adj.mpr (he n (Nat.lt_succ_self _))), ?_⟩
    intro z hz
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    exact hz.elim (hp z) (fun e => e.symm ▸ hm (n + 1) (Nat.le_refl _))

/-- A nearest-neighbour sequence in a connected set gives a Mathlib walk in that set. -/
theorem latticeConnected_exists_walk {S : Set (ℤ × ℤ)} (hS : LatConnected S)
    {x y : ℤ × ℤ} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ p : squareLattice.Walk x y, ∀ z ∈ p.support, z ∈ S := by
  obtain ⟨n, f, h0, hn, hm, he⟩ := hS x hx y hy
  obtain ⟨p, hp⟩ := latticeWalk_of_sequence f n hm he
  exact ⟨p.copy h0 hn, by simpa only [Walk.support_copy] using hp⟩

private theorem latticeWalk_first_hit {u v : ℤ × ℤ} (p : squareLattice.Walk u v)
    (hp : p.IsPath) {S : Set (ℤ × ℤ)} (hv : v ∈ S) :
    ∃ a ∈ S, ∃ q : squareLattice.Walk u a, q.IsPath ∧ q.support ⊆ p.support ∧
      ∀ z ∈ q.support, z ≠ a → z ∉ S := by
  classical
  induction p with
  | nil =>
    exact ⟨_, hv, .nil, by simp, fun _ h => h, by simp⟩
  | @cons u w v h p ih =>
    by_cases hu : u ∈ S
    · exact ⟨u, hu, .nil, by simp, by simp, by simp⟩
    obtain ⟨a, ha, q, hq, hsub, havoid⟩ := ih ((Walk.cons_isPath_iff h p).mp hp).1 hv
    refine ⟨a, ha, q.cons h, ?_, ?_, ?_⟩
    · exact (Walk.cons_isPath_iff h q).mpr
        ⟨hq, fun hm => ((Walk.cons_isPath_iff h p).mp hp).2 (hsub hm)⟩
    · simp only [Walk.support_cons]
      intro z hz
      exact (List.mem_cons.mp hz).elim (fun e => List.mem_cons.mpr (Or.inl e))
        (fun hz => List.mem_cons.mpr (Or.inr (hsub hz)))
    · intro z hz hza
      exact (List.mem_cons.mp hz).elim (fun e => e.symm ▸ hu) (fun hz => havoid z hz hza)

/-- In a connected set, three paths to prescribed vertices can be chosen with disjoint
supports away from their common start. -/
theorem latticeConnected_exists_tripod {S : Set (ℤ × ℤ)} (hS : LatConnected S)
    (y : Fin 3 → ℤ × ℤ) (hy : ∀ i, y i ∈ S) :
    ∃ a ∈ S, ∃ p : ∀ i, squareLattice.Walk a (y i), (∀ i, (p i).IsPath) ∧
      (∀ i z, z ∈ (p i).support → z ∈ S) ∧
      ∀ ⦃i j⦄, i ≠ j → ∀ ⦃z⦄, z ∈ (p i).support → z ∈ (p j).support → z = a := by
  classical
  obtain ⟨p₀, hp₀⟩ := latticeConnected_exists_walk hS (hy 0) (hy 1)
  obtain ⟨p₂, hp₂⟩ := latticeConnected_exists_walk hS (hy 2) (hy 0)
  let p : squareLattice.Path (y 0) (y 1) := p₀.toPath
  let q : squareLattice.Path (y 2) (y 0) := p₂.toPath
  obtain ⟨a, ha, r, hr, hrs, hrdis⟩ := latticeWalk_first_hit q.val q.property
    (S := {z | z ∈ p.val.support}) p.val.start_mem_support
  change a ∈ p.val.support at ha
  obtain ⟨l, m, hl, hm, he⟩ := p.property.mem_support_iff_exists_append.mp ha
  let legs : ∀ i : Fin 3, squareLattice.Walk a (y i) :=
    Fin.cons l.reverse (Fin.cons m (Fin.cons r.reverse (fun i => Fin.elim0 i)))
  have hp : (l.append m).IsPath := he ▸ p.property
  have hls : ∀ z ∈ l.reverse.support, z ∈ p.val.support := by
    intro z hz
    rw [Walk.support_reverse, List.mem_reverse] at hz
    rw [he, Walk.mem_support_append_iff]
    exact Or.inl hz
  have hms : ∀ z ∈ m.support, z ∈ p.val.support := by
    intro z hz
    rw [he, Walk.mem_support_append_iff]
    exact Or.inr hz
  have hlm : ∀ z ∈ l.reverse.support, z ∈ m.support → z = a := by
    intro z hz hmz
    rw [Walk.support_reverse, List.mem_reverse] at hz
    by_contra hn
    exact (hp.ne_of_mem_support_of_append hn hz hmz) rfl
  have hrp : ∀ z ∈ r.reverse.support, z ∈ p.val.support → z = a := by
    intro z hz hpz
    rw [Walk.support_reverse, List.mem_reverse] at hz
    by_contra hn
    exact hrdis z hz hn hpz
  refine ⟨a, hp₀ a (p₀.support_toPath_subset_support ha), legs, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hl.reverse
    · exact hm
    · exact hr.reverse
  · intro i z hz
    fin_cases i
    · exact hp₀ z (p₀.support_toPath_subset_support (hls z hz))
    · exact hp₀ z (p₀.support_toPath_subset_support (hms z hz))
    · change z ∈ r.reverse.support at hz
      rw [Walk.support_reverse, List.mem_reverse] at hz
      exact hp₂ z (p₂.support_toPath_subset_support (hrs hz))
  · intro i j hij z hi hj
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hlm z hi hj
    · exact hrp z hj (hls z hi)
    · exact hlm z hj hi
    · exact (hij rfl).elim
    · exact hrp z hj (hms z hi)
    · exact hrp z hi (hls z hj)
    · exact hrp z hi (hms z hj)
    · exact (hij rfl).elim

end FPPFluctuations.Planar
