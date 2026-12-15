/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Channel
import Mathlib.Data.Nat.Find

/-! Locating exterior cuts of a marked walk while retaining both incident steps of a box visit. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- A dart participates in a box visit when it intersects the box in a layer copy used by that
box. The two endpoints of a participating dart are both marked. -/
def hitMarkedDart (L : ℕ) (box : Fin 4 → Set (Vertex 1)) (d : (latticeGraph 1).Dart) : Prop :=
  ∃ i, ∃ e ∈ edgesWithin L (box i),
    ¬ IsJoiningVertical L ⟨d.edge, d.edge_mem⟩ ∧ layerOf L ⟨d.edge, d.edge_mem⟩ = layerOf L e ∧
    ∃ z ∈ d.edge, z ∈ (e : Sym2 (Vertex 1)) ∧ z ∈ box i

/-- A vertex position is marked by its central geometry or by an incident visiting dart.
Indices refer to positions, so they distinguish repeated visits at one vertex. -/
def hitMarkedIndex {u v : Vertex 1} (L : ℕ) (box : Fin 4 → Set (Vertex 1))
    (central : Vertex 1 → Prop) (p : (latticeGraph 1).Walk u v) (j : ℕ) : Prop :=
  j ≤ p.length ∧ (central (p.getVert j) ∨ ∃ (i : ℕ) (hi : i < p.darts.length),
    (j = i ∨ j = i + 1) ∧ hitMarkedDart L box (getElem p.darts i hi))

/-- Either a box visit or a central support vertex yields a marked position on this piece. -/
theorem hit_exists_markedIndex {u v : Vertex 1} (L : ℕ) (box : Fin 4 → Set (Vertex 1))
    (central : Vertex 1 → Prop) (p : (latticeGraph 1).Walk u v)
    (h : (∃ i, VisitsBox L (box i) p) ∨ ∃ x ∈ p.support, central x) :
    ∃ j, hitMarkedIndex L box central p j := by
  rcases h with ⟨i, d, hd, he⟩ | ⟨x, hx, hc⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    exact ⟨j, (by simpa only [Walk.length_darts] using hj.le),
      Or.inr ⟨j, hj, Or.inl rfl, i, he⟩⟩
  · obtain ⟨j, hval, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    exact ⟨j, hj, Or.inl (hval.symm ▸ hc)⟩

/-- Between the first and last marked positions lie both endpoints of every visiting dart.
Every exterior dart has an unmarked endpoint on its exterior side. -/
theorem hit_extremal_marked_indices {u v : Vertex 1} (L : ℕ) (box : Fin 4 → Set (Vertex 1))
    (central : Vertex 1 → Prop) (p : (latticeGraph 1).Walk u v)
    (h : ∃ j, hitMarkedIndex L box central p j) :
    ∃ a b, hitMarkedIndex L box central p a ∧ hitMarkedIndex L box central p b ∧ a ≤ b ∧
      (∀ j, hitMarkedIndex L box central p j → a ≤ j ∧ j ≤ b) ∧
      ∀ (i : ℕ) (hi : i < p.darts.length),
        (i < a → ¬ central (p.getVert i) ∧ ¬ hitMarkedDart L box (getElem p.darts i hi)) ∧
        (b ≤ i → ¬ central (p.getVert (i + 1)) ∧ ¬ hitMarkedDart L box (getElem p.darts i hi)) := by
  classical
  let a := Nat.find h
  let b := Nat.findGreatest (hitMarkedIndex L box central p) p.length
  have ha : hitMarkedIndex L box central p a := Nat.find_spec h
  have hb : hitMarkedIndex L box central p b := Nat.findGreatest_spec ha.1 ha
  have hspan j (hj : hitMarkedIndex L box central p j) : a ≤ j ∧ j ≤ b :=
    ⟨Nat.find_min' h hj, Nat.le_findGreatest hj.1 hj⟩
  refine ⟨a, b, ha, hb, (hspan b hb).1, hspan, ?_⟩
  intro i hi
  have hil : i < p.length := by simpa only [Walk.length_darts] using hi
  refine ⟨fun hia => ⟨?_, ?_⟩, fun hbi => ⟨?_, ?_⟩⟩
  · exact fun hz => (Nat.not_le_of_lt hia) (hspan i ⟨hil.le, Or.inl hz⟩).1
  · exact fun hd => (Nat.not_le_of_lt hia) (hspan i ⟨hil.le, Or.inr ⟨i, hi, Or.inl rfl, hd⟩⟩).1
  · exact fun hz => (Nat.not_le_of_lt (by omega : b < i + 1))
      (hspan (i + 1) ⟨hil, Or.inl hz⟩).2
  · exact fun hd => (Nat.not_le_of_lt (by omega : b < i + 1))
      (hspan (i + 1) ⟨hil, Or.inr ⟨i, hi, Or.inr rfl, hd⟩⟩).2

/-- Each dart before the first mark has an unmarked tail and makes no box visit. One unmarked
endpoint suffices for the field comparison at a mark. -/
theorem hit_take_darts_unmarked {L : ℕ} {box : Fin 4 → Set (Vertex 1)}
    {u v : Vertex 1} {central : Vertex 1 → Prop} (p : (latticeGraph 1).Walk u v)
    (a : ℕ) (h : ∀ n < a, ¬ hitMarkedIndex L box central p n)
    (d : (latticeGraph 1).Dart) (hd : d ∈ (p.take a).darts) :
    ¬ central d.fst ∧ ¬ hitMarkedDart L box d := by
  rw [Walk.darts_take] at hd
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
  have hj' := hj
  simp only [List.length_take] at hj'
  have hjd : j < p.darts.length := by omega
  have hjl : j ≤ p.length := by rw [Walk.length_darts] at hjd; exact hjd.le
  simp only [List.getElem_take]
  refine ⟨fun hc => h j (by omega) ⟨hjl, Or.inl ?_⟩,
    fun hv => h j (by omega) ⟨hjl, Or.inr ⟨j, hjd, Or.inl rfl, hv⟩⟩⟩
  simpa only [Walk.darts_getElem_eq_getVert] using hc

/-- Each dart after the last mark has an unmarked head and makes no box visit. -/
theorem hit_drop_darts_unmarked {L : ℕ} {box : Fin 4 → Set (Vertex 1)}
    {u v : Vertex 1} {central : Vertex 1 → Prop} (p : (latticeGraph 1).Walk u v)
    (b : ℕ) (h : ∀ n, b < n → ¬ hitMarkedIndex L box central p n)
    (d : (latticeGraph 1).Dart) (hd : d ∈ (p.drop b).darts) :
    ¬ central d.snd ∧ ¬ hitMarkedDart L box d := by
  rw [Walk.darts_drop] at hd
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
  have hj' := hj
  simp only [List.length_drop] at hj'
  have hjd : b + j < p.darts.length := by omega
  have hjl : b + j + 1 ≤ p.length := by rw [Walk.length_darts] at hjd; omega
  simp only [List.getElem_drop]
  refine ⟨fun hc => h (b + j + 1) (by omega) ⟨hjl, Or.inl ?_⟩,
    fun hv => h (b + j + 1) (by omega) ⟨hjl, Or.inr ⟨b + j, hjd, Or.inr rfl, hv⟩⟩⟩
  simpa only [Walk.darts_getElem_eq_getVert] using hc

end FPPCurvature
