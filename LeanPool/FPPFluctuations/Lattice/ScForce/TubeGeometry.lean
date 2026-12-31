/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.Defs
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Lattice
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Cardinality bounds for the vertices and internal edges of a lattice tube. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.Percolation SimpleGraph
open scoped BigOperators

private noncomputable def scForce_heights (t r : ℝ) (i : ℤ) : Finset ℤ :=
  Finset.Icc ⌈t * i - r⌉ ⌊t * i + r⌋

private theorem scForce_card_heights (t r : ℝ) (hr : 0 ≤ r) (i : ℤ) :
    ((scForce_heights t r i).card : ℝ) ≤ 2 * r + 1 := by
  let c := t * (i : ℝ)
  change ((Finset.Icc ⌈c - r⌉ ⌊c + r⌋).card : ℝ) ≤ _
  by_cases h : ⌈c - r⌉ ≤ ⌊c + r⌋
  · rw [← Int.cast_natCast, Int.card_Icc_of_le (a := ⌈c - r⌉) (b := ⌊c + r⌋) (by omega),
      Int.cast_sub, Int.cast_add, Int.cast_one]
    linarith only [Int.floor_le (c + r), Int.le_ceil (c - r)]
  · rw [Finset.Icc_eq_empty h, Finset.card_empty, Nat.cast_zero]
    positivity

/-- All vertices between columns zero and `n` within transverse distance `r`. -/
theorem scForce_exists_tube_vertices (n : ℕ) (t r : ℝ) (hr : 0 ≤ r) :
    ∃ V : Finset (Vertex 1),
      (∀ x, x ∈ V ↔ 0 ≤ x.1 ∧ x.1 ≤ n ∧ |(x.2 0 : ℝ) - t * x.1| ≤ r) ∧
      (V.card : ℝ) ≤ (n + 1) * (2 * r + 1) := by
  classical
  let I := Finset.Icc (0 : ℤ) (n : ℤ)
  let S := I.sigma (scForce_heights t r)
  let V := S.image (fun p => vtx p.1 p.2)
  have hI : I.card = n + 1 := by
    dsimp [I]
    rw [Int.card_Icc]
    omega
  refine ⟨V, ?_, ?_⟩
  · intro x
    have hx : vtx x.1 (x.2 0) = x := by
      refine Prod.ext (show (vtx x.1 (x.2 0)).1 = x.1 from rfl) ?_
      funext j
      rw [Subsingleton.elim j 0]
      rfl
    have hmem (i j : ℤ) : j ∈ scForce_heights t r i ↔ |(j : ℝ) - t * i| ≤ r := by
      rw [scForce_heights, Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
      constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]
    constructor
    · intro h
      obtain ⟨⟨i, j⟩, hp, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hi, hj⟩ := Finset.mem_sigma.mp hp
      exact ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2, (hmem i j).mp hj⟩
    · rintro ⟨h0, hn, hrx⟩
      exact Finset.mem_image.mpr
        ⟨⟨x.1, x.2 0⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_Icc.mpr ⟨h0, hn⟩, (hmem _ _).mpr hrx⟩, hx⟩
  · have hs : (S.card : ℝ) ≤ (n + 1) * (2 * r + 1) := by
      rw [show S.card = ∑ i ∈ I, (scForce_heights t r i).card from Finset.card_sigma I _,
        Nat.cast_sum]
      calc
        _ ≤ ∑ _ ∈ I, (2 * r + 1) := Finset.sum_le_sum fun i _ => scForce_card_heights t r hr i
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hI, Nat.cast_add, Nat.cast_one]
    have hV : (V.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_image_le
    exact hV.trans hs

private noncomputable def scForce_incident (x : Vertex 1) : Finset (Edge 1) := by
  classical
  exact ((latticeGraph 1).incidenceFinset x).attach.map
    ⟨fun (e : ↥((latticeGraph 1).incidenceFinset x)) =>
      ⟨e.val, (mem_incidenceFinset.mp e.property).1⟩, fun _ _ h =>
      Subtype.ext (congrArg (fun e : Edge 1 => e.val) h)⟩

private theorem scForce_card_incident (x : Vertex 1) : (scForce_incident x).card = 4 := by
  classical
  rw [scForce_incident, Finset.card_map, Finset.card_attach, card_incidenceFinset_eq_degree,
    degree_latticeGraph]

/-- At most four internal edges per vertex suffice to cover all edges of walks in the tube. -/
theorem scForce_exists_internal_edges (V : Finset (Vertex 1)) :
    ∃ E : Finset (Edge 1), E.card ≤ V.card * 4 ∧
      ∀ e : Edge 1, (∀ x ∈ e.val, x ∈ V) → e ∈ E := by
  classical
  let A := V.biUnion scForce_incident
  let E := A.filter (fun e => ∀ x ∈ e.val, x ∈ V)
  refine ⟨E, (Finset.card_filter_le _ _).trans ?_, ?_⟩
  · exact Finset.card_biUnion_le_card_mul V _ _ (fun x _ => (scForce_card_incident x).le)
  · intro e he
    obtain ⟨x, hx⟩ : ∃ x, x ∈ e.val := by
      obtain ⟨p, hp⟩ := Sym2.mk_surjective e.val
      exact ⟨p.1, hp ▸ Sym2.mem_mk_left p.1 p.2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x, he x hx, ?_⟩, he⟩
    rw [scForce_incident, Finset.mem_map]
    exact ⟨⟨e.val, mem_incidenceFinset.mpr ⟨e.property, hx⟩⟩,
      Finset.mem_attach _ _, Subtype.ext rfl⟩

end FPPLattice

end
