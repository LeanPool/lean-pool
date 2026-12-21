/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Polygon

/-!
# Incidence from parametrized polygon boundaries

An intersection of the boundary of a lifted face with an open edge
is witnessed on the lower side of the characteristic square. The
subdivision places it on a recorded occurrence. A closed one-cell
cannot meet the open one-cell of a different edge.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}}

private theorem closed_meets_open {X : Type*} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] {a b : EdgeMap.edge X} {x : X}
    (hc : x ∈ RelCWComplex.closedCell 1 a) (ho : x ∈ RelCWComplex.openCell 1 b) :
    a = b := by
  obtain ⟨z, hz, rfl⟩ := hc
  rcases (mem_closedBall.mp hz).lt_or_eq with hi|hb
  · by_contra hn
    exact (RelCWComplex.disjoint_openCell_of_ne (C := (univ : Set X)) (by simp [hn] :
      (⟨1, a⟩ : Σ n, RelCWComplex.cell (univ : Set X) n) ≠ ⟨1, b⟩)).notMem_of_mem_left
      ⟨z, hi, rfl⟩ ho
  · have low := RelCWComplex.cellFrontier_subset_skeletonLT 1 a ⟨z, hb, rfl⟩
    exact ((RelCWComplex.disjoint_skeletonLT_openCell (j := b) le_rfl).notMem_of_mem_left
      low ho).elim

theorem walk_mem_closedCell (edge : Fin m.edges ≃ RelCWComplex.cell m.src.carrier 1)
    (a : m.End) (t : I) :
    m.walk edge a t ∈ RelCWComplex.closedCell (C := (univ : Set m.src.carrier)) 1 (edge a.1) := by
  rw [← EdgeMap.path_range (X := m.src.carrier)]
  rcases a with ⟨i, _|_⟩
  · exact ⟨unitInterval.symm t, rfl⟩
  · exact ⟨t, rfl⟩

/-- This proves the incidence field of the source marking directly
from the boundary equations, before the marking itself is constructed. -/
theorem boundary_incidence (T : TargetData m)
    (edge : Fin m.edges ≃ RelCWComplex.cell m.src.carrier 1)
    (face : (Σ j : Fin m.faces, Fin (m.X.k j)) ≃ RelCWComplex.cell m.src.carrier 2)
    (bottom : ∀ (j : Fin m.faces) (k : Fin (m.X.k j)) (p : Fin m.positions)
      (u v : List (Fin m.positions)), T.positions j = u ++ p :: v → ∀ t s : I,
      (s : ℝ) * ((T.positions j).length : ℝ) = (v.length : ℝ) + (t : ℝ) →
      m.faceAt (face ⟨j, k⟩) (Rose.square s 0) = m.walk edge (m.disks.endAt p k.val) t)
    (sides : ∀ j u v, u = 0 ∨ u = 1 ∨ v = 1 →
      m.faceAt (face j) (Rose.square u v) = m.faceAt (face j) (Rose.square 0 0)) :
    letI := m.src.internal
    ∀ (j : RelCWComplex.cell (univ : Set m.src.carrier) 2) (e : Fin m.edges),
      ¬ Disjoint (RelCWComplex.cellFrontier 2 j)
        (RelCWComplex.openCell (C := (univ : Set m.src.carrier)) 1 (edge e)) →
      m.disks.Uses e := by
  intro j e h
  obtain ⟨⟨i, k⟩, rfl⟩ := face.surjective j
  obtain ⟨x, ⟨w, hw, rfl⟩, ho⟩ := Set.not_disjoint_iff.mp h
  let z : Disk 2 := ⟨w, sphere_subset_closedBall hw⟩
  have hz : ‖z.val‖ = 1 := by rwa [mem_sphere, dist_zero_right] at hw
  have hit : ∃ s : I, m.faceAt (face ⟨i, k⟩) z = m.faceAt (face ⟨i, k⟩) (Rose.square s 0) := by
    rcases Rose.boundary_square z hz with h0|hs
    · exact ⟨Rose.U z, by rw [← h0, Rose.square_uv]⟩
    · exact ⟨0, by rw [← Rose.square_uv z]; exact sides _ _ _ hs⟩
  obtain ⟨s, hs⟩ := hit
  have ne : T.positions i ≠ [] := by
    obtain ⟨p, hp⟩ := m.W.nonempty i
    exact List.ne_nil_of_mem ((T.owner i p).mpr hp)
  have hn : 0 ≤ ((T.positions i).length : ℝ) := Nat.cast_nonneg _
  obtain ⟨p, u, v, t, word, time⟩ := Polygon.divide _ ne _ (mul_nonneg s.property.1 hn)
    (mul_le_of_le_one_left hn s.property.2)
  have own := (T.owner i p).mp (by simp [word])
  refine ⟨p, k.val, by rw [own]; exact k.isLt, edge.injective ?_⟩
  change m.faceAt (face ⟨i, k⟩) z ∈ RelCWComplex.openCell
    (C := (univ : Set m.src.carrier)) 1 (edge e) at ho
  rw [hs, bottom i k p u v word t s time] at ho
  exact closed_meets_open (X := m.src.carrier)
    (m.walk_mem_closedCell edge (m.disks.endAt p k.val) t) ho

end WhiteheadDirect.Model
