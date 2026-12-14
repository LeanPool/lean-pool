/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Cover
public import Mathlib.Data.Set.Card
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.CoverAPI

/-! Infimum properties of feasible crossing covers and the bound from covering the starts. -/

public section

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

/-- Greatest-lower-bound property of `fracCoverMass` on a feasible family (D-28.2: without
feasibility `fracCoverMass` is the conventional `sInf ∅ = 0`). -/
theorem le_fracCoverMass (V : Finset (Vertex 1)) (fam : Set (Finset (Vertex 1)))
    (hfeas : ∃ A : Vertex 1 → ℝ, IsFracVertexCover V fam A) {m : ℝ}
    (hm : ∀ A : Vertex 1 → ℝ, IsFracVertexCover V fam A → m ≤ ∑ x ∈ V, A x) :
    m ≤ fracCoverMass V fam := by
  obtain ⟨A, hA⟩ := hfeas
  exact le_csInf ⟨_, A, hA, rfl⟩ (by rintro _ ⟨B, hB, rfl⟩; exact hm B hB)

/-- Near-optimal covers of a feasible family. -/
theorem exists_isFracVertexCover_sum_lt_of_fracCoverMass_lt (V : Finset (Vertex 1))
    (fam : Set (Finset (Vertex 1))) (hfeas : ∃ A : Vertex 1 → ℝ, IsFracVertexCover V fam A)
    {m : ℝ} (hm : fracCoverMass V fam < m) :
    ∃ A : Vertex 1 → ℝ, IsFracVertexCover V fam A ∧ ∑ x ∈ V, A x < m := by
  obtain ⟨A, hA⟩ := hfeas
  obtain ⟨_, ⟨B, hB, rfl⟩, hBlt⟩ := exists_lt_of_csInf_lt (s := {r : ℝ |
    ∃ B : Vertex 1 → ℝ, IsFracVertexCover V fam B ∧ r = ∑ x ∈ V, B x}) ⟨_, A, hA, rfl⟩ hm
  exact ⟨B, hB, hBlt⟩

/-- Feasibility of the crossing family: the unit cover on `V`. -/
theorem exists_isFracVertexCover_crossingSupports (ℓ : Vertex 1 → ℝ) (ω : Config 1) (a : ℤ)
    (s : ℕ) (I : Set ℤ) (V : Finset (Vertex 1)) (L : ℝ) :
    ∃ A : Vertex 1 → ℝ, IsFracVertexCover V (crossingSupports ℓ ω a s I V L) A :=
  ⟨_, isFracVertexCover_indicator V _ (crossingSupports_subset ℓ ω a s I V L)⟩

/-- Near-optimal covers of the crossing family (no feasibility hypothesis needed). -/
theorem exists_isFracVertexCover_crossingSupports_sum_lt (ℓ : Vertex 1 → ℝ) (ω : Config 1)
    (a : ℤ) (s : ℕ) (I : Set ℤ) (V : Finset (Vertex 1)) (L : ℝ) {m : ℝ}
    (hm : fracCoverMass V (crossingSupports ℓ ω a s I V L) < m) :
    ∃ A : Vertex 1 → ℝ, IsFracVertexCover V (crossingSupports ℓ ω a s I V L) A ∧
      ∑ x ∈ V, A x < m :=
  exists_isFracVertexCover_sum_lt_of_fracCoverMass_lt V _
    (exists_isFracVertexCover_crossingSupports ℓ ω a s I V L) hm

/-- The crossing family costs at most the number of allowed starts in `V` (pl:2701). -/
theorem fracCoverMass_crossingSupports_le_card (ℓ : Vertex 1 → ℝ) (ω : Config 1) (a : ℤ)
    (s : ℕ) (I : Set ℤ) (V : Finset (Vertex 1)) (L : ℝ) :
    fracCoverMass V (crossingSupports ℓ ω a s I V L) ≤
      (({x : Vertex 1 | x ∈ V ∧ x.1 = a ∧ x.2 0 ∈ I}.ncard : ℕ) : ℝ) := by
  classical
  let S := V.filter (fun x => x.1 = a ∧ x.2 0 ∈ I)
  have hS : (S : Set (Vertex 1)) = {x | x ∈ V ∧ x.1 = a ∧ x.2 0 ∈ I} := by
    ext x
    simp [S]
  rw [← hS, Set.ncard_coe_finset]
  let A := (S : Set (Vertex 1)).indicator (1 : Vertex 1 → ℝ)
  have hA₀ (x : Vertex 1) : 0 ≤ A x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hA : IsFracVertexCover V (crossingSupports ℓ ω a s I V L) A := by
    refine ⟨hA₀, fun x hx => Set.indicator_of_notMem (fun hxS => hx (Finset.filter_subset _ _ hxS))
    _, ?_⟩
    rintro U ⟨x, y, π, _, _, hx, hxI, _, hsub, _, rfl⟩
    have hmem : x ∈ π.support.toFinset := List.mem_toFinset.mpr π.start_mem_support
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hsub hmem, hx, hxI⟩
    have hval : A x = 1 := Set.indicator_of_mem hxS _
    rw [← hval]
    exact Finset.single_le_sum (fun y _ => hA₀ y) hmem
  calc
    _ ≤ ∑ x ∈ V, A x := fracCoverMass_le V _ hA
    _ = S.card := by
      simp only [A, Set.indicator, Finset.mem_coe, Pi.one_apply, ← Finset.sum_filter]
      have hfilter : V.filter (fun x => x ∈ S) = S :=
        Finset.ext fun x => by
          rw [Finset.mem_filter]
          exact ⟨And.right, fun hx => ⟨Finset.filter_subset _ _ hx, hx⟩⟩
      rw [hfilter]
      simp

end FPPCurvature
