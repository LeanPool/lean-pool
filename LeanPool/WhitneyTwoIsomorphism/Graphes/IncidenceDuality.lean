/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.IncidenceSpaces
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Incidence duality

The cycle and cut spaces are defined in IncidenceSpaces. Over the reals
orthogonality gives a direct sum. Integral orthogonality of two incidences
is a separate, coefficient-independent condition; duality adds connectivity
and complementary ranks (expressed as a vertex-edge cardinal identity).
No plane embedding is assumed. -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V U E : Type*}

/-- The dimensions of the two incidence spaces sum to the edge cardinal. -/
theorem Network.finrank_cycleSpace_add_cutSpace [Fintype V] [Fintype E]
    (G : Network V E) (K : Type*) [Field K] :
    Module.finrank K (G.cycleSpace K) + Module.finrank K (G.cutSpace K) =
      Fintype.card E := by
  have h := LinearMap.finrank_range_add_finrank_ker (G.incidence K).mulVecLin
  rw [Matrix.finrank_range_mulVecLin] at h
  change (G.incidence K).rank + Module.finrank K (G.cycleSpace K) =
    Module.finrank K (E → K) at h
  rw [Module.finrank_pi] at h
  rw [Network.cutSpace, Matrix.finrank_range_mulVecLin]
  rw [Matrix.rank_transpose, add_comm]
  exact h

/-- Cut vectors are orthogonal to cycle vectors for the real dot product. -/
theorem Network.cutSpace_orthogonal_cycleSpace [Fintype V] [Fintype E]
    (G : Network V E) (x y : E → ℝ)
    (hx : x ∈ G.cutSpace ℝ) (hy : y ∈ G.cycleSpace ℝ) :
    (∑ e : E, x e * y e) = 0 := by
  obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hx
  change (G.incidence ℝ)ᵀ *ᵥ u = x at hu
  rw [G.transpose_incidence_current] at hu
  rw [← hu]
  exact G.current_orthogonal_of_flow_divergence_zero u y (LinearMap.mem_ker.mp hy)

/-- The real cycle and cut spaces intersect trivially. -/
theorem Network.cycleSpace_disjoint_cutSpace [Fintype V] [Fintype E]
    (G : Network V E) : Disjoint (G.cycleSpace ℝ) (G.cutSpace ℝ) := by
  rw [disjoint_iff]
  apply le_antisymm _ bot_le
  intro j hj
  change j ∈ G.cycleSpace ℝ ∧ j ∈ G.cutSpace ℝ at hj
  have hs := G.cutSpace_orthogonal_cycleSpace j j hj.2 hj.1
  apply (Submodule.mem_bot ℝ).mpr
  funext e
  exact (Finset.sum_mul_self_eq_zero_iff Finset.univ j).mp hs e (Finset.mem_univ e)

/-- Over the reals the cycle and cut spaces are complementary. -/
theorem Network.cycleSpace_isCompl_cutSpace [Fintype V] [Fintype E]
    (G : Network V E) : IsCompl (G.cycleSpace ℝ) (G.cutSpace ℝ) := by
  refine (Submodule.isCompl_iff_disjoint _ _ ?_).mpr G.cycleSpace_disjoint_cutSpace
  rw [Module.finrank_pi, G.finrank_cycleSpace_add_cutSpace]

/-- Orthogonality of two signed incidences with the same edge indices. -/
def Network.IncidenceOrthogonal [Fintype E] (G : Network V E) (D : Network U E) : Prop :=
  G.incidence ℤ * (D.incidence ℤ)ᵀ = 0

/-- Integral incidence orthogonality is symmetric. -/
theorem Network.IncidenceOrthogonal.symm [Fintype E]
    {G : Network V E} {D : Network U E} (h : G.IncidenceOrthogonal D) :
    D.IncidenceOrthogonal G := by
  change G.incidence ℤ * (D.incidence ℤ)ᵀ = 0 at h
  change D.incidence ℤ * (G.incidence ℤ)ᵀ = 0
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
    congrArg (fun M : Matrix V U ℤ => Mᵀ) h

/-- Integral orthogonality persists under any commutative-ring base change. -/
theorem Network.IncidenceOrthogonal.mul_eq_zero [Fintype E]
    {G : Network V E} {D : Network U E} (h : G.IncidenceOrthogonal D)
    (R : Type*) [CommRing R] : G.incidence R * (D.incidence R)ᵀ = 0 := by
  ext v u
  have hz : (G.incidence ℤ * (D.incidence ℤ)ᵀ) v u = 0 := by
    change G.incidence ℤ * (D.incidence ℤ)ᵀ = 0 at h
    rw [h, Matrix.zero_apply]
  have hf := congrArg (Int.castRingHom R) hz
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_mul,
    G.incidence_map, D.incidence_map, map_zero, Matrix.zero_apply] using hf

/-- Incidence orthogonality implies inclusion of the other cut space. -/
theorem Network.IncidenceOrthogonal.cutSpace_le_cycleSpace
    [Fintype U] [Fintype E]
    {G : Network V E} {D : Network U E} (h : G.IncidenceOrthogonal D)
    (K : Type*) [Field K] : D.cutSpace K ≤ G.cycleSpace K := by
  intro j hj
  obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hj
  change (D.incidence K)ᵀ *ᵥ u = j at hu
  apply LinearMap.mem_ker.mpr
  change G.incidence K *ᵥ j = 0
  rw [← hu, Matrix.mulVec_mulVec, h.mul_eq_zero K, Matrix.zero_mulVec]

/-- Connected, integrally orthogonal networks with complementary dimensions.
    Edge indices are shared; loops and parallel edges are not excluded. -/
def Network.IsIncidenceDual [Fintype V] [Fintype U] [Fintype E]
    (G : Network V E) (D : Network U E) : Prop :=
  G.IncidenceOrthogonal D ∧ G.connectivityGraph.Connected ∧
    D.connectivityGraph.Connected ∧ Fintype.card V + Fintype.card U = Fintype.card E + 2

/-- Incidence duality is symmetric. -/
theorem Network.IsIncidenceDual.symm [Fintype V] [Fintype U] [Fintype E]
    {G : Network V E} {D : Network U E} (h : G.IsIncidenceDual D) :
    D.IsIncidenceDual G := by
  exact ⟨h.1.symm, h.2.2.1, h.2.1, by rw [add_comm (Fintype.card U)]; exact h.2.2.2⟩

/-- For connected networks the cardinal condition is precisely complementary ranks. -/
theorem Network.incidence_rank_sum_iff [Fintype V] [Fintype U] [Fintype E]
    (G : Network V E) (D : Network U E) (K : Type*) [Field K]
    (hG : G.connectivityGraph.Connected) (hD : D.connectivityGraph.Connected) :
    (G.incidence K).rank + (D.incidence K).rank = Fintype.card E ↔
      Fintype.card V + Fintype.card U = Fintype.card E + 2 := by
  have hg := G.finrank_cutSpace_add_components K
  have hd := D.finrank_cutSpace_add_components K
  have hcg : Nat.card G.connectivityGraph.ConnectedComponent = 1 :=
    Nat.card_eq_one_iff_unique.mpr
      ⟨hG.preconnected.subsingleton_connectedComponent,
        Nonempty.map G.connectivityGraph.connectedComponentMk hG.nonempty⟩
  have hcd : Nat.card D.connectivityGraph.ConnectedComponent = 1 :=
    Nat.card_eq_one_iff_unique.mpr
      ⟨hD.preconnected.subsingleton_connectedComponent,
        Nonempty.map D.connectivityGraph.connectedComponentMk hD.nonempty⟩
  rw [hcg] at hg
  rw [hcd] at hd
  rw [Network.cutSpace, Matrix.finrank_range_mulVecLin] at hg hd
  rw [Matrix.rank_transpose] at hg hd
  omega

/-- Dual incidences have complementary ranks over every field. -/
theorem Network.IsIncidenceDual.rank_sum [Fintype V] [Fintype U] [Fintype E]
    {G : Network V E} {D : Network U E} (h : G.IsIncidenceDual D)
    (K : Type*) [Field K] : (G.incidence K).rank + (D.incidence K).rank = Fintype.card E :=
  (G.incidence_rank_sum_iff D K h.2.1 h.2.2.1).mpr h.2.2.2

/-- The cut space of a dual is exactly the cycle space of the original. -/
theorem Network.IsIncidenceDual.cutSpace_eq_cycleSpace
    [Fintype V] [Fintype U] [Fintype E]
    {G : Network V E} {D : Network U E} (h : G.IsIncidenceDual D)
    (K : Type*) [Field K] : D.cutSpace K = G.cycleSpace K := by
  apply Submodule.eq_of_le_of_finrank_eq (h.1.cutSpace_le_cycleSpace K)
  have hs := G.finrank_cycleSpace_add_cutSpace K
  have hr := h.rank_sum K
  rw [Network.cutSpace, Matrix.finrank_range_mulVecLin] at hs
  rw [Matrix.rank_transpose] at hs
  rw [Network.cutSpace, Matrix.finrank_range_mulVecLin]
  rw [Matrix.rank_transpose]
  omega

/-- The two equalities of incidence spaces are mutual. -/
theorem Network.IsIncidenceDual.cycleSpace_eq_cutSpace
    [Fintype V] [Fintype U] [Fintype E]
    {G : Network V E} {D : Network U E} (h : G.IsIncidenceDual D)
    (K : Type*) [Field K] : D.cycleSpace K = G.cutSpace K :=
  (h.symm.cutSpace_eq_cycleSpace K).symm

end Theorie.Reseaux
