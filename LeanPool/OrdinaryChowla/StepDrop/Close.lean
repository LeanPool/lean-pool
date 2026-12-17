/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Small
public import LeanPool.OrdinaryChowla.StepDrop.Lift
public import LeanPool.OrdinaryChowla.StepDrop.Progression

/-! # Closing the subgroup criterion across one diagram -/

@[expose] public section
noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.StepDrop

/-- Complexity allowance for closing the reduction after lifting from the quotient. -/
def closeCost (C : ℕ) (p : ℝ) : ℝ :=
  let q := (p + 3) ^ 5
  ((q + 2) ^ 4 + 2) ^ 4 + (((q + 3) ^ 4 + 3) ^ 4 + C) ^ C

theorem close_budget (C : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ p : ℝ, 0 ≤ p → closeCost C p ≤ (p + A) ^ A := by
  let q : Polynomial ℕ := (Polynomial.X + 3) ^ 5
  obtain ⟨A, hA, h⟩ := exists_natPolynomial_eval_budget
    (((q + 2) ^ 4 + 2) ^ 4 + (((q + 3) ^ 4 + 3) ^ 4 + Polynomial.C C) ^ C)
  exact ⟨A, hA, fun p hp => by simpa [closeCost, q, Polynomial.eval₂_pow] using h p hp⟩

universe u

variable {L : Type u} {M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e f : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)
  (E : RationalFilteredNilmanifold M (s + 1) e)
  (Q : RationalFilteredNilmanifold (M ⧸ E.filtration.layerIdeal (s + 1)) s f)

theorem proj_filtered (hQ : Q.filtration = E.filtration.quotientTop) :
    Filtered E.filtration Q.filtration (topProjection E.filtration).toLinearMap := by
  rw [hQ]
  exact topProjection_filtered E.filtration

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s + 1)))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s + 1)))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s + 1)))]
  [T2Space (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s + 1)))]

theorem close_diagram {C : ℕ} (hc : ProductLaw.{u} (s + 1) C)
    (w : Fin d → ℕ) (hw : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    {p H : ℝ} (hp : 0 ≤ p) (hH : 0 < H)
    (hD : D.GeometryComplexityLE p) (hE : E.GeometryComplexityLE p)
    (hQ : Q.GeometryComplexityLE p) (hQF : Q.filtration = E.filtration.quotientTop)
    (φ : M →ₗ⁅ℚ⁆ L) (hφ : Filtered E.filtration D.filtration φ.toLinearMap)
    (hi : Function.Injective (realificationLieHom φ)) (hhi : MatrixBound E D φ.toLinearMap p)
    (hπ : MatrixBound E Q (topProjection E.filtration).toLinearMap p)
    (T : D.Niltest wt) (S : Q.Niltest wt)
    (a b : D.RealGroup) (hobs : ∀ x : E.RealGroup,
       S.observable (QuotientGroup.mk (groupMap Q E.filtration (topProjection E.filtration) x)) =
       T.observable (QuotientGroup.mk (a * groupMap D E.filtration φ x * b)))
    (y : PolyGroup E.filtration.realification)
    (hy : traj Q S = push E.filtration Q.filtration (topProjection E.filtration)
        (proj_filtered E Q hQF) y)
    (X Z : PolyGroup D.filtration.realification) (ho : Outer D H p X Z)
    (htraj : X * push E.filtration D.filtration φ hφ y * Z = traj D T)
    (hrec : Conclusion Q S H p) :
    Conclusion D T H (closeCost C p) := by
  let π := topProjection E.filtration
  obtain ⟨B, hB, hb⟩ := exists_section E Q π.toLinearMap (lieQuotientMap_surjective _) hp hQ.1 hπ
  have hbf : Filtered Q.filtration E.filtration B := by
    rw [hQF]
    exact topSection_filtered E.filtration B hB
  let r := (p + 3) ^ 5
  let u := (r + 3) ^ 4
  let v := (u + 3) ^ 4
  have hpr : p ≤ r := (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 3)).trans
    (le_self_pow₀ (by linarith) (by decide))
  have hr := hp.trans hpr
  have hru : r ≤ u := (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 3)).trans
    (le_self_pow₀ (by linarith) (by decide))
  have hpu := hpr.trans hru
  have hu := hp.trans hpu
  have huv : u ≤ v := (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 3)).trans
    (le_self_pow₀ (by linarith) (by decide))
  have hpv := hpu.trans huv
  have hv := hp.trans hpv
  obtain ⟨K, hK, hz, hg⟩ := hrec
  refine ⟨through φ π K, ?_, ?_, ?_⟩
  · have hsmall := Small.through D E Q hr (hE.1.trans hpr) (hQ.1.trans hpr)
      φ π B (hhi.mono E D hpr) hb hB (fun j => (E.layerBasis (Fin.last s).castSucc j : M))
      (top_span E) (fun i j => (hE.2.2.2 (Fin.last s).castSucc i j).trans hpr) K (hK.mono Q hpr)
    exact hsmall.mono D (le_add_of_nonneg_right (show 0 ≤ (v + C) ^ C by positivity))
  · exact avoids_through D E.filtration Q φ π hi (real_surjective π B hB) T S a b hobs K hz
  · rw [hy] at hg
    have hpre := split_preimage E Q π (proj_filtered E Q hQF) B hbf hB hr hH
      (hE.1.trans hpr) (hQ.1.trans hpr) hb y K (hg.mono Q hH hpr)
    have him := split_image E D φ hφ hu hH (hE.1.trans hpu) (hD.1.trans hpu)
      (hhi.mono E D hpu) _ _ hpre
    have hclose := split_outer D hc w hw hv hH (hD.mono D hpv) (ho.mono D hH hpv) him
    rw [htraj] at hclose
    exact hclose.mono D hH (le_add_of_nonneg_left (show 0 ≤ ((r + 2) ^ 4 + 2) ^ 4 by positivity))

end Chowla.StepDrop
