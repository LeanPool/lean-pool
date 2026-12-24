/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.OrbitNet.Orbit
public import LeanPool.OrdinaryChowla.OrbitReduction.Net
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RealifiedMultidegree
public import LeanPool.OrdinaryChowla.Progressions.Geometry.CoordinateSupNorm
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.BCHNonlinearRemainder
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.BCHSmoothPartitionBudget
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.NiltestBasepointNormalization

/-! # Entropy of the univariate orbits on a fixed rational nilmanifold -/

@[expose] public section
noncomputable section

/-! ## Polynomial sensitivity on a rational BCH quotient

Right translation reduces the distance estimate to the group identity.
The degree of the bound in the size of the coordinate box is fixed, so
it contributes linearly to the logarithm of the number of labels.
-/

section

open OAI.Erdos3 Finset
open scoped TensorProduct

namespace Chowla.OrbitNet

variable {L ι : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

omit [Fintype ι] in
private lemma finite_height [Finite ι] (c : ι → ι → ι → ℚ) :
    ∃ H : ℕ, ∀ i j k, RationalHeightLE (c i j k) H := by
  let _ := Fintype.ofFinite ι
  let h (a : ι × ι × ι) := max (c a.1 a.2.1 a.2.2).num.natAbs (c a.1 a.2.1 a.2.2).den
  refine ⟨univ.sup h, ?_⟩
  intro i j k
  exact max_le_iff.mp (le_sup (f := h) (mem_univ (i, j, k)))

variable (G : NilpotentLieFiltration L s) (Γ : Subgroup G.realification.Group)
  (e : Module.Basis ι ℚ L)

/-- Euclidean norm of the coordinates of the relative group element `a * b⁻¹`. -/
def relativeSize (a b : G.realification.Group) : ℝ :=
  coordinateL2Norm ((e.baseChange ℝ).equivFun (a * b⁻¹).coord)

private theorem size_control :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : G.realification.Group, ∀ B ε : ℝ, 1 ≤ B → 0 < ε →
      (∀ i, |(e.baseChange ℝ).repr a.coord i| ≤ B) →
      (∀ i, |(e.baseChange ℝ).repr b.coord i| ≤ B) →
      (∀ i, |(e.baseChange ℝ).repr a.coord i - (e.baseChange ℝ).repr b.coord i| ≤ ε) →
      relativeSize G e a b ≤ C * B ^ (s * (2 * Fintype.card ι + 1)) * ε := by
  obtain ⟨H, hH⟩ := finite_height (lieStructureConstants e)
  let d := Fintype.card ι
  refine ⟨(d + 1 : ℝ) * bchBoxCoordinateBound s d H 1,
    mul_nonneg (by positivity) (bchBoxCoordinateBound_nonneg _ _ _ zero_le_one), ?_⟩
  intro a b B ε hB hε ha hb hab
  have hcoord := lieBCH_sub_coordinates_bound (e.baseChange ℝ) (lieStructureConstants e)
    (fun i j k => (realLieBasis_structure e i j k).symm) hH
    G.realification.lowerCentralSeries_eq_bot a.coord b.coord hB hε.le ha hb hab
  refine (coordinateL2Norm_le_card_bound ((e.baseChange ℝ).equivFun (a * b⁻¹).coord)
    (mul_nonneg (bchBoxCoordinateBound_nonneg s d H (zero_le_one.trans hB)) hε.le)
    hcoord).trans_eq ?_
  simp only [bchBoxCoordinateBound, one_pow, mul_one, mul_assoc, d]

/-- The only metric input is the bound at the identity for the
right-translated difference of two points. -/
theorem coordinate_labels (F : G.realification.Group ⧸ Γ → ℂ)
    (hr : Reduction G.realification Γ (e.baseChange ℝ))
    {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ a b : G.realification.Group,
      ‖F (QuotientGroup.mk a) - F (QuotientGroup.mk b)‖ ≤ K * relativeSize G e a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1 / η)) ∧
        ∃ code : Orbit G.realification → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h →
            ‖F (point G.realification Γ x t) - F (point G.realification Γ y t)‖ ≤ η := by
  obtain ⟨C, hC, hbound⟩ := size_control G e
  refine chart_labels G.realification Γ (e.baseChange ℝ) F hr
    (mul_nonneg hK hC) (s * (2 * Fintype.card ι + 1)) ?_
  intro x y B ε hB hε hx hy hxy
  refine (hF ⟨x⟩ ⟨y⟩).trans ?_
  rw [mul_assoc K C, mul_assoc K]
  exact mul_le_mul_of_nonneg_left (hbound _ _ _ _ hB hε hx hy hxy) hK

end Chowla.OrbitNet

end

/-! ## Entropy for a fixed rational polynomial-orbit family

A single inner lattice grid is enough to bound the coefficients.
The dimensions, basis, and observable remain fixed.
-/

section

open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.OrbitNet

variable {L ι : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s l : ℕ}
  (G : NilpotentLieFiltration L s) (e : Module.Basis ι ℚ L) (Λ : Subgroup G.Group)

local notation "Γ" => Λ.map NilpotentLieBCHGroup.realificationHom

/-- A logarithmic bound in the word length and reciprocal accuracy, for
the right-translation estimate on a fixed quotient. -/
theorem grid_labels (hl : 0 < l)
    (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Λ)
    (F : G.realification.Group ⧸ Γ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ a b : G.realification.Group,
      ‖F (QuotientGroup.mk a) - F (QuotientGroup.mk b)‖ ≤ K * relativeSize G e a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1 / η)) ∧
        ∃ code : Orbit G.realification → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h →
            ‖F (point G.realification Γ x t) - F (point G.realification Γ y t)‖ ≤ η :=
  coordinate_labels G Γ e F (OrbitReduction.reduction G e Λ hl hin) hK hF

end Chowla.OrbitNet

end

/-! ## Passing from the quotient metric to the polynomial coordinates -/

section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal

namespace Chowla.OrbitNet

variable {L ι : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s l : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (G : NilpotentLieFiltration L s) (e : Module.Basis ι ℚ L)

theorem translated_bound (Γ : Subgroup G.realification.Group)
    (hΓ : IsClosed (Γ : Set G.realification.Group)) (F : G.realification.Group ⧸ Γ → ℂ)
    {K : ℝ≥0} (hF : letI := quotientMetricSpace (e.baseChange ℝ) Γ hΓ; LipschitzWith K F)
    (a b : G.realification.Group) :
    ‖F (QuotientGroup.mk a) - F (QuotientGroup.mk b)‖ ≤ (K : ℝ) * relativeSize G e a b := by
  let := rightMetricSpace (hnil := G.realification.lowerCentralSeries_eq_bot) (e.baseChange ℝ)
  let := quotientMetricSpace (e.baseChange ℝ) Γ hΓ
  have hmk := quotientMetricSpace_lipschitz_mk (e.baseChange ℝ) Γ hΓ
  have hl : LipschitzWith K (fun x : G.realification.Group => F (QuotientGroup.mk x)) := by
    simpa only [mul_one, Function.comp_def] using hF.comp hmk
  rw [← dist_eq_norm]
  exact (hl.dist_le_mul a b).trans (mul_le_mul_of_nonneg_left
    (dist_le_coordinateL2Norm_mul_inv (e.baseChange ℝ) a b) K.coe_nonneg)

variable (Λ : Subgroup G.Group)
local notation "Γ" => Λ.map NilpotentLieBCHGroup.realificationHom

theorem metric_labels (hl : 0 < l)
    (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Λ)
    (hout : bchSubgroupCoordinates e Λ ⊆ denominatorGrid l)
    (F : G.realification.Group ⧸ Γ → ℂ) {K : ℝ≥0}
    (hF : letI := realificationQuotientMetricSpace e Λ l hl hout; LipschitzWith K F) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1 / η)) ∧
        ∃ code : Orbit G.realification → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h →
            ‖F (point G.realification Γ x t) - F (point G.realification Γ y t)‖ ≤ η :=
  grid_labels G e Λ hl hin F K.coe_nonneg
    (translated_bound G e Γ (realification_subgroup_closed_discrete e Λ l hl hout).1 F hF)

end Chowla.OrbitNet

end

open OAI.Erdos3
open scoped TensorProduct NNReal

namespace Chowla.OrbitNet

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

/-- One Lipschitz observable on the fixed space gives a family over all
polynomial orbits, with a logarithmic bound on the number of bits needed
to specify any initial segment up to uniform error η. -/
theorem orbit_labels (D : RationalFilteredNilmanifold L s d)
    (F : D.Space → ℂ) {K : ℝ≥0} (hF : letI := D.metricSpace; LipschitzWith K F) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1 / η)) ∧
        ∃ code : Orbit D.filtration.realification → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h →
            ‖F (point D.filtration.realification D.realLattice x t) -
              F (point D.filtration.realification D.realLattice y t)‖ ≤ η :=
  metric_labels D.filtration D.basis D.lattice D.grid_pos D.inner_grid D.outer_grid F hF

end Chowla.OrbitNet
