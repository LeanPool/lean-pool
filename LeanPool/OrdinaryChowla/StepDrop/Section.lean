/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Statement
public import LeanPool.OrdinaryChowla.Progressions.Estimates.QuotientInducedMark
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RealifiedReconstruction
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RationalPowerHeight
public import LeanPool.OrdinaryChowla.Progressions.Dynamics.RationalHeightBudget

/-! # Rational sections of top-layer quotients

Every linear splitting of a quotient by the last filtered layer is
automatically filtered. Consequently a single controlled rational
splitting lifts all the coefficients, in every degree. -/

@[expose] public section
noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.StepDrop

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t d e : ℕ} (D : RationalFilteredNilmanifold L s d)
  (E : RationalFilteredNilmanifold M t e)

/-- Height of a rectangular matrix between the two chosen rational bases. -/
def MatrixBound (A : L →ₗ[ℚ] M) (p : ℝ) : Prop :=
  ∀ i j, rationalLogHeight (E.basis.repr (A (D.basis i)) j) ≤ p

theorem MatrixBound.mono {A : L →ₗ[ℚ] M} {p r : ℝ}
    (h : MatrixBound D E A p) (hpr : p ≤ r) : MatrixBound D E A r :=
  fun i j => (h i j).trans hpr

theorem exists_section (A : L →ₗ[ℚ] M) (hA : Function.Surjective A)
    {p : ℝ} (hp : 0 ≤ p) (he : (e : ℝ) ≤ p) (h : MatrixBound D E A p) :
    ∃ B : M →ₗ[ℚ] L, Function.RightInverse B A ∧ MatrixBound E D B ((p + 3) ^ 5) := by
  obtain ⟨B, hB, hb⟩ := exists_bounded_linear_section D.basis E.basis A hA
    (one_le_ceil_exp p) (fun i j => rationalHeightLE_ceil_exp (h j i))
  refine ⟨B, hB, ?_⟩
  intro i j
  apply rationalLogHeight_le_of_height (hb j i)
  have he' : (Fintype.card (Fin e) : ℝ) ≤ p + 1 := by simp only [Fintype.card_fin]; linarith
  have hcost := rationalSolveHeight_le_budget _ _ (show 0 ≤ p + 1 by linarith) he'
    (ceil_exp_le_exp_add_one hp)
  rwa [show p + 1 + 2 = p + 3 by ring] at hcost

theorem MatrixBound.apply {A : L →ₗ[ℚ] M} {p : ℝ} (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p)
    (h : MatrixBound D E A p) (x : L)
    (hx : ∀ i, rationalLogHeight (D.basis.repr x i) ≤ p) :
    ∀ j, rationalLogHeight (E.basis.repr (A x) j) ≤ (p + 2) ^ 4 :=
  linearMap_coordinate_logHeight D.basis E.basis A hp (by simpa using hd) h x hx

variable (F : NilpotentLieFiltration L (s + 1))

/-- Canonical Lie algebra quotient by the highest filtration layer. -/
abbrev topProjection : L →ₗ⁅ℚ⁆ (L ⧸ F.layerIdeal (s + 1)) :=
  lieQuotientMap (F.layerIdeal (s + 1))

theorem topProjection_filtered : ∀ j, ∀ x ∈ F.layer j,
    topProjection F x ∈ F.quotientTop.layer j := fun _ x hx => ⟨x, hx, rfl⟩

theorem topSection_filtered (B : (L ⧸ F.layerIdeal (s + 1)) →ₗ[ℚ] L)
    (hB : Function.RightInverse B (topProjection F)) :
    ∀ j, ∀ y ∈ F.quotientTop.layer j, B y ∈ F.layer j := by
  intro j y hy
  by_cases hj : j ≤ s + 1
  · obtain ⟨x, hx, hxy⟩ := hy
    have hk : B y - x ∈ F.layer (s + 1) := by
      apply (lieQuotientMap_eq_zero (F.layerIdeal (s + 1)) _).mp
      change topProjection F (B y - x) = 0
      rw [map_sub, hB y]
      exact sub_eq_zero.mpr hxy.symm
    simpa only [sub_add_cancel] using (F.layer j).add_mem (F.antitone hj hk) hx
  · have hy' := F.quotientTop.antitone (le_of_not_ge hj) hy
    rw [F.quotientTop.terminal, Submodule.mem_bot] at hy'
    rw [hy', map_zero]
    exact Submodule.zero_mem _

theorem real_surjective (φ : L →ₗ⁅ℚ⁆ M) (B : M →ₗ[ℚ] L)
    (hB : Function.RightInverse B φ) : Function.Surjective (realificationLieHom φ) :=
  (linearMap_baseChange_rightInverse φ.toLinearMap B hB).surjective

end Chowla.StepDrop
