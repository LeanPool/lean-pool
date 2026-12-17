/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Horizontal.Metric

/-! # Testing an orbit on the fixed kernel quotient -/

@[expose] public noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open OAI.Erdos3.RationalFilteredNilmanifold Module Real
open scoped TensorProduct NNReal
namespace Chowla.Horizontal

variable {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
  [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s t d e a : ℕ} {p : ℝ}
  {D : RationalFilteredNilmanifold L s d} {E : RationalFilteredNilmanifold K t e}

/-- Complexity bound for pulling back the observable to the kernel. -/
def obsCost (a : ℕ) (p : ℝ) :=
  p + (8 * (p + 1) + a) ^ a + (8 * (p + 1) + 2) ^ 2 + kernelCost p

theorem obs_bounds {x y A B : ℝ} (hp : 0 ≤ p) (hy : 0 ≤ y)
    (hb : 0 ≤ B) (hx : 2 + x + y ≤ exp p)
    (hx' : 0 ≤ 2 + x) (hA : A ≤ exp ((8 * (p + 1) + a) ^ a))
    (hB : B ≤ exp ((8 * (p + 1) + 2) ^ 2)) :
    2 + x + y * (A * B) ≤ exp (obsCost a p) := by
  let q := (8 * (p + 1) + a) ^ a
  let r := (8 * (p + 1) + 2) ^ 2
  have hq : 1 ≤ exp q := Real.one_le_exp (by unfold q; positivity)
  have hr : 1 ≤ exp r := Real.one_le_exp (by unfold r; positivity)
  calc
    _ ≤ (2 + x) * (exp q * exp r) + y * (exp q * exp r) := by
      apply add_le_add (le_mul_of_one_le_right hx' (one_le_mul_of_one_le_of_one_le hq hr))
      exact mul_le_mul_of_nonneg_left (mul_le_mul hA hB hb (exp_pos _).le) hy
    _ = (2 + x + y) * (exp q * exp r) := by ring
    _ ≤ exp p * (exp q * exp r) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ ≤ _ := by
      rw [← exp_add, ← exp_add, exp_le_exp]
      have ht : 0 ≤ kernelCost p := by unfold kernelCost; positivity
      change p + (q + r) ≤ p + q + r + kernelCost p
      linarith

theorem pull_test (ι : K →ₗ⁅ℚ⁆ L) (hp : 0 ≤ p)
    (hφ : E.lattice ≤ D.lattice.comap (mapOfSteps ι))
    (hE : E.GeometryComplexityLE (kernelCost p)) (he : e ≤ d)
    (hb : ∀ i j, rationalLogHeight (D.basis.repr (ι (E.basis i)) j) ≤ 4 * (p + 1) + 1)
    (hL : PullBound D p a) (T : D.Niltest wt) (hT : T.ComplexityLE p)
    (g : D.RealGroup)
    (hg : ∀ i, |(D.basis.baseChange ℝ).repr g.coord i| ≤ exp (6 * (p + 1)))
    (v : E.filtration.realification.PolynomialOrbit wt) :
    ∃ S : E.Niltest wt, S.ComplexityLE (obsCost a p) ∧ S.normBound = T.normBound ∧
      ∀ n : ℕ, S.eval (fun _ => n) = T.observable
        (QuotientGroup.mk (g * realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
          (hM := D.filtration.lowerCentralSeries_eq_bot) ι (atN v n))) := by
  let := E.metricSpace
  let := D.metricSpace
  obtain ⟨A, hA, hleft⟩ := hL g hg
  have hd : (Fintype.card (Fin d) : ℝ) ≤ 8 * (p + 1) := by
    rw [Fintype.card_fin]
    linarith [hT.1.1]
  have he' : (Fintype.card (Fin e) : ℝ) ≤ 8 * (p + 1) := by
    rw [Fintype.card_fin] at hd ⊢
    exact (Nat.cast_le.mpr he).trans hd
  have hH := (ceil_exp_le_exp_add_one
    (show 0 ≤ 4 * (p + 1) + 1 by positivity)).trans (exp_le_exp.mpr
    (show 4 * (p + 1) + 1 + 1 ≤ 8 * (p + 1) by linarith))
  obtain ⟨B, _, hB, hmap⟩ := exists_realificationMap_quotient_lipschitz_exp_bound
    E.basis D.basis ι E.lattice D.lattice hφ E.grid D.grid E.grid_pos D.grid_pos
    E.outer_grid D.outer_grid _ (by positivity : 0 ≤ 8 * (p + 1)) he' hd hH
    (fun k i => rationalHeightLE_ceil_exp (hb i k))
  let φ := realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot) ι
  let f := cosetMap E.realLattice D.realLattice φ
    (realificationMap_subgroup ι E.lattice D.lattice hφ)
  let S : E.Niltest wt := {
    orbit := v
    observable := fun x => T.observable (g • f x)
    normBound := T.normBound
    lipBound := T.lipBound * (A * B)
    norm_le := fun _ => T.norm_le _
    lipschitz := T.lipschitz.comp (hleft.comp hmap) }
  refine ⟨S, ⟨hE.mono E ?_, ?_⟩, rfl, fun _ => rfl⟩
  · unfold obsCost
    exact le_add_of_nonneg_left (by positivity)
  · apply (Real.log_le_iff_le_exp (by positivity)).mpr
    change 2 + (T.normBound : ℝ) + ((T.lipBound * (A * B) : ℝ≥0) : ℝ) ≤ _
    rw [NNReal.coe_mul, NNReal.coe_mul]
    exact obs_bounds hp T.lipBound.coe_nonneg B.coe_nonneg
      (Niltest.observable_budget hT) (by positivity) hA hB

end Chowla.Horizontal
