/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Through
public import LeanPool.OrdinaryChowla.StepDrop.Transport
public import LeanPool.OrdinaryChowla.StepDrop.Section
public import LeanPool.OrdinaryChowla.Progressions.Dynamics.ReconstructionBudget
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.PolynomialDensityBudget

/-! # Descent preserving the entire observable

We use rational reconstruction on the central quotient. For the induction
it is essential to know the pullback identity on every point of the
intermediate group, including the translates of polynomial samples. -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct

namespace Chowla.StepDrop

universe u v

theorem descent (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L : Type u} {M : Type v} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {d e t : ℕ} [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
    (D : RationalFilteredNilmanifold L t d) (Q : RationalFilteredNilmanifold M s e)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : Filtered D.filtration Q.filtration φ.toLinearMap),
    Function.Surjective φ → Q.lattice ≤ D.lattice.map (mapOfSteps φ) →
    ∀ (T : D.Niltest wt) (p : ℝ), 0 ≤ p → T.ComplexityLE p → Q.GeometryComplexityLE p →
    MatrixBound D Q φ.toLinearMap p →
    (∀ k ∈ (groupMap Q D.filtration φ).ker, ∀ x,
      T.observable (QuotientGroup.mk (k * x)) = T.observable (QuotientGroup.mk x)) →
    ∃ S : Q.Niltest wt,
      S.ComplexityLE ((p + C) ^ C) ∧
      traj Q S = push D.filtration Q.filtration φ hφ (traj D T) ∧
      ∀ x, S.observable (QuotientGroup.mk (groupMap Q D.filtration φ x)) =
        T.observable (QuotientGroup.mk x) := by
  obtain ⟨a, _, hcost⟩ := exists_rationalReconstructionLipschitzBound_exp s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + 1 + Polynomial.C a) ^ a + X) + 4)
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ d e t _ _ _ _ _ _ _ _ D Q φ hφ hsurj hcover T p hp hT hQ hm hk
  let H := ⌈Real.exp p⌉₊
  obtain ⟨f, hf, hLip, hn⟩ := exists_lipschitz_realification_reconstruction D.basis Q.basis φ
    hsurj D.lattice Q.lattice hcover D.grid Q.grid H D.grid_pos Q.grid_pos (one_le_ceil_exp p)
    D.outer_grid Q.outer_grid (fun i j => rationalHeightLE_ceil_exp (hm j i))
    (fun i j k => rationalHeightLE_ceil_exp (hQ.2.2.1 i j k)) T.observable hk
    T.lipBound T.normBound T.lipschitz T.norm_le
  let S : Q.Niltest wt := {
    orbit := (Q.filtration.realification.polynomialOrbitCoordinates wt).symm
      (push D.filtration Q.filtration φ hφ (traj D T))
    observable := f
    normBound := T.normBound
    lipBound := rationalReconstructionLipschitzBound s d e H T.lipBound T.normBound
    norm_le := hn
    lipschitz := by
      let : MetricSpace (Q.RealGroup ⧸ Q.lattice.map realificationHom) :=
        realificationQuotientMetricSpace Q.basis Q.lattice Q.grid Q.grid_pos Q.outer_grid
      exact hLip.weaken (by simp only [Fintype.card_fin]; exact le_rfl)
  }
  refine ⟨S, ?_, rfl, hf⟩
  let r := (p + 1 + a) ^ a
  have hr : 0 ≤ r := by dsimp [r];positivity
  have hbudget' : r + p + 4 ≤ (p + C) ^ C := by
    simpa [r, X, Polynomial.eval₂_pow] using hbudget p hp
  have hL : (T.lipBound : ℝ) ≤ Real.exp p := by
    linarith [T.observable_budget hT, T.normBound.coe_nonneg]
  have hB : (T.normBound : ℝ) ≤ Real.exp p := by
    linarith [T.observable_budget hT, T.lipBound.coe_nonneg]
  have hp1 : Real.exp p ≤ Real.exp (p + 1) := Real.exp_le_exp.mpr (by linarith)
  have hs : (S.lipBound : ℝ) ≤ Real.exp r := hcost d e H T.lipBound T.normBound (p + 1)
    (by linarith) (hT.1.1.trans (by linarith)) (hQ.1.trans (by linarith))
    (ceil_exp_le_exp_add_one hp) (hL.trans hp1) (hB.trans hp1)
  have hsr : (S.lipBound : ℝ) ≤ Real.exp (r + p) := hs.trans (Real.exp_le_exp.mpr (by linarith))
  have hbr : (S.normBound : ℝ) ≤ Real.exp (r + p) := hB.trans (Real.exp_le_exp.mpr (by linarith))
  refine ⟨hQ.mono Q (by linarith), (Real.log_le_iff_le_exp (by positivity)).mpr ?_⟩
  calc
    _ ≤ Real.exp (r + p) * 4 := by linarith [Real.one_le_exp (add_nonneg hr hp)]
    _ ≤ Real.exp (r + p) * Real.exp 4 := mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp 4]) (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hbudget'

end Chowla.StepDrop
