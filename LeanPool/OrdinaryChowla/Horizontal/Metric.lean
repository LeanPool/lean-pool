/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Horizontal.Factor
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.BCHUniformQuotientCharts
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.BCHSmoothPartitionBudget

/-! # Metric control on the horizontal line and the kernel quotient -/

@[expose] public noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open OAI.Erdos3.RationalFilteredNilmanifold Module Real
open scoped TensorProduct NNReal
namespace Chowla.Horizontal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d} {U : L} {p : ℝ}

theorem line_sub (F : NilpotentLieFiltration L s) (U : L) (x y : ℝ) :
    line F U x * (line F U y)⁻¹ = line F U (x - y) := by
  apply NilpotentLieBCHGroup.ext
  rw [coord_mul, coord_inv, line_coord, line_coord, line_coord,
    lieBCH_eq_add_of_lie_eq_zero F.realification.lowerCentralSeries_eq_bot]
  · rw [sub_smul, sub_eq_add_neg]
  · rw [lie_neg, smul_lie, lie_smul, lie_self, smul_zero, smul_zero, neg_zero]

theorem line_bound (hp : 0 ≤ p)
    (hu : ∀ i, RationalHeightLE (D.basis.repr U i) ⌈exp p⌉₊)
    (x : ℝ) (i : Fin d) :
    |(D.basis.baseChange ℝ).repr (line D.filtration U x).coord i| ≤ |x| * exp (p + 1) := by
  have h := (hu i).abs_real_le.trans (ceil_exp_le_exp_add_one hp)
  rw [line_coord, map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa [Basis.baseChange_repr_tmul, Rat.smul_def] using h

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem line_dist (hp : 0 ≤ p)
    (hu : ∀ i, RationalHeightLE (D.basis.repr U i) ⌈exp p⌉₊)
    (x y : ℝ) :
    letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
    dist (line D.filtration U x) (line D.filtration U y) ≤
      (d + 1)* (|x - y| * exp (p + 1)) := by
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
  apply (dist_le_coordinateL2Norm_mul_inv (D.basis.baseChange ℝ) _ _).trans
  rw [line_sub]
  simpa only [Fintype.card_fin] using
    (coordinateL2Norm_le_card_bound
      (basisHomeomorph (D.basis.baseChange ℝ) (line D.filtration U (x - y)))
      (by positivity : 0 ≤ |x - y| * exp (p + 1)) (line_bound hp hu (x - y)))

theorem line_observable {T : D.Niltest wt} (hp : 0 ≤ p) (hT : T.ComplexityLE p)
    (hu : ∀ i, RationalHeightLE (D.basis.repr U i) ⌈exp p⌉₊)
    (x y : ℝ) (g : D.RealGroup) :
    ‖T.observable (QuotientGroup.mk (line D.filtration U x * g)) -
      T.observable (QuotientGroup.mk (line D.filtration U y * g))‖ ≤
      exp (3 * (p + 1)) * |x - y| := by
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
  let := D.metricSpace
  let z : D.Space := QuotientGroup.mk g
  have h₁ := (quotientMetricSpace_lipschitz_orbit (D.basis.baseChange ℝ)
    D.realLattice D.realLattice_closed_discrete.1 z).dist_le_mul
      (line D.filtration U x) (line D.filtration U y)
  rw [NNReal.coe_one, one_mul] at h₁
  have h₂ := T.lipschitz.dist_le_mul (line D.filtration U x • z) (line D.filtration U y • z)
  rw [dist_eq_norm] at h₂
  have hl : (T.lipBound : ℝ) ≤ exp (p + 1) := by
    have ht := Niltest.observable_budget hT
    exact (by linarith [T.normBound.coe_nonneg] : (T.lipBound : ℝ) ≤ exp p).trans
      (exp_le_exp.mpr (by linarith))
  have hd : (d : ℝ) + 1 ≤ exp (p + 1) := by linarith [hT.1.1, Real.add_one_le_exp (p + 1)]
  refine h₂.trans ((mul_le_mul hl (h₁.trans (line_dist hp hu x y)) dist_nonneg
    (exp_pos _).le).trans ?_)
  calc
    _ ≤ exp (p + 1) * (exp (p + 1) * (|x - y| * exp (p + 1))) := by gcongr
    _ = _ := by rw [show 3 * (p + 1) = (p + 1) + (p + 1) +
      (p + 1) by ring]; simp only [exp_add]; ring

/-- Left translations of bounded coordinate size have uniformly controlled Lipschitz constants. -/
def PullBound (D : RationalFilteredNilmanifold L s d) (p : ℝ) (a : ℕ) : Prop :=
  ∀ g : D.RealGroup,
    (∀ i, |(D.basis.baseChange ℝ).repr g.coord i| ≤ exp (6 * (p + 1))) →
    letI := D.metricSpace
    ∃ C : ℝ≥0, (C : ℝ) ≤ exp ((8 * (p + 1) + a) ^ a) ∧
      LipschitzWith C (fun x : D.Space => g • x)

theorem pull_bound (s : ℕ) :
    ∃ a : ℕ, ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (p : ℝ), 0 ≤ p →
      D.GeometryComplexityLE p → PullBound D p a := by
  obtain ⟨a, _, hleft⟩ := exists_uniform_quotient_left_lipschitz_exp_bound s 1
  refine ⟨a, ?_⟩
  intro L _ _ _ _ _ _ d D p hp hD
  have he : (Fintype.card (Fin d) : ℝ) ≤ 8 * (p + 1) := by
    rw [Fintype.card_fin]
    linarith [hD.1]
  have hH := (ceil_exp_le_exp_add_one hp).trans (exp_le_exp.mpr
    (show p + 1 ≤ 8 * (p + 1) by linarith))
  obtain ⟨C, _, hC, hg⟩ := hleft (D.basis.baseChange ℝ) (lieStructureConstants D.basis)
    ⌈exp p⌉₊ (8 * (p + 1)) D.filtration.realification.lowerCentralSeries_eq_bot
    (fun i j k => (realLieBasis_structure D.basis i j k).symm)
    (by positivity) he hH (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
  intro g hb
  exact ⟨C, hC, hg D.realLattice D.realLattice_closed_discrete.1 g
    (fun i => (hb i).trans (exp_le_exp.mpr (by rw [pow_one]; linarith)))⟩

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] in
theorem shift_bound (hp : 0 ≤ p)
    (hu : ∀ i, RationalHeightLE (D.basis.repr U i) ⌈exp p⌉₊)
    {c b : ℝ} (hc : |c| ≤ exp p) (hb : |b| ≤ exp (3 * (p + 1))) (i : Fin d) :
    |(D.basis.baseChange ℝ).repr (line D.filtration U (c + b)).coord i| ≤ exp (6 * (p + 1)) := by
  have he : exp p ≤ exp (3 * (p + 1)) := exp_le_exp.mpr (by linarith)
  have ha : |c + b| ≤ 2 * exp (3 * (p + 1)) := by linarith [abs_add_le c b]
  have h2 : 2 ≤ exp (p + 1) := by linarith [Real.add_one_le_exp (p + 1)]
  calc
    _ ≤ |c + b| * exp (p + 1) := line_bound hp hu _ _
    _ ≤ (exp (p + 1) * exp (3 * (p + 1))) * exp (p + 1) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact ha.trans (mul_le_mul_of_nonneg_right h2 (exp_pos _).le)
    _ ≤ _ := by rw [← exp_add, ← exp_add, exp_le_exp]; linarith

end Chowla.Horizontal
