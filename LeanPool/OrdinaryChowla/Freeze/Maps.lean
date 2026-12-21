/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Freeze.Basic
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RationalPowerHeight
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.PolynomialDensityBudget
public import LeanPool.OrdinaryChowla.Progressions.Estimates.FrozenCosetVariation
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.BCHUniformQuotientCharts
import Mathlib.Tactic.Linarith

/-! # Quantitative maps on the common lattice cover -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal

namespace Chowla.Freeze

variable {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
  [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s d e : ℕ} (E : RationalFilteredNilmanifold K s e) (D : RationalFilteredNilmanifold L s d)
  (ι : K →ₗ⁅ℚ⁆ L)

/-- Homomorphism on the real groups induced by the Lie algebra inclusion. -/
abbrev incl : E.RealGroup →* D.RealGroup :=
  realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot) ι

/-- Conjugating the image lattice by a grid element lands in the target lattice. -/
def Compatible (q : ℕ) : Prop :=
  ∀ r : D.RealGroup, (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q →
    ∀ x ∈ E.realLattice, r⁻¹ * incl E D ι x * r ∈ D.realLattice

/-- Translated inclusions descend to quotient maps with Lipschitz constant at most `V`. -/
def Maps (q : ℕ) (U V : ℝ) : Prop :=
  ∀ a r : D.RealGroup, Bounded D a U →
    (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q →
      ∃ f : E.Space → D.Space,
        (letI := E.metricSpace
         letI := D.metricSpace
         ∀ x y, dist (f x) (f y) ≤ V * dist x y) ∧
        ∀ x : E.RealGroup, f (QuotientGroup.mk x) = QuotientGroup.mk (a * incl E D ι x * r)

theorem exists_maps (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d e : ℕ} (E : RationalFilteredNilmanifold K s e) (D : RationalFilteredNilmanifold L s d)
      (ι : K →ₗ⁅ℚ⁆ L) (p : ℝ), 0 ≤ p → (e : ℝ) ≤ p → D.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (D.basis.repr (ι (E.basis j)) i) ≤ p) →
      ∀ q : ℕ, Compatible E D ι q →
      Maps E D ι q (Real.exp ((p + k) ^ k)) (Real.exp ((p + C) ^ C)) := by
  obtain ⟨a, _, hleft⟩ := exists_uniform_left_lipschitz_exp_bound s k
  let T : Polynomial ℕ := Polynomial.X + 1 + Polynomial.C k
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((T + Polynomial.C a) ^ a + (T + 2) ^ 2)
  refine ⟨C, hC, ?_⟩
  intro K L _ _ _ _ _ _ _ _ _ _ _ _ d e E D ι p hp he hD hι q hq
  let t := p + 1 + k
  have ht1 : p + 1 ≤ t := le_add_of_nonneg_right (Nat.cast_nonneg k)
  have hpt : p ≤ t := (le_add_of_nonneg_right zero_le_one).trans ht1
  have ht := hp.trans hpt
  have hs : (t + a) ^ a + (t + 2) ^ 2 ≤ (p + C) ^ C := by
    simpa [T, t, Polynomial.eval₂_pow] using hbudget p hp
  have hH := (ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr ht1)
  have he' : (Fintype.card (Fin e) : ℝ) ≤ t := by simpa only [Fintype.card_fin] using he.trans hpt
  have hd' : (Fintype.card (Fin d) : ℝ) ≤ t := by simpa only [Fintype.card_fin] using hD.1.trans hpt
  let := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot)
    (E.basis.baseChange ℝ)
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  obtain ⟨A, _, ha, hA⟩ := hleft (D.basis.baseChange ℝ) (lieStructureConstants D.basis)
    ⌈Real.exp p⌉₊ t D.filtration.realification.lowerCentralSeries_eq_bot
    (fun i j k => (realLieBasis_structure D.basis i j k).symm)
    ht hd' hH (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
  obtain ⟨B, _, hb, hB⟩ := exists_realificationMap_lipschitz_exp_bound
    (hnil := E.filtration.lowerCentralSeries_eq_bot) (hM := D.filtration.lowerCentralSeries_eq_bot)
    E.basis D.basis ι ⌈Real.exp p⌉₊ ht he' hd' hH (fun i j => rationalHeightLE_ceil_exp (hι i j))
  have hAB : ((A * B : ℝ≥0) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    refine (mul_le_mul ha hb B.coe_nonneg (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hs
  intro x r hx hr
  have hx' := hA x (fun i => (hx i).trans
    (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) (by unfold t; linarith) _)))
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] K) := (E.basis.baseChange ℝ).finiteDimensional_of_finite
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] L) := (D.basis.baseChange ℝ).finiteDimensional_of_finite
  let := rightMetricSpace_isIsometricSMul
    (hnil := E.filtration.realification.lowerCentralSeries_eq_bot) (E.basis.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul
    (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  let f := frozenCosetMap E.realLattice D.realLattice (incl E D ι) x r (hq r hr)
  let := E.metricSpace
  let := D.metricSpace
  have hf : LipschitzWith (A * B) f :=
    lipschitz_frozenCosetMap E.realLattice D.realLattice E.realLattice_closed_discrete.1
      D.realLattice_closed_discrete.1 _ x r (hq r hr) hB hx'
  exact ⟨f, fun y z => (hf.dist_le_mul y z).trans (mul_le_mul_of_nonneg_right hAB dist_nonneg),
    fun _ => rfl⟩

end Chowla.Freeze
