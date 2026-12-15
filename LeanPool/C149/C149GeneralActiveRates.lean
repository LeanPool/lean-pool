/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralRateProfile
public import LeanPool.C149.C149DRE41ExactInputCalibration
public import LeanPool.C149.C149DRE41FixedOutputUmegaki
public import LeanPool.C149.C149NativeYTraceJoin

/-! Positive active directions of the literal general source-rate tuple.
Zero modes and ties are retained through zero extension; the comparison and
both eigenframes remain arbitrary complex matrices. -/

@[expose] public section


noncomputable section
open Matrix Unitary MeasureTheory
open scoped MatrixOrder ComplexOrder BigOperators

namespace C149.GeneralActiveRates
open C003B.BlockGap C003B.QuantumEntropy
open C149.GeneralRateProfile C149.DRE43ThresholdSupport
open C149.DRE41.InputLog C149.DRE41.ExactInputCalibration
open C149.DRE41.PhysicalWitness C149.DRE41.TwoLabelFixedModel
open C149.DRE41.NativeSupport C149.DRE41.RateLayerIntegral
open C149.DRE41.SortedOutputLog C149.DRE41.FixedOutputUmegaki
open C149.DRE41.CappedSpectrum C149.DRE44.NativeYTraceJoin

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- The zero extension to the original full unitary frame. -/
def extendRates (S : Finset H) (rho : S → ℝ) : H → ℝ :=
  fun i => if hi : i∈S then rho ⟨i,hi⟩ else 0

theorem rawExponent_cutFrame (F : Matrix.unitaryGroup H ℂ)
    (S : Finset H) (rho : S → ℝ) :
    rawExponent (cutFrame F S) rho = rateMatrix F (extendRates S rho) := by
  ext i j
  simp only [rawExponent, rateMatrix]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cutFrame,
    Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc
    _ = ∑ a : H, if ha : a∈S then
        (F : Matrix H H ℂ) i a * (rho ⟨a,ha⟩ : ℂ) *
          star ((F : Matrix H H ℂ) j a) else 0 := by
      simpa only [Finset.univ_eq_attach] using
        (Finset.sum_attach_eq_sum_dite S (fun a =>
          (F : Matrix H H ℂ) i a.val * (rho a : ℂ) *
            star ((F : Matrix H H ℂ) j a.val)))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a∈S <;> simp [extendRates,ha]

/-- Removing precisely the zero-rate columns preserves the full generator. -/
theorem extendRates_positive (gamma : H → ℝ) (hg : ∀ i, 0 ≤ gamma i) :
    extendRates (rateCut gamma 0) (fun i => gamma i.val) = gamma := by
  funext i
  simp only [extendRates]
  split_ifs with hi
  · rfl
  · have hn : ¬ 0<gamma i := by simpa [rateCut] using hi
    exact (le_antisymm (not_lt.mp hn) (hg i)).symm

omit [DecidableEq H] in
theorem positive_rates (gamma : H → ℝ) :
    ∀ i : rateCut gamma 0, 0<gamma i.val := by
  intro i
  exact (Finset.mem_filter.mp i.property).2

theorem active_compatible (tau : Matrix H H ℂ)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (gamma0 gamma1 : H → ℝ)
    (hcompat : rateMatrix F0 gamma0 * tau * rateMatrix F1 gamma1 = 0) :
    (cutFrame F0 (rateCut gamma0 0))ᴴ*tau*cutFrame F1 (rateCut gamma1 0)=0 :=
  rate_cross_zero F0 F1 gamma0 gamma1 tau hcompat 0 0 le_rfl le_rfl

/-- The raw coefficient agrees with the literal source input objective. -/
theorem active_rawInputCoefficient (tau C0 : Matrix H H ℂ)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (gamma0 gamma1 : H → ℝ)
    (hg0 : ∀ i, 0 ≤ gamma0 i) (hg1 : ∀ i, 0 ≤ gamma1 i) :
    rawInputCoefficient tau C0
      (cutFrame F0 (rateCut gamma0 0)) (cutFrame F1 (rateCut gamma1 0))
      (fun i => gamma0 i.val) (fun i => gamma1 i.val) =
      rTr (C0*rateMatrix F0 gamma0)+rTr ((tau-C0)*rateMatrix F1 gamma1) := by
  unfold rawInputCoefficient inputCoefficient
  rw [rawExponent_cutFrame,rawExponent_cutFrame,
    extendRates_positive gamma0 hg0,extendRates_positive gamma1 hg1]
  rfl

/-- The source objective depends on its two generators, not their eigenbasis.
The strict cutoff proof includes ties and complementary zero modes. -/
theorem physicalRateOutput_eq_of_generators
    (C0 C1 : Matrix H H ℂ) (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F0 F1 E0 E1 : Matrix.unitaryGroup H ℂ)
    (g0 g1 e0 e1 : H → ℝ)
    (h0 : rateMatrix F0 g0 = rateMatrix E0 e0)
    (h1 : rateMatrix F1 g1 = rateMatrix E1 e1) :
    physicalRateOutput C0 C1 c beta F0 F1 g0 g1 =
      physicalRateOutput C0 C1 c beta E0 E1 e0 e1 := by
  rw [physicalRateOutput_eq_comparison_integral C0 C1 c beta hc hc1,
    physicalRateOutput_eq_comparison_integral C0 C1 c beta hc hc1]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  have hs : spectralState (blockUnitary F0 F1) (Sum.elim g0 g1) =
      spectralState (blockUnitary E0 E1) (Sum.elim e0 e1) := by
    rw [← block_spectral,← block_spectral]
    change blockState (rateMatrix F0 g0) (rateMatrix F1 g1)=
      blockState (rateMatrix E0 e0) (rateMatrix E1 e1)
    rw [h0,h1]
  have hp := congrArg (cfc (fun x : ℝ => if t<x then 1 else 0)) hs
  rw [strict_cutoff_spectralState,strict_cutoff_spectralState] at hp
  rw [← block_cutoff_physical_mass C0 C1 c hc hc1 F0 F1 g0 g1 t,
    ← block_cutoff_physical_mass C0 C1 c hc hc1 E0 E1 e0 e1 t,hp]

theorem rateMatrix_eigenframe (G : Matrix H H ℂ) (hG : G.IsHermitian) :
    rateMatrix hG.eigenvectorUnitary hG.eigenvalues=G := by
  simpa only [rateMatrix,conjStarAlgAut_apply,star_eq_conjTranspose,
    Function.comp_def,RCLike.ofReal_eq_complex_ofReal] using hG.spectral_theorem.symm

/-- Native Y of partial source frames is the literal objective of their
zero-extended capped generators in the original full frames. -/
theorem nativeY_cutFrame
    (tau C0 : Matrix H H ℂ) (c alpha beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (S0 S1 : Finset H)
    (rho0 : S0 → ℝ) (rho1 : S1 → ℝ) :
    nativeY tau C0 c (cutFrame F0 S0) (cutFrame F1 S1) rho0 rho1 alpha beta =
      physicalRateOutput C0 (tau-C0) c beta F0 F1
        (extendRates S0 (fun i => min (rho0 i) beta))
        (extendRates S1 (fun i => min (rho1 i) alpha)) := by
  unfold nativeY
  apply physicalRateOutput_eq_of_generators C0 (tau-C0) c beta hc hc1
  · exact (rateMatrix_eigenframe _ (cappedGeneratorHermitian _ _ _)).trans
      (rawExponent_cutFrame F0 S0 _)
  · exact (rateMatrix_eigenframe _ (cappedGeneratorHermitian _ _ _)).trans
      (rawExponent_cutFrame F1 S1 _)

theorem active_nativeY
    (tau C0 : Matrix H H ℂ) (c alpha beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (gamma0 gamma1 : H → ℝ)
    (hg0 : ∀ i, 0 ≤ gamma0 i) (hg1 : ∀ i, 0 ≤ gamma1 i)
    (hcap0 : ∀ i, gamma0 i ≤ beta) (hcap1 : ∀ i, gamma1 i ≤ alpha) :
    nativeY tau C0 c (cutFrame F0 (rateCut gamma0 0))
      (cutFrame F1 (rateCut gamma1 0))
      (fun i => gamma0 i.val) (fun i => gamma1 i.val) alpha beta =
      physicalRateOutput C0 (tau-C0) c beta F0 F1 gamma0 gamma1 := by
  rw [nativeY_cutFrame tau C0 c alpha beta hc hc1]
  have h0 : (fun i : rateCut gamma0 0 => min (gamma0 i.val) beta)=
      (fun i => gamma0 i.val) := by funext i; exact min_eq_left (hcap0 i.val)
  have h1 : (fun i : rateCut gamma1 0 => min (gamma1 i.val) alpha)=
      (fun i => gamma1 i.val) := by funext i; exact min_eq_left (hcap1 i.val)
  rw [h0,h1,extendRates_positive gamma0 hg0,extendRates_positive gamma1 hg1]

omit [DecidableEq H] in
theorem inputCoefficient_mono
    {J : Type*} [Fintype J] [DecidableEq J]
    (C : Matrix H H ℂ) (hC : C.PosSemidef) (U : Matrix H J ℂ)
    (rho eta : J → ℝ) (h : ∀ j, rho j ≤ eta j) :
    inputCoefficient C U rho ≤ inputCoefficient C U eta := by
  rw [inputCoefficient_eq_sum,inputCoefficient_eq_sum]
  apply Finset.sum_le_sum
  intro j _
  have hp := (hC.conjTranspose_mul_mul_same U).diag_nonneg (i:=j)
  exact mul_le_mul_of_nonneg_right (h j) (Complex.nonneg_iff.mp hp).1

omit [DecidableEq H] in
/-- Weighted orthogonality of the partial frames implies compatibility of
every raw or capped generator built on those same frames. -/
theorem rawExponent_compatible
    {J0 J1 : Type*} [Fintype J0] [DecidableEq J0]
    [Fintype J1] [DecidableEq J1]
    (tau : Matrix H H ℂ) (U0 : Matrix H J0 ℂ) (U1 : Matrix H J1 ℂ)
    (rho0 : J0 → ℝ) (rho1 : J1 → ℝ) (hcompat : U0ᴴ * tau * U1 = 0) :
    rawExponent U0 rho0*tau*rawExponent U1 rho1=0 := by
  have heq : rawExponent U0 rho0*tau*rawExponent U1 rho1 =
      U0*diagonal (fun j => (rho0 j : ℂ))*(U0ᴴ*tau*U1)*
        diagonal (fun j => (rho1 j : ℂ))*U1ᴴ := by
    simp only [rawExponent,Matrix.mul_assoc]
  rw [heq,hcompat]
  simp

omit [Fintype H] in
theorem extendRates_nonneg (S : Finset H) (rho : S → ℝ)
    (h : ∀ i, 0 ≤ rho i) : ∀ i, 0 ≤ extendRates S rho i := by
  intro i
  simp only [extendRates]
  split_ifs with hi
  · exact h ⟨i,hi⟩
  · exact le_rfl

omit [Fintype H] in
theorem extendRates_le (S : Finset H) (rho : S → ℝ) (b : ℝ)
    (hb : 0 ≤ b) (h : ∀ i, rho i ≤ b) : ∀ i, extendRates S rho i ≤ b := by
  intro i
  simp only [extendRates]
  split_ifs with hi
  · exact h ⟨i,hi⟩
  · exact hb

/-- Recapping arbitrary enlarged raw rates never increases their source input
cost. It leaves the active frames fixed and uses the actual comparison PSD. -/
theorem recapped_budget_le_raw
    (tau C0 : Matrix H H ℂ) (alpha beta : ℝ)
    (hC0 : C0.PosSemidef) (hC1 : (tau - C0).PosSemidef)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (S0 S1 : Finset H)
    (rho0 : S0 → ℝ) (rho1 : S1 → ℝ) :
    rTr (C0*rateMatrix F0 (extendRates S0 (fun i => min (rho0 i) beta)))+
      rTr ((tau-C0)*rateMatrix F1 (extendRates S1 (fun i => min (rho1 i) alpha)))  ≤
      rawInputCoefficient tau C0 (cutFrame F0 S0) (cutFrame F1 S1) rho0 rho1 := by
  rw [← rawExponent_cutFrame,← rawExponent_cutFrame]
  change inputCoefficient C0 (cutFrame F0 S0) (fun i => min (rho0 i) beta)+
    inputCoefficient (tau-C0) (cutFrame F1 S1) (fun i => min (rho1 i) alpha)  ≤
      inputCoefficient C0 (cutFrame F0 S0) rho0+
        inputCoefficient (tau-C0) (cutFrame F1 S1) rho1
  exact add_le_add (inputCoefficient_mono C0 hC0 _ _ _ (fun i => min_le_left _ _))
    (inputCoefficient_mono (tau-C0) hC1 _ _ _ (fun i => min_le_left _ _))

/-- The zero-extended capped full-frame tuple is literally source feasible.
Its budget is discharged by the uncapped raw coefficient, rather than by a
premise about the desired optimization value. -/
theorem recapped_feasible
    (tau C0 : Matrix H H ℂ) (alpha beta xi : ℝ)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hC0 : C0.PosSemidef) (hC1 : (tau - C0).PosSemidef)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (S0 S1 : Finset H)
    (rho0 : S0 → ℝ) (rho1 : S1 → ℝ)
    (h0 : ∀ i, 0 ≤ rho0 i) (h1 : ∀ i, 0 ≤ rho1 i)
    (hcompat : (cutFrame F0 S0)ᴴ * tau * cutFrame F1 S1 = 0)
    (hbudget : rawInputCoefficient tau C0 (cutFrame F0 S0) (cutFrame F1 S1)
      rho0 rho1 ≤ xi) :
    Feasible tau alpha beta xi C0 F0 F1
      (extendRates S0 (fun i => min (rho0 i) beta))
      (extendRates S1 (fun i => min (rho1 i) alpha)) := by
  constructor
  · exact hC0
  · exact hC1
  · exact extendRates_nonneg S0 _ (fun i => le_min (h0 i) hbeta)
  · exact extendRates_nonneg S1 _ (fun i => le_min (h1 i) halpha)
  · exact extendRates_le S0 _ beta hbeta (fun i => min_le_right _ _)
  · exact extendRates_le S1 _ alpha halpha (fun i => min_le_right _ _)
  · rw [← rawExponent_cutFrame,← rawExponent_cutFrame]
    exact rawExponent_compatible tau _ _ _ _ hcompat
  · exact (recapped_budget_le_raw tau C0 alpha beta hC0 hC1 F0 F1 S0 S1
      rho0 rho1).trans hbudget

/-- PSD and Loewner caps of the actual two recapped full generators. -/
theorem recapped_generator_bounds
    (F : Matrix.unitaryGroup H ℂ) (S : Finset H) (rho : S → ℝ)
    (h : ∀ i, 0 ≤ rho i) (b : ℝ) (hb : 0 ≤ b) :
    (rateMatrix F (extendRates S (fun i => min (rho i) b))).PosSemidef ∧
      (b • (1 : Matrix H H ℂ)-
        rateMatrix F (extendRates S (fun i => min (rho i) b))).PosSemidef := by
  rw [← rawExponent_cutFrame]
  exact ⟨capped_generator_posSemidef _ rho h b hb,
    capped_generator_upper_residual _ (cutFrame_isometry F S) rho b hb⟩


end C149.GeneralActiveRates
