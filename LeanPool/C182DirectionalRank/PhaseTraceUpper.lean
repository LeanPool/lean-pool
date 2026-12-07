/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.PhaseNativeComparison
public import LeanPool.C182DirectionalRank.C182FiniteTagTrace.PhysicalTrace
import LeanPool.C182DirectionalRank.C182FiniteTagBudget.ActualBudget
import LeanPool.C182DirectionalRank.C182FiniteTagNormalized.Spectrum
import LeanPool.C182DirectionalRank.C182Ceiling.Main
import Mathlib.Tactic

/-! # Phase Trace Upper -/

@[expose] public section
noncomputable section

open RCLike MeasureTheory ContinuousLinearMap C182TriadOp C182Infinite C182Budget U22V
open C182Joint (Config)
open scoped InnerProductSpace CStarAlgebra ENNReal ComplexOrder

namespace C182FiniteTag

private theorem spectral_floor_of_form {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : End H} (hB : IsSelfAdjoint B) {c : ℝ}
    (h : ∀ f : H, c * ‖f‖^2 ≤ (⟪f, B f⟫_ℂ).re) :
    ∀ x ∈ spectrum ℝ B, c ≤ x := by
  apply (algebraMap_le_iff_le_spectrum hB).mp
  let a := algebraMap ℝ (End H) c
  have ha : IsSelfAdjoint a := IsSelfAdjoint.algebraMap (End H) (IsSelfAdjoint.all c)
  change a ≤ B
  rw [← sub_nonneg, nonneg_iff_isPositive, isPositive_def']
  refine ⟨hB.sub ha, ?_⟩
  intro f
  rw [reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub, sub_nonneg]
  have ea : RCLike.re ⟪a f,f⟫_ℂ = c*‖f‖^2 := by
    change RCLike.re ⟪(algebraMap ℝ (End H) c) f,f⟫_ℂ = _
    rw [Algebra.algebraMap_eq_smul_one, ← algebraMap_smul ℂ c (1 : End H), smul_apply,
      one_apply_eq_self, inner_smul_left, RCLike.algebraMap_eq_ofReal, conj_ofReal,
      re_ofReal_mul, inner_self_eq_norm_sq]
  have hb := (isSelfAdjoint_iff_isSymmetric.mp hB) f f
  change ⟪B f,f⟫_ℂ = ⟪f,B f⟫_ℂ at hb
  rw [ea, hb]
  exact h f

/-- Convert a lower spectral floor to the corresponding measured trace bound.
All masked holes and the bound are carried by the same physical measure. -/
theorem actual_measured_bounds_of_spectral_floor
    {d m k : ℕ} (hd : 0 < d) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (ab : Bornology.IsBounded A)
    (R : ℝ) (hR : 0 < R) (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1)
    (hB : IsSelfAdjoint (actualNormalizedB u unit S Ω A bound hA R))
    (hSpec : ∀ x ∈ spectrum ℝ (actualNormalizedB u unit S Ω A bound hA R), b ≤ x) :
    ∃ P : Measure (Config (ProbePoint d S)), IsProbabilityMeasure P ∧
      (∀ U ⊆ S, 0 < commonMaskedHole P U ∧ commonMaskedHole P U =
        ∑' n, (-1 : ℝ)^n * modeCoefficient u U Ω A R n) ∧
      0 ≤ commonMaskedExcess P ∧
      commonMaskedExcess P ≤
        4*(1-Real.log b) * (2*(Fintype.card (S × S):ℝ)^2 * physicalTraceBudget S Ω A R) := by
  classical
  let B := actualNormalizedB u unit S Ω A bound hA R
  obtain ⟨J, e, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H2 (probeMeasure S Ω))
  obtain ⟨P, hP, hMasks, hTrace⟩ :=
    actual_common_masked_logDefect_trace hd u unit S Ω A meas bound sep hA ma ab R hR e
  obtain ⟨_, hFinite, hBudget⟩ :=
    actual_normalized_native_hs_budget hd u unit S Ω A meas bound sep hA ma ab R hR e
  have hEq := (regularizedTrace_eq_summable_diagonal e B hB
    (fun x hx => hb.trans_le (hSpec x hx)) hFinite).2.trans (hTrace e).2
  refine ⟨P, hP, hMasks, ?_, ?_⟩
  · rw [← hEq]
    exact ENNReal.toReal_nonneg
  rw [← hEq]
  have hFactor : 0 ≤ 4*(1-Real.log b) := by linarith [Real.log_nonpos hb.le hb1]
  exact (C182Ceiling.regularizedTrace_log_floor e B hb hb1 hSpec hFinite).trans
    (mul_le_mul_of_nonneg_left hBudget hFactor)

/-- The literal measured upper bound at the phase-uniform spectral floor.
The same diagonal trace can later carry a lower bound on the same witness. -/
theorem actual_nativePhase_measured_ceiling
    {d : ℕ} (hd : 0 < d) (Ω : Fin 3 → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (ab : Bornology.IsBounded A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 1 ≤ R →
      ∀ (q : ℂ) (_hq : ‖q‖ = 1), (1/2 : ℝ) ≤ q.re →
      let S : Finset (Fin 3) := Finset.univ
      let z := -(q^3)
      let b := max (Real.exp (-C*R)) (1-q.re)
      ∃ P : Measure (Config (ProbePoint d S)), IsProbabilityMeasure P ∧
        (∀ U ⊆ S, 0 < commonMaskedHole P U ∧ commonMaskedHole P U =
          ∑' n, (-1 : ℝ)^n * modeCoefficient (unitPhaseTag z) U Ω A R n) ∧
        commonMaskedExcess P ≤
          4*(1-Real.log b) * (2*(Fintype.card (S × S):ℝ)^2 * physicalTraceBudget S Ω A R) := by
  classical
  obtain ⟨C, hC, hExp⟩ :=
    actual_normalized_native_floor (k := 3) hd Ω A meas bound sep hA ma ab
  refine ⟨C, hC, ?_⟩
  intro R hR q hq hr S z b
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  let u := unitPhaseTag z
  have hu : ∀ i, ‖u i‖ = 1 :=
    native_unitPhaseTag_norm z (by simp [z, hq])
  let X := apertureX u hu S Ω A bound hA R
  let K := actualModeCovariance u hu S Ω A bound hA R
  let B := actualNormalizedB u hu S Ω A bound hA R
  have hX : ‖X‖ < 1 :=
    actual_tagged_strict_contraction hd S Ω A meas bound sep hA ma ab hR0 u hu
  have hK : 0 ≤ K := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self X)
  have hKn : ‖K‖ < 1 := by
    change ‖X.adjoint.comp X‖ < 1
    rw [norm_adjoint_comp_self]
    simpa only [pow_two, one_mul] using
      pow_lt_pow_left₀ hX (norm_nonneg X) two_ne_zero
  have hB : IsSelfAdjoint B :=
    ((actualTagBlocks S Ω).normalizedGram_strict K hK hKn).isSelfAdjoint
  have hGram : ∀ f, (1-q.re)*‖f‖^2 ≤ (⟪f, B f⟫_ℂ).re := fun f =>
    (actualNormalizedB_triad_gauge_forms hd q hq hr Ω A meas bound sep hA ma ab R hR0 f).1
  have hSpec : ∀ x ∈ spectrum ℝ B, b ≤ x := fun x hx =>
    max_le ((hExp R hR S u hu).2.2 x hx) (spectral_floor_of_form hB hGram x hx)
  have hb : 0 < b := (Real.exp_pos _).trans_le (le_max_left _ _)
  have hb1 : b ≤ 1 := by
    apply max_le
    · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC.le) hR0.le)
    · linarith only [hr]
  obtain ⟨P, hP, hMasks, _, hUp⟩ := actual_measured_bounds_of_spectral_floor
    hd u hu S Ω A meas bound sep hA ma ab R hR0 b hb hb1 hB hSpec
  exact ⟨P, hP, hMasks, hUp⟩

end C182FiniteTag
