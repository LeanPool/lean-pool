/-
Copyright (c) 2026 Pedro Tradacete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pedro Tradacete
-/

module

public import LeanPool.PositiveInvariantSubspace.Cyclicity
public import LeanPool.PositiveInvariantSubspace.Background
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# A positive operator without nontrivial closed invariant subspaces

Source: url:https://github.com/pedrotradacete/InvariantSubspacePositiveOperators
Authors: Pedro Tradacete
Status: verified
Main declarations: `PositiveInvariantSubspace.positive_cyclic_contraction`,
  `PositiveInvariantSubspace.real_restriction_corollary`,
  `PositiveInvariantSubspace.invariant_subspace_counterexamples`
Tags: operator-theory, invariant-subspaces, positive-operators, banach-lattices
MSC: 47A15, 47B65
-/

/-!
The upstream construction develops finite cyclic nilpotent matrix models, embeds them into
Lebesgue L² as step functions, and passes to a norm limit. The real restriction uses positivity
and complexification of closed invariant subspaces.
-/

@[expose] public section

noncomputable section
open Filter
open scoped Topology
namespace PositiveInvariantSubspace

/-- §3. The particular operator obtained by fixing one of the inductively constructed towers. -/
def constructedOperator : Op ℂ H := limitOp (s := stages) exists_stages.choose_spec

/-- §§3–4. All four conclusions for the same constructed operator. -/
theorem constructedOperator_spec :
    LatticePositive constructedOperator ∧ ‖constructedOperator‖ ≤ 1 ∧
    spectralRadius ℂ constructedOperator = 0 ∧ ∀ f ≠ 0, Cyclic constructedOperator f := by
  have hs : Admissible stages := exists_stages.choose_spec
  exact ⟨(limit_spec hs).2.1, (limit_spec hs).2.2.1, (limit_quasinilpotent hs).2,
    fun _ hf => limit_cyclic hs hf⟩

/-- Theorem 1.1. A positive quasinilpotent contraction with every nonzero vector cyclic. -/
theorem positive_cyclic_contraction :
    ∃ T : Op ℂ H, LatticePositive T ∧ ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧
      ∀ f ≠ 0, Cyclic T f := by
  exact ⟨constructedOperator, constructedOperator_spec⟩

private theorem realInclusion_norm (f : HR) : ‖realInclusion f‖ = ‖f‖ := by
  have hi : ‖realInclusion‖ ≤ 1 := Complex.ofRealCLM.norm_compLpL_le.trans_eq Complex.ofRealCLM_norm
  have hr : ‖realPart‖ ≤ 1 := Complex.reCLM.norm_compLpL_le.trans_eq Complex.reCLM_norm
  apply le_antisymm
  · simpa using (realInclusion.le_opNorm f).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg f))
  · calc ‖f‖ = ‖realPart (realInclusion f)‖ := by rw [realPart_inclusion]
         _ ≤ _ := (realPart.le_opNorm _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
           |>.trans_eq (one_mul _)

private theorem restriction_pow_norm {T : Op ℂ H} (hp : LatticePositive T) (n : ℕ) :
    ‖realRestriction T ^ n‖ ≤ ‖T ^ n‖ := by
  have comm (k : ℕ) (f : HR) : realInclusion (((realRestriction T)^k) f) = (T^k) (realInclusion f)
    := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      exact ((realRestriction_spec hp).1 _).symm.trans (congrArg T ih)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  rw [← realInclusion_norm (((realRestriction T)^n) f), comm, ← realInclusion_norm f]
  exact (T^n).le_opNorm _

/-- §1, consequence of Theorem 1.1. The very same operator restricts to a positive
quasinilpotent contraction whose nonzero real vectors are cyclic over ℝ. -/
theorem real_restriction_corollary :
    let R := realRestriction constructedOperator
    RealLatticePositive R ∧ ‖R‖ ≤ 1 ∧ spectralRadius ℝ R = 0 ∧
      Tendsto (fun n : ℕ => ‖R ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) ∧
      (∀ f, constructedOperator (realInclusion f) = realInclusion (R f)) ∧
      ∀ f ≠ 0, Cyclic R f := by
  let T := constructedOperator
  let R := realRestriction T
  have spec := constructedOperator_spec
  have bounds := restriction_pow_norm spec.1
  have cg := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius constructedOperator
  rw [spec.2.2.1] at cg
  have cr : Tendsto (fun n : ℕ => ‖constructedOperator ^ n‖ ^ (1 / (n:ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp cg
  have rr : Tendsto (fun n : ℕ => ‖R ^ n‖ ^ (1 / (n:ℝ))) atTop (𝓝 0) :=
    squeeze_zero (fun n => Real.rpow_nonneg (norm_nonneg _) _)
      (fun n => Real.rpow_le_rpow (norm_nonneg _) (bounds n) (by positivity)) cr
  have re := realRestriction_spec spec.1
  refine ⟨re.2, ?_, ?_, rr, re.1, (cyclic_iff_trivial_invariants R).2 ?_⟩
  · exact (by simpa using bounds 1 : ‖R‖ ≤ ‖T‖).trans spec.2.1
  · apply le_antisymm _ bot_le
    have h := spectrum.spectralRadius_le_liminf_pow_nnNorm_pow_one_div ℝ R
    have e := (ENNReal.continuous_ofReal.tendsto 0).comp rr
    have ident (n : ℕ) : (‖R^n‖₊ : ENNReal) ^ (1 / (n:ℝ)) =
        ENNReal.ofReal (‖R^n‖ ^ (1 / (n:ℝ))) := by
      rw [← ENNReal.ofReal_coe_nnreal (p := ‖R^n‖₊)]
      exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (one_div_nonneg.mpr (Nat.cast_nonneg n))
    have e' : Tendsto (fun n : ℕ => (‖R^n‖₊ : ENNReal) ^ (1 / (n:ℝ))) atTop (𝓝 0) := by
      simpa only [ident, Function.comp_def, ENNReal.ofReal_zero] using e
    exact h.trans_eq e'.liminf_eq
  · intro M hM
    by_contra! h
    obtain ⟨hInv, hbot, htop⟩ := complexified_invariant spec.1 hM h.1 h.2
    exact ((cyclic_iff_trivial_invariants T).1 spec.2.2.2 _ hInv).elim hbot htop

/-- §1. The two concrete witnesses are on separable infinite-dimensional spaces and have
only the zero and whole closed invariant subspaces, over the indicated scalar fields. -/
theorem invariant_subspace_counterexamples :
    TopologicalSpace.SeparableSpace H ∧ ¬ FiniteDimensional ℂ H ∧
    (∀ M : Submodule ℂ H, ClosedInvariant constructedOperator M → M = ⊥ ∨ M = ⊤) ∧
    TopologicalSpace.SeparableSpace HR ∧ ¬ FiniteDimensional ℝ HR ∧
    (∀ M : Submodule ℝ HR, ClosedInvariant (realRestriction constructedOperator) M →
      M = ⊥ ∨ M = ⊤) := by
  have hinf : ¬ FiniteDimensional ℂ H := by
    intro h
    let N := Module.finrank ℂ H
    have r := (realize N).toLinearMap.finrank_le_finrank_of_injective (realize_spec N).1.injective
    simp only [finrank_euclideanSpace_fin] at r
    have d := dim_ge N
    change dim N ≤ N at r
    omega
  have hrinf : ¬ FiniteDimensional ℝ HR := by
    intro hr
    let L : (HR × HR) →ₗ[ℝ] H := realInclusion.toLinearMap.comp (LinearMap.fst ℝ HR HR) +
      Complex.I • (realInclusion.toLinearMap.comp (LinearMap.snd ℝ HR HR))
    have surj : Function.Surjective L := fun f => ⟨(realPart f, imagPart f),
      (parts_decomposition f).symm⟩
    have : Module.Finite ℝ H := Module.Finite.of_surjective L surj
    exact hinf (Module.Finite.of_restrictScalars_finite ℝ ℂ H)
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  exact ⟨inferInstance, hinf, (cyclic_iff_trivial_invariants _).1 constructedOperator_spec.2.2.2,
    inferInstance, hrinf, (cyclic_iff_trivial_invariants _).1 real_restriction_corollary.2.2.2.2.2⟩

end PositiveInvariantSubspace
