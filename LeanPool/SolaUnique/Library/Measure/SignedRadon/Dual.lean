/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Variation
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.SignedRiesz
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Dense tests and completeness in variation

On a locally compact, second-countable metric space `X` with its Borel σ-algebra:

* `PLaplace.Radon.existsUnique_of_dense_tests`: a linear functional on a dense submodule of
  `C₀(X, ℝ)` bounded by `M` in the sup norm extends (`LinearMap.extendOfNorm`) to a continuous
  functional of norm at most `M`, which is integration against a unique finite signed measure
  (`PLaplace.Radon.c0Action_bijective`) of mass at most `M` (`PLaplace.Radon.norm_c0Action`);
* `PLaplace.Radon.exists_tv_limit`: since `s ↦ (f ↦ ∫ f ds)` is an isometry from total variation
  to the dual norm (`PLaplace.Radon.norm_c0Action`), a Cauchy sequence in total variation maps to
  a Cauchy sequence in the complete dual, whose limit is represented by a finite signed measure.
-/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported ZeroAtInfty

namespace PLaplace.Radon

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
/-- The integral of a `C₀` function is additive in the signed measure. -/
lemma R4_vint_sub (s₁ s₂ : SignedMeasure X) (f : C₀(X, ℝ)) :
    ∫ᵛ x, f x ∂<•(s₁ - s₂) = ∫ᵛ x, f x ∂<•s₁ - ∫ᵛ x, f x ∂<•s₂ := by
  have hint (s : SignedMeasure X) : s.Integrable f := by
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
    exact f.toBCF.integrable s.totalVariation
  exact VectorMeasure.integral_sub_vectorMeasure (hint s₁) (hint s₂)

/-- A Cauchy sequence in norm in a Banach space has a limit in norm. -/
lemma R4_exists_norm_limit {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] (u : ℕ → E)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, ‖u j - u k‖ < ε) :
    ∃ v : E, Tendsto (fun j => ‖u j - v‖) atTop (𝓝 0) := by
  have hc : CauchySeq u := Metric.cauchySeq_iff.2 fun ε hε => by
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun j hj k hk => by rw [dist_eq_norm]; exact hN j hj k hk⟩
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨v, tendsto_iff_norm_sub_tendsto_zero.1 hv⟩

/-- A linear functional on a dense submodule of `C₀(X, ℝ)`, bounded by `M` in the sup norm, is
integration against a finite signed measure of mass at most `M`, unique among all finite signed
measures agreeing with it on the submodule. -/
theorem existsUnique_of_dense_tests (A : Submodule ℝ C₀(X, ℝ))
    (hA : Dense (A : Set C₀(X, ℝ))) (T : A →ₗ[ℝ] ℝ) (M : NNReal)
    (hM : ∀ f : A, |T f| ≤ (M : ℝ) * ‖(f : C₀(X, ℝ))‖) :
    ∃ s : SignedMeasure X,
      (∀ f : A, ∫ᵛ x, (f : C₀(X, ℝ)) x ∂<•s = T f) ∧
      s.totalVariation.real Set.univ ≤ M ∧
      ∀ t : SignedMeasure X, (∀ f : A, ∫ᵛ x, (f : C₀(X, ℝ)) x ∂<•t = T f) → t = s := by
  have hd : DenseRange A.subtype := hA.denseRange_subtypeVal
  have hnorm : ∀ f : A, ‖T f‖ ≤ (M : ℝ) * ‖A.subtype f‖ := fun f => by
    rw [Real.norm_eq_abs]; exact hM f
  let L₀ : StrongDual ℝ C₀(X, ℝ) := LinearMap.extendOfNorm (E := A) T A.subtype
  have hL₀A : ∀ f : A, L₀ (A.subtype f) = T f := LinearMap.extendOfNorm_eq hd ⟨M, hnorm⟩
  have hL₀ : ∀ x : C₀(X, ℝ), ‖L₀ x‖ ≤ (M : ℝ) * ‖x‖ := fun x =>
    hd.induction_on (p := fun x => ‖L₀ x‖ ≤ (M : ℝ) * ‖x‖) x
      (isClosed_le L₀.continuous.norm (continuous_const.mul continuous_norm))
      fun f => by rw [hL₀A]; exact hnorm f
  have hL₀M : ‖L₀‖ ≤ M := ContinuousLinearMap.opNorm_le_bound L₀ M.coe_nonneg hL₀
  obtain ⟨L, hLA, hLM⟩ : ∃ L : StrongDual ℝ C₀(X, ℝ),
      (∀ f : A, L (A.subtype f) = T f) ∧ ‖L‖ ≤ M :=
    ⟨L₀, hL₀A, hL₀M⟩
  obtain ⟨s, hs, -⟩ := (c0Action_bijective (X := X)).2 L
  refine ⟨s, fun f => by rw [hs, ← hLA]; rfl, ?_, fun t ht => ?_⟩
  · rw [← norm_c0Action s L fun f => (hs f).symm]
    exact hLM
  · obtain ⟨Lt, hLt⟩ := (c0Action_bijective (X := X)).1 t
    have hEq : ⇑Lt = ⇑L :=
      hd.equalizer Lt.continuous L.continuous (funext fun f => by
        rw [Function.comp_apply, Function.comp_apply, hLt, hLA]
        exact ht f)
    exact R3_ext fun f => by rw [← hLt, hEq, hs]

/-- Finite signed measures are complete for the total variation norm. -/
theorem exists_tv_limit (s : ℕ → SignedMeasure X)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      (s j - s k).totalVariation.real Set.univ < ε) :
    ∃ t : SignedMeasure X,
      Tendsto (fun j => (s j - t).totalVariation.real Set.univ) atTop (𝓝 0) := by
  choose L hL using (c0Action_bijective (X := X)).1
  have hdist : ∀ s₁ s₂ : SignedMeasure X,
      ‖L s₁ - L s₂‖ = (s₁ - s₂).totalVariation.real Set.univ := fun s₁ s₂ =>
    norm_c0Action _ _ fun f => by rw [sub_apply, hL, hL, R4_vint_sub]
  obtain ⟨L₀, hL₀⟩ := R4_exists_norm_limit (fun j => L (s j)) fun ε hε => by
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun j hj k hk => by rw [hdist]; exact hN j hj k hk⟩
  obtain ⟨t, ht, -⟩ := (c0Action_bijective (X := X)).2 L₀
  refine ⟨t, hL₀.congr fun j => ?_⟩
  exact norm_c0Action (s j - t) (L (s j) - L₀) fun f => by
    rw [sub_apply, hL, ← ht, R4_vint_sub]

end PLaplace.Radon

end
