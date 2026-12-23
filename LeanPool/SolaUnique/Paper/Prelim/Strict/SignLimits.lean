/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Measure.IsStrictlyConvergent
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import LeanPool.SolaUnique.Library.Measure.SignedRadon.Variation
import LeanPool.SolaUnique.Library.Measure.VagueCompactness.Subsequence
import LeanPool.SolaUnique.Paper.Prelim.Strict.PositiveTightness
import LeanPool.SolaUnique.Paper.Prelim.Strict.SignedTightnessLimit

/-! # Strict: Sign Limits -/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported BoundedContinuousFunction

namespace PLaplace.Paper

section Variation

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- Compactly supported tests determine domination of the total variation. Approximate
each measurable indicator in the sum of the two finite measures. -/
private theorem variation_le_of_compact_tests (s : SignedMeasure X) (ν : Measure X)
    [IsFiniteMeasure ν]
    (h : ∀ φ : C_c(X, ℝ), ‖∫ᵛ x, φ x ∂<•s‖ₑ ≤ ∫⁻ x, ‖φ x‖ₑ ∂ν) :
    s.totalVariation ≤ ν := by
  rw [SignedMeasure.totalVariation_eq_variation]
  apply VectorMeasure.variation_le_of_forall_eNorm_le
  intro E hE
  let f : X → ℝ := E.indicator (fun _ => 1)
  have hf : Integrable f (s.totalVariation + ν) := (integrable_const 1).indicator hE
  have hfv : s.Integrable f := by
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
    exact (integrable_const 1).indicator hE
  have : IsFiniteMeasure s.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hEval : (∫ᵛ x, f x ∂<•s) = s E := by
    rw [show f = E.indicator (fun _ => (1 : ℝ)) from rfl,
      VectorMeasure.integral_indicator_const _ hE]
    simp
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨g, hgSupp, hgApprox, hgCont, _⟩ :=
    hf.exists_hasCompactSupport_lintegral_sub_le (ε := (ε : ENNReal))
      (ENNReal.coe_ne_zero.mpr hε.ne')
  let φ : C_c(X, ℝ) := ⟨⟨g, hgCont⟩, hgSupp⟩
  have hφv : s.Integrable (fun x => φ x) := φ.integrable
  have hsubtract :
      (∫ᵛ x, f x ∂<•s) = (∫ᵛ x, φ x ∂<•s) + ∫ᵛ x, f x - φ x ∂<•s := by
    rw [VectorMeasure.integral_fun_sub hfv hφv]
    abel
  change (∫⁻ x, ‖f x - φ x‖ₑ ∂(s.totalVariation + ν)) ≤ _ at hgApprox
  rw [lintegral_add_measure] at hgApprox
  have hφν : (∫⁻ x, ‖φ x‖ₑ ∂ν) ≤ ν E + ∫⁻ x, ‖f x - φ x‖ₑ ∂ν := by
    have hfnorm : (fun x => ‖f x‖ₑ) = E.indicator (1 : X → ENNReal) := by
      funext x
      by_cases hx : x ∈ E <;> simp [f, hx]
    have hfmeas : Measurable (fun x => ‖f x‖ₑ) := by
      rw [hfnorm]
      exact measurable_const.indicator hE
    calc
      (∫⁻ x, ‖φ x‖ₑ ∂ν) ≤ ∫⁻ x, ‖f x‖ₑ + ‖f x - φ x‖ₑ ∂ν := by
        apply lintegral_mono
        intro x
        convert eNorm_add_le (f x) (φ x - f x) using 1
        · rw [add_sub_cancel]
        · rw [eNorm_sub_rev]
      _ = ν E + ∫⁻ x, ‖f x - φ x‖ₑ ∂ν := by
        rw [lintegral_add_left hfmeas, hfnorm, lintegral_indicator_one hE]
  rw [← hEval, hsubtract]
  calc
    ‖(∫ᵛ x, φ x ∂<•s) + ∫ᵛ x, f x - φ x ∂<•s‖ₑ
        ≤ (∫⁻ x, ‖φ x‖ₑ ∂ν) + ∫⁻ x, ‖f x - φ x‖ₑ ∂s.totalVariation :=
      (eNorm_add_le _ _).trans (add_le_add (h φ) (Radon.R2_enorm_integral_le s _))
    _ ≤ ν E + ε := by
      refine (add_le_add hφν le_rfl).trans ?_
      rw [add_assoc, add_comm (∫⁻ x, ‖f x - φ x‖ₑ ∂ν)]
      exact add_le_add le_rfl hgApprox

/-- A vague subsequential limit of the variations dominates the limiting variation.
The mass bound in the opposite direction then identifies the two measures. -/
private theorem variation_eq_of_vague_limit (s : ℕ → SignedMeasure X) (t : SignedMeasure X)
    (ν : Measure X) [IsLocallyFiniteMeasure ν]
    (hs : ∀ φ : C_c(X, ℝ), Tendsto (fun j => ∫ᵛ x, φ x ∂<•(s j)) atTop
      (𝓝 (∫ᵛ x, φ x ∂<•t)))
    (hv : ∀ φ : C_c(X, ℝ), Tendsto (fun j => ∫ x, φ x ∂(s j).totalVariation) atTop
      (𝓝 (∫ x, φ x ∂ν)))
    (hm : Tendsto (fun j => (s j).totalVariation Set.univ) atTop
      (𝓝 (t.totalVariation Set.univ))) : ν = t.totalVariation := by
  have hmass : ν Set.univ ≤ t.totalVariation Set.univ :=
    (Radon.open_le_liminf_of_vague hv isOpen_univ).trans_eq hm.liminf_eq
  have : IsFiniteMeasure ν := ⟨hmass.trans_lt (measure_lt_top _ _)⟩
  have hdom : t.totalVariation ≤ ν := by
    apply variation_le_of_compact_tests
    intro φ
    let ψ : C_c(X, ℝ) :=
      ⟨⟨fun x => |φ x|, φ.continuous.abs⟩,
        HasCompactSupport.comp_left (g := abs) φ.hasCompactSupport (abs_zero)⟩
    have hψ (μ : Measure X) [IsLocallyFiniteMeasure μ] :
        ENNReal.ofReal (∫ x, ψ x ∂μ) = ∫⁻ x, ‖φ x‖ₑ ∂μ := by
      rw [ofReal_integral_eq_lintegral_ofReal ψ.integrable
        (Eventually.of_forall fun x => abs_nonneg (φ x))]
      simp only [← ofReal_norm, Real.norm_eq_abs]
      rfl
    rw [← hψ ν]
    refine le_of_tendsto_of_tendsto (continuous_eNorm.tendsto _ |>.comp (hs φ))
      (ENNReal.continuous_ofReal.tendsto _ |>.comp (hv ψ)) ?_
    exact Eventually.of_forall fun j => (Radon.R2_enorm_integral_le (s j) _).trans_eq
      (hψ (s j).totalVariation).symm
  exact (Measure.eq_of_le_of_measure_univ_eq hdom (le_antisymm (hdom _) hmass)).symm

/-- Every subsequence has a further subsequence with the prescribed vague variation
limit. This gives convergence against each compactly supported test along the whole sequence. -/
private theorem variation_vague_of_strict (s : ℕ → SignedMeasure X) (t : SignedMeasure X)
    (hs : ∀ φ : C_c(X, ℝ), Tendsto (fun j => ∫ᵛ x, φ x ∂<•(s j)) atTop
      (𝓝 (∫ᵛ x, φ x ∂<•t)))
    (hm : Tendsto (fun j => (s j).totalVariation Set.univ) atTop
      (𝓝 (t.totalVariation Set.univ))) :
    ∀ φ : C_c(X, ℝ), Tendsto (fun j => ∫ x, φ x ∂(s j).totalVariation) atTop
      (𝓝 (∫ x, φ x ∂t.totalVariation)) := by
  have hmNN := (ENNReal.tendsto_toNNReal (measure_ne_top _ _)).comp hm
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hmNN).bddAbove
  have hbound (j : ℕ) : (s j).totalVariation Set.univ ≤ (C : ENNReal) := by
    rw [← ENNReal.coe_toNNReal (measure_ne_top ((s j).totalVariation) Set.univ)]
    exact ENNReal.coe_le_coe.mpr (hC ⟨j, rfl⟩)
  intro φ
  apply tendsto_of_subseq_tendsto
  intro ns hns
  let v (j : ℕ) : Radon.LocalSigned X :=
    ⟨(s (ns j)).totalVariation, 0, inferInstance, inferInstance, by simp⟩
  obtain ⟨k, ν, hk, hv, hν⟩ := Radon.exists_subseq_vague v
    (fun K _ => ⟨C, fun j => by
      change (s (ns j)).totalVariation K + (0 : Measure X) K ≤ _
      simpa using (measure_mono (Set.subset_univ K)).trans (hbound (ns j))⟩)
  have := ν.pos_lf
  have hν0 : ν.neg = 0 := hν (fun _ => rfl)
  have hVague (ψ : C_c(X, ℝ)) :
      Tendsto (fun j => ∫ x, ψ x ∂(s (ns (k j))).totalVariation) atTop
        (𝓝 (∫ x, ψ x ∂ν.pos)) := by
    simpa [v, hν0] using hv ψ
  have hnk := hns.comp hk.tendsto_atTop
  have hEq := variation_eq_of_vague_limit (s ∘ ns ∘ k) t ν.pos
    (fun ψ => (hs ψ).comp hnk) hVague (hm.comp hnk)
  exact ⟨k, hEq ▸ hVague φ⟩

end Variation

section Jordan

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The sum and difference of the integrals of the Jordan parts give the variation
integral and the signed integral, respectively. -/
private theorem jordan_integrals (s : SignedMeasure X) (φ : X →ᵇ ℝ) :
    (∫ x, φ x ∂s.totalVariation) =
      (∫ x, φ x ∂s.toJordanDecomposition.posPart) +
        (∫ x, φ x ∂s.toJordanDecomposition.negPart) ∧
    (∫ᵛ x, φ x ∂<•s) =
      (∫ x, φ x ∂s.toJordanDecomposition.posPart) -
        (∫ x, φ x ∂s.toJordanDecomposition.negPart) := by
  constructor
  · exact integral_add_measure (φ.integrable _) (φ.integrable _)
  · conv_lhs => rw [← s.toSignedMeasure_toJordanDecomposition, JordanDecomposition.toSignedMeasure]
    rw [VectorMeasure.integral_sub_vectorMeasure, VectorMeasure.integral_toSignedMeasure,
      VectorMeasure.integral_toSignedMeasure]
    all_goals
      rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
      exact φ.integrable _

private theorem signs_of_narrow_integrals (s : ℕ → SignedMeasure X) (t : SignedMeasure X)
    (hv : ∀ φ : X →ᵇ ℝ, Tendsto (fun j => ∫ x, φ x ∂(s j).totalVariation) atTop
      (𝓝 (∫ x, φ x ∂t.totalVariation)))
    (hs : ∀ φ : X →ᵇ ℝ, Tendsto (fun j => ∫ᵛ x, φ x ∂<•(s j)) atTop
      (𝓝 (∫ᵛ x, φ x ∂<•t))) :
    (∀ φ : X →ᵇ ℝ, Tendsto (fun j => ∫ x, φ x ∂(s j).toJordanDecomposition.posPart)
      atTop (𝓝 (∫ x, φ x ∂t.toJordanDecomposition.posPart))) ∧
    (∀ φ : X →ᵇ ℝ, Tendsto (fun j => ∫ x, φ x ∂(s j).toJordanDecomposition.negPart)
      atTop (𝓝 (∫ x, φ x ∂t.toJordanDecomposition.negPart))) := by
  constructor <;> intro φ
  · have h (u : SignedMeasure X) :
        ((∫ x, φ x ∂u.totalVariation) + (∫ᵛ x, φ x ∂<•u)) / 2 =
          ∫ x, φ x ∂u.toJordanDecomposition.posPart := by
      rw [(jordan_integrals u φ).1, (jordan_integrals u φ).2]
      ring
    simpa only [h] using ((hv φ).add (hs φ)).div_const (2 : ℝ)
  · have h (u : SignedMeasure X) :
        ((∫ x, φ x ∂u.totalVariation) - (∫ᵛ x, φ x ∂<•u)) / 2 =
          ∫ x, φ x ∂u.toJordanDecomposition.negPart := by
      rw [(jordan_integrals u φ).1, (jordan_integrals u φ).2]
      ring
    simpa only [h] using ((hv φ).sub (hs φ)).div_const (2 : ℝ)

end Jordan

/-- `lem:strict#sign-limits`: strict signed
convergence implies narrow convergence of both Jordan parts on the carrier. -/
theorem lem_strict.sign_limits {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (μs : ℕ → SignedMeasure ↥(P.carrier Ω)) (μ : SignedMeasure ↥(P.carrier Ω))
    (hstrict : IsStrictlyConvergent P Ω hΩb μs μ) :
    (∀ φ : ↥(P.carrier Ω) →ᵇ ℝ,
      Tendsto (fun j => ∫ x, φ x ∂(μs j).toJordanDecomposition.posPart) atTop
        (𝓝 (∫ x, φ x ∂μ.toJordanDecomposition.posPart))) ∧
    (∀ φ : ↥(P.carrier Ω) →ᵇ ℝ,
      Tendsto (fun j => ∫ x, φ x ∂(μs j).toJordanDecomposition.negPart) atTop
        (𝓝 (∫ x, φ x ∂μ.toJordanDecomposition.negPart))) := by
  cases P with
  | dirichlet =>
    have : LocallyCompactSpace ↥(Problem.dirichlet.carrier Ω) :=
      Ω.isOpen.locallyCompactSpace
    obtain ⟨hs, hm⟩ := hstrict
    let vs (j : ℕ) : FiniteMeasure ↥(Problem.dirichlet.carrier Ω) :=
      ⟨(μs j).totalVariation, inferInstance⟩
    let v : FiniteMeasure ↥(Problem.dirichlet.carrier Ω) :=
      ⟨μ.totalVariation, inferInstance⟩
    obtain ⟨hn, ht⟩ := lem_strict.positive_tightness Ω vs v
      (variation_vague_of_strict μs μ hs hm) hm
    exact signs_of_narrow_integrals μs μ hn (lem_strict.signed_tightness_limit Ω μs μ hs ht)
  | neumann =>
    have : CompactSpace ↥(Problem.neumann.carrier Ω) :=
      isCompact_iff_compactSpace.mp
        (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩb.closure)
    obtain ⟨hs, hm⟩ := hstrict
    have hv := variation_vague_of_strict μs μ (fun φ => hs φ.toContinuousMap) hm
    refine signs_of_narrow_integrals μs μ (fun φ => ?_) (fun φ => hs φ.toContinuousMap)
    exact hv ⟨φ.toContinuousMap, HasCompactSupport.of_compactSpace _⟩

end PLaplace.Paper

end
