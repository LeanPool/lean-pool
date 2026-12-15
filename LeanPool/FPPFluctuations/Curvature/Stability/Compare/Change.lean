/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Fresh
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.Config
import LeanPool.FPPFluctuations.Curvature.Natural.Coupling.Conditioning
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Outside
import Mathlib.MeasureTheory.Measure.Real

/-! A single local downward conditioning tested inside a larger conditioning fibre. -/

public section

namespace FPPCurvature

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

theorem compare_refill_change {F : Measure ℝ≥0}
    {S K : Set (Edge 1)} (hKS : K ⊆ S) {C : ℝ≥0∞}
    (T : LocalChange (fun _ : Edge 1 => F) K C) (hread : T.ReadsOutside Kᶜ)
    (x ξ : Config 1) (u : Fresh) :
    refill S x (T.toFun (ξ, u)) = T.toFun (refill S x ξ, u) := by
  funext i
  by_cases hi : i ∈ K
  · rw [refill_apply_of_mem _ _ (hKS hi)]
    exact hread (ξ, u) (refill S x ξ, u) rfl (fun j hj => (refill_apply_of_mem x ξ (hKS (not_not.mp
      hj))).symm) i hi
  · rw [T.apply_of_notMem (refill S x ξ, u) i hi]
    have h := T.apply_of_notMem (ξ, u) i hi
    by_cases hS : i ∈ S
    · simpa only [refill_apply_of_mem _ _ hS] using h
    · simp only [refill_apply_of_notMem _ _ hS]

/-- Every input in the test set crosses the threshold under this conditioning,
and inputs already below the threshold stay below it. The estimate uses the
exact law of the coupling in the fibre. -/
theorem compare_test_measure_le {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (S : Set (Edge 1)) (K : Finset (Edge 1)) (hKS : (↑K : Set (Edge 1)) ⊆ S)
    (x : Config 1) (E H A : Set (Config 1))
    (hE : MeasurableSet E) (hH : MeasurableSet H) (hA : MeasurableSet A)
    (hloc : IsDeterminedOutside (↑K : Set (Edge 1))ᶜ E) (hlower : IsLowerSet E)
    (hdis : Disjoint A H)
    (J : Config 1 → Prop)
    (hJ : ∀ᵐ ξ ∂(Measure.infinitePi fun _ : Edge 1 => F), J (refill S x ξ))
    (hdown : ∀ ξ ζ : Config 1, (∀ e ∉ S, ξ e = ζ e) → ζ ≤ ξ →
      J ξ → J ζ → ξ ∈ H ∨ (ξ ∈ A ∧ ζ ∈ E) → ζ ∈ H)
    (hp : 0 < (Measure.infinitePi fun _ : Edge 1 => F) E) :
    let M := Measure.infinitePi fun _ : Edge 1 => F
    (condOutside (fun _ : Edge 1 => F) S A x).toReal ≤
      M.real (E ∩ (refill S x) ⁻¹' H) / M.real E -
        (condOutside (fun _ : Edge 1 => F) S H x).toReal := by
  let M := Measure.infinitePi fun _ : Edge 1 => F
  have : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  let N := M.prod freshLaw
  have : IsProbabilityMeasure N := inferInstanceAs (IsProbabilityMeasure (M.prod freshLaw))
  let r := refill S x
  have hr : Measurable r := (measurable_refill S).comp measurable_prodMk_left
  obtain ⟨T, hd, hread, hmap⟩ :=
    exists_decreasing_localChange_cond F K E hE hloc hlower hp
  change N.map T.toFun = (M E)⁻¹ • M.restrict E at hmap
  have hac : N.map T.toFun ≪ M := by
    rw [hmap]
    intro A hA₀
    rw [smul_apply, (Measure.absolutelyContinuous_of_le M.restrict_le_self) hA₀, smul_zero]
  have hJE : ∀ᵐ ξ ∂N.map T.toFun, J (r ξ) ∧ ξ ∈ E :=
    (show ∀ᵐ ξ ∂N.map T.toFun, J (r ξ) from hac.ae_le hJ).and (by
      rw [hmap]
      exact Measure.ae_smul_measure (ae_restrict_mem hE) _)
  have he := ae_of_ae_map T.measurable_toFun.aemeasurable hJE
  have ho : ∀ᵐ q ∂N, J (r q.1) :=
    ae_of_ae_map measurable_fst.aemeasurable (by
      change ∀ᵐ ξ ∂(M.prod freshLaw).map Prod.fst, J (r ξ)
      rwa [Measure.map_fst_prod, measure_univ, one_smul])
  have hsub : (fun q : Config 1 × Fresh => r q.1) ⁻¹' (A ∪ H) ≤ᵐ[N]
      T.toFun ⁻¹' (r ⁻¹' H) := by
    filter_upwards [ho, he] with q hj hje
    intro hq
    have hrel := compare_refill_change hKS T hread x q.1 q.2
    have hra (e) (he : e ∉ S) : r q.1 e = r (T.toFun q) e := by
      simp only [r, refill_apply_of_notMem _ _ he]
    have hle : r (T.toFun q) ≤ r q.1 := by
      obtain ⟨ξ, u⟩ := q
      change refill S x (T.toFun (ξ, u)) ≤ refill S x ξ
      rw [hrel]
      exact hd (r ξ, u)
    have hmem : r (T.toFun q) ∈ E :=
      (hloc _ _ (fun e he => refill_apply_of_mem _ _ (hKS (not_not.mp he)))).mpr hje.2
    exact hdown _ _ hra hle hj hje.1 (hq.elim (fun h => Or.inr ⟨h, hmem⟩) Or.inl)
  have hle := measure_mono_ae hsub
  have hm₁ : N.map (fun q : Config 1 × Fresh => r q.1) = M.map r := by
    rw [show (fun q : Config 1 × Fresh => r q.1) = r ∘ Prod.fst from rfl,
      ← Measure.map_map hr measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hmap₁ := Measure.map_apply (μ := N)
    (show Measurable (fun q : Config 1 × Fresh => r q.1) from hr.comp measurable_fst) (hA.union hH)
  rw [← hmap₁, hm₁,
    Measure.map_apply hr (hA.union hH), ← Measure.map_apply T.measurable_toFun (hr hH),
    hmap, smul_apply, Measure.restrict_apply (hr hH), smul_eq_mul] at hle
  have hsplit : r ⁻¹' (A ∪ H) = (r ⁻¹' A) ∪ (r ⁻¹' H) := rfl
  rw [hsplit, measure_union (hdis.preimage r) (hr hH), inter_comm] at hle
  have hreal := ENNReal.toReal_mono (by
    apply ENNReal.mul_ne_top
    · exact ENNReal.inv_ne_top.mpr hp.ne'
    · exact measure_ne_top M _) hle
  change (M (r ⁻¹' A) + M (r ⁻¹' H)).toReal ≤ _ at hreal
  rw [ENNReal.toReal_add (measure_ne_top M _) (measure_ne_top M _),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← div_eq_inv_mul] at hreal
  exact le_sub_iff_add_le.mpr hreal

end FPPCurvature
