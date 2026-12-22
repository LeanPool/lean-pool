/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Measure
public import LeanPool.LiYau.Form.HeatApprox

/-! # Carré du champ on the full horizontal graph -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
open FormData.IsDirichlet
variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] (D : HasAdjoints μ V)
local notation "hV" => dirichlet μ V D
variable [SigmaFinite μ]
local notation "dV" => dominant D


open FormData

theorem gamma_core (a : Space μ V) (m : a.val ∈ core μ V) :
    ∀ᵐ x ∂μ, (hV).formGamma dV a x = ∑ i, (read μ V (some i) a x)^2 := by
  obtain ⟨f,c,k,r⟩ := m
  let v : (form μ V).coreSpace := ⟨⟨⟨f,c.continuous⟩,k⟩,a,r none⟩
  have e : (hV).coreLift v = a := (hV).rep_unique ((hV).coreLift_ae v) (r none)
  have p := (hV).formGamma_core dV v
  rw [e] at p
  apply p.trans
  unfold gammaCore
  rw [measure_eq D v c]
  have i := (horizontalPair_continuous V c c).measurable
  have t (j : ι) : ⇑(read μ V (some j) a) =ᵐ[μ] horizontal (V j) f := r _
  filter_upwards [Measure.rnDeriv_withDensity₀ μ i.aemeasurable.ennreal_ofReal,
    ae_all_iff.mpr t] with x hx hy
  change ((μ.withDensity fun x => ENNReal.ofReal (horizontalPair V f f x)).rnDeriv μ x).toReal = _
  rw [hx,ENNReal.toReal_ofReal (horizontalPair_nonneg _ _ _)]
  exact Finset.sum_congr rfl fun j _ => by rw [hy,sq]

theorem gamma (a : Space μ V) :
    ∀ᵐ x ∂μ, (hV).formGamma dV a x = ∑ i, (read μ V (some i) a x)^2 := by
  have j (b : Space μ V) (i : ι) :
      Integrable (fun x => (read μ V (some i) b x)^2) μ := (Lp.memLp _).integrable_sq
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => ((hV).formGamma_integrable dV _).integrableOn)
    (fun _ _ _ => (integrable_finsetSum _ fun i _ => j a i).integrableOn) ?_
  intro S s _
  have e (b : Space μ V) :
      (∫ x in S, ∑ i, (read μ V (some i) b x)^2 ∂μ) =
      ∑ i, ‖cutL2 s (read μ V (some i) b)‖^2 := by
    rw [integral_finsetSum _ fun i _ => (j b i).integrableOn]
    apply Finset.sum_congr rfl
    intro i _
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_subtype_comap s]
    apply integral_congr_ae
    filter_upwards [cutL2_ae s (read μ V (some i) b)] with x hx
    rw [hx,Real.inner_apply,sq]
  have C : Continuous (fun b => ∫ x in S, ∑ i, (read μ V (some i) b x)^2 ∂μ) := by
    simp_rw [e]
    exact continuous_finsetSum _ fun i _ =>
      ((cutL2 s).continuous.comp (read μ V (some i)).continuous).norm.pow 2
  obtain ⟨u,m,t⟩ := seq a
  apply tendsto_nhds_unique_of_eventuallyEq
    ((((hV).formGamma_set_continuous dV s).tendsto a).comp t) ((C.tendsto a).comp t)
  exact Eventually.of_forall fun n => integral_congr_ae (ae_restrict_of_ae (gamma_core D _ (m n)))

end VectorForm
end
end LiYau
