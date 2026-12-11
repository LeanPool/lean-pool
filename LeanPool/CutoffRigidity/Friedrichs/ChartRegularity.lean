/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Adapts DiffChart6, using the existing interior regularity and gluing theorems.

module

public import LeanPool.CutoffRigidity.Friedrichs.ChartWeakEquation
public import LeanPool.CutoffRigidity.EllipticRegularity.WeightedEquation
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Regularity of solutions of the closed Friedrichs equation -/

public section

open Bundle Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace CutoffRigidity.Riemann.Diff

open CutCur

variable (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [MeasurableSpace M] [BorelSpace M]
  {V : M → ℝ} (hV : MSmooth F V) {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : IsWeightedVolume F μ V)

include hV in
omit [MeasurableSpace F] [BorelSpace F] [MeasurableSpace M] [BorelSpace M] in
/-- The weighted volume density is smooth on the preferred chart target. -/
theorem smooth_density (center : M) :
    ContDiffOn ℝ ∞ (weightedChartDensity F V center) (chartAt F center).target := by
  let chart := chartAt F center
  have hext : (extChartAt 𝓘(ℝ, F) center).target = chart.target := by
    simp [chart, extChartAt, OpenPartialHomeomorph.extend]
  have hinv : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ chart.symm chart.target := by
    rw [← hext]
    exact contMDiffOn_extChartAt_symm center
  let b := stdOrthonormalBasis ℝ F
  let gram (x : F) :=
    Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) chart.symm x (b i))
  have hgram (i j) : ContDiffOn ℝ ∞ (fun x ↦ gram x i j) chart.target := by
    simpa only [gram, Matrix.gram_apply] using
      hinv.contDiffOn_inner_mfderiv (m := ∞) (by simp) chart.open_target (b i) (b j)
  have hidentity (x : F) : chartVolumeDensity F center x = Real.sqrt (gram x).det := by
    rw [chartVolumeDensity_eq_jacobian, TauCeti.riemannianJacobian_eq_sqrt_det_gram]
    rfl
  have hdet : ContDiffOn ℝ ∞ (fun x ↦ (gram x).det) chart.target :=
    ContDiffOn.matrix_det hgram
  have hd : ContDiffOn ℝ ∞ (chartVolumeDensity F center) chart.target := by
    refine (hdet.sqrt (fun x hx ↦ ?_)).congr (fun x _ ↦ hidentity x)
    exact ne_of_gt (Real.sqrt_pos.mp (hidentity x ▸ chartVolumeDensity_pos F center hx))
  exact (contDiffOn_chartCoord F center hV).neg.exp.mul hd

section Coordinate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

private theorem locL2_locallyIntegrableOn {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : LocL2 Ω u) :
    LocallyIntegrableOn u Ω :=
  (locallyIntegrableOn_iff (μ := volume) hΩ.isLocallyClosed).mpr
    (fun K hsub hK ↦ by
      let : IsFiniteMeasure ((volume : Measure E).restrict K) :=
        isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
      exact (hu K hK hsub).integrable one_le_two)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem coordinate_pairing (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E)
    (u v : E) :
    ∑ i, ∑ j, inner ℝ (A (b j)) (b i) * inner ℝ u (b j) * inner ℝ v (b i) =
      inner ℝ (A u) v := by
  conv_rhs => rw [← b.sum_repr' u, ← b.sum_repr' v]
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm (b j) u, real_inner_comm (b i) v]
  ac_rfl

private theorem coordinate_weighted_equation (b : OrthonormalBasis ι ℝ E)
    {Ω : Set E} (hΩ : IsOpen Ω) {A : E → E →L[ℝ] E} {ρ u g : E → ℝ} {G : E → E}
    {lam : ℝ} (hA : ContinuousOn A Ω) (hρ : ContinuousOn ρ Ω)
    (hG : ∀ j, LocallyIntegrableOn (fun x ↦ inner ℝ (G x) (b j)) Ω)
    (hweak : ∀ ψ, IsTest Ω ψ →
      (∫ x in Ω, inner ℝ (ρ x • A x (G x)) (gradient ψ x)) +
        lam * (∫ x in Ω, ρ x * (u x * ψ x)) = ∫ x in Ω, ρ x * (g x * ψ x)) :
    WeightedWeakEquation b Ω (fun i j x ↦ inner ℝ (A x (b j)) (b i)) ρ lam g u
      (fun j x ↦ inner ℝ (G x) (b j)) := by
  classical
  intro ψ hψ
  have hpd (i : ι) : Continuous (pd (b i) ψ) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hz (i : ι) {x : E} (hx : x ∉ tsupport ψ) : pd (b i) ψ x = 0 := by
    unfold pd
    rw [(notMem_tsupport_iff_eventuallyEq.1 hx).fderiv_eq]
    simp
  let term (i j : ι) (x : E) :=
    inner ℝ (A x (b j)) (b i) * inner ℝ (G x) (b j) * pd (b i) ψ x * ρ x
  have hterm (i j : ι) : Integrable (term i j) volume := by
    have hc : ContinuousOn (fun x ↦ inner ℝ (A x (b j)) (b i) * pd (b i) ψ x * ρ x)
        (tsupport ψ) :=
      ((((hA.clm_apply continuousOn_const).inner continuousOn_const).mul
        (hpd i).continuousOn).mul hρ).mono hψ.2.2
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) ?_).1 ?_
    · exact fun x hx ↦ by_contra fun hn ↦ hx (by simp [term, hz i hn])
    have hi := (hG j).integrableOn_compact_subset hψ.2.2 hψ.2.1
    convert hi.mul_continuousOn hc hψ.2.1 using 1
    ext x
    dsimp [term]
    ac_rfl
  have hfirst :
      (∑ i, ∑ j, ∫ x, term i j x) =
        ∫ x in Ω, inner ℝ (ρ x • A x (G x)) (gradient ψ x) := by
    calc
      _ = ∑ i, ∫ x, ∑ j, term i j x :=
        Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hterm i j).symm
      _ = ∫ x, ∑ i, ∑ j, term i j x :=
        (integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm i j).symm
      _ = ∫ x in Ω, ∑ i, ∑ j, term i j x := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ ?_)
        have hzero (i : ι) := hz i (x := x) (fun ht ↦ hx (hψ.2.2 ht))
        simp [term, hzero]
      _ = _ := by
        apply setIntegral_congr_fun hΩ.measurableSet
        intro x _
        have hgradient (i : ι) : inner ℝ (gradient ψ x) (b i) = pd (b i) ψ x :=
          InnerProductSpace.toDual_symm_apply
        simp only [term, ← hgradient, real_inner_smul_left]
        rw [mul_comm (ρ x), ← coordinate_pairing b (A x) (G x) (gradient ψ x)]
        simp only [Finset.sum_mul]
  change (∑ i, ∑ j, ∫ x, term i j x) + _ = _
  rw [hfirst]
  have htail (f : E → ℝ) : (∫ x, f x * ψ x * ρ x) = ∫ x in Ω, ρ x * (f x * ψ x) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simp_rw [mul_comm (ρ _) (_ * _)]
    · intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hx (hψ.2.2 ht)), mul_zero, mul_zero]
  rw [htail u, htail g]
  exact hweak ψ hψ

end Coordinate

include hV hμ in
/-- The Friedrichs equation gives local H¹ data and an elliptic weighted equation in each chart. -/
theorem chart_regular_data {u : M →₂[μ] ℝ} (hu : u ∈ (diffFormData F hV hμ).Q)
    {lam : ℝ} (g : M →₂[μ] ℝ) (representative : M → ℝ) (hmeasurable : Measurable representative)
    (hrep : (g : M → ℝ) =ᵐ[μ] representative)
    (hweak : ∀ φ : (diffFormData F hV hμ).Q,
      (diffFormData F hV hμ).E ⟨u, hu⟩ φ + lam * inner ℝ u (φ : M →₂[μ] ℝ) =
        inner ℝ g (φ : M →₂[μ] ℝ)) (center : M) :
    let b := stdOrthonormalBasis ℝ F
    let Ω := (chartAt F center).target
    let A := fun i j x ↦ inner ℝ (chartCoeff F center x (b j)) (b i)
    ∃ du,
      LocH1 b Ω ((u : M → ℝ) ∘ (chartAt F center).symm) du ∧
      WeightedWeakEquation b Ω A (weightedChartDensity F V center) lam
        (representative ∘ (chartAt F center).symm) ((u : M → ℝ) ∘ (chartAt F center).symm) du ∧
      (∀ i j, ContDiffOn ℝ ∞ (A i j) Ω) ∧
      (∀ x ∈ Ω, ∃ c > 0, ∀ ξ : Fin (Module.finrank ℝ F) → ℝ,
        c * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, A i j x * ξ j * ξ i) := by
  classical
  obtain ⟨G, hgradient, hequation⟩ :=
    chart_weak_equation F hV hμ center hu g representative hmeasurable hrep hweak
  let b := stdOrthonormalBasis ℝ F
  let Ω := (chartAt F center).target
  let uChart := (u : M → ℝ) ∘ (chartAt F center).symm
  have hvalue : LocL2 Ω uChart := locL2_chart F hV hμ u center
  have hgrad (i : Fin (Module.finrank ℝ F)) : LocL2 Ω (fun x ↦ inner ℝ (G x) (b i)) := by
    intro K hK hKO
    exact (memLp_chartNu_restrict F center (Lp.memLp G) hK hKO hV.continuous).inner_const _
  have hSobolev : LocH1 b Ω uChart (fun i x ↦ inner ℝ (G x) (b i)) :=
    ⟨hvalue, hgrad, fun i ↦ ⟨locL2_locallyIntegrableOn (chartAt F center).open_target hvalue,
      locL2_locallyIntegrableOn (chartAt F center).open_target (hgrad i),
      fun ψ hψ ↦ hgradient hψ.1 hψ.2.1 hψ.2.2 (b i)⟩⟩
  have hcoeff := contDiffOn_chartCoeff F center
  refine ⟨_, hSobolev, ?_, ?_, ?_⟩
  · exact coordinate_weighted_equation b (chartAt F center).open_target hcoeff.continuousOn
      (smooth_density F hV center).continuousOn (fun i ↦ (hSobolev.wd i).2.1)
      (fun ψ hψ ↦ hequation hψ.1 hψ.2.1 hψ.2.2)
  · exact fun i j ↦
      (hcoeff.clm_apply (contDiffOn_const (c := b j))).inner ℝ (contDiffOn_const (c := b i))
  · intro x hx
    have hx' : x ∈ (extChartAt 𝓘(ℝ, F) center).target := by
      simpa [Ω, extChartAt, OpenPartialHomeomorph.extend] using hx
    obtain ⟨c, hc, hell⟩ := exists_chartCoeff_elliptic F center hx'
    refine ⟨c, hc, fun ξ ↦ ?_⟩
    let v : F := ∑ i, ξ i • b i
    have hv (i) : inner ℝ v (b i) = ξ i := by
      rw [real_inner_comm]
      simp [v, b.orthonormal.inner_right_fintype]
    have hnorm : ‖v‖ ^ 2 = ∑ i, ξ i ^ 2 := by
      simpa only [hv] using (b.sum_sq_inner_left v).symm
    simpa only [← coordinate_pairing b _ v v, hnorm, hv] using hell v

include hV hμ in
/-- A solution of the closed Friedrichs equation with smooth forcing has a smooth representative
in each preferred chart. -/
theorem chart_regular {u : M →₂[μ] ℝ} (hu : u ∈ (diffFormData F hV hμ).Q)
    {lam : ℝ} (g : M →₂[μ] ℝ) (representative : M → ℝ) (hsmooth : MSmooth F representative)
    (hrep : (g : M → ℝ) =ᵐ[μ] representative)
    (hweak : ∀ φ : (diffFormData F hV hμ).Q,
      (diffFormData F hV hμ).E ⟨u, hu⟩ φ + lam * inner ℝ u (φ : M →₂[μ] ℝ) =
        inner ℝ g (φ : M →₂[μ] ℝ)) (center : M) :
    ∃ r : F → ℝ, ContDiffOn ℝ ∞ r (chartAt F center).target ∧
      ((u : M → ℝ) ∘ (chartAt F center).symm) =ᵐ[volume.restrict (chartAt F center).target] r := by
  obtain ⟨_, hSobolev, hequation, hcoeff, hell⟩ :=
    chart_regular_data F hV hμ hu g representative hsmooth.continuous.measurable hrep hweak center
  exact weak_solution_smooth (stdOrthonormalBasis ℝ F) (chartAt F center).open_target hcoeff hell
    (smooth_density F hV center) (fun _ hx ↦ weightedChartDensity_pos F V center hx) lam
    (contDiffOn_chartCoord F center hsmooth) hSobolev hequation

include hV hμ in
/-- Every closed-form solution with an almost-everywhere smooth right-hand side admits a
smooth version on the manifold. The shift parameter can be any real number. -/
theorem exists_smooth_of_friedrichs_weak_equation {u : M →₂[μ] ℝ}
    (hu : u ∈ (diffFormData F hV hμ).Q)
    {lam : ℝ} (g : M →₂[μ] ℝ) (representative : M → ℝ) (hsmooth : MSmooth F representative)
    (hrep : (g : M → ℝ) =ᵐ[μ] representative)
    (hweak : ∀ φ : (diffFormData F hV hμ).Q,
      (diffFormData F hV hμ).E ⟨u, hu⟩ φ + lam * inner ℝ u (φ : M →₂[μ] ℝ) =
        inner ℝ g (φ : M →₂[μ] ℝ)) :
    ∃ r : M → ℝ, MSmooth F r ∧ (u : M → ℝ) =ᵐ[μ] r :=
  exists_smooth_of_chart_smooth F hV hμ u
    (chart_regular F hV hμ hu g representative hsmooth hrep hweak)

end CutoffRigidity.Riemann.Diff
