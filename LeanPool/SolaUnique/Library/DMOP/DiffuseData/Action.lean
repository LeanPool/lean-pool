/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.DiffuseData.Diffuse
public import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.QE
public import LeanPool.SolaUnique.Library.Classical.SmoothMeasureApprox.Bounded
public import LeanPool.SolaUnique.Library.Capacity.Representative.Unique
public import LeanPool.SolaUnique.Library.Capacity.Representative.Existence
public import LeanPool.SolaUnique.Library.Sobolev.Weak.ZeroExtension
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Capacity.Outer.Null
public import LeanPool.SolaUnique.Library.Capacity.Representative.Subsequence
public import LeanPool.SolaUnique.Library.Classical.SmoothMeasureApprox.Load
public import LeanPool.SolaUnique.Library.Classical.SobolevDual.Gradient
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Dual
public import LeanPool.SolaUnique.Frozen.Measure.IsCapacitaryDecomposition
public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
public import LeanPool.SolaUnique.Library.Common.Sobolev.CarrierMeasures

/-!
# The bounded action of represented data on quasi continuous versions

On a bounded open `Ω ⊆ ℝⁿ`, `n ≥ 2`, `1 < p`, let `ν` be a finite signed measure on `Ω` with
`ν = f - div g` on smooth tests (`f ∈ L¹(Ω)`, `g ∈ Lᵖ'(Ω; ℝⁿ)`). For every essentially bounded
`w ∈ W^{1,p}_0(Ω)` and every quasi continuous version `wt` of `w` on `Ω`, `wt` is `ν`-integrable
and `∫ wt dν = ∫_Ω f w + ∫_Ω g · Dw`, with integrable integrands
`PLaplace.DMOP.integral_qc_of_representsLoad`.

* `ν` is diffuse by `diffuse_of_representsLoad`.
* `exists_bounded_smooth_approx` gives smooth tests `φ_j`, with classes `v_j → w` in
  `W^{1,p}_0(Ω)` and `|φ_j| ≤ M`. The values converge in `Lᵖ(Ω)`, so a subsequence converges a.e.
  on `Ω` (`MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae`).
* `exists_zeroExtension` gives the zero-extension isometry `Z`; `exists_preciseRep`
  gives a Borel quasi continuous representative `w₀` of `Z w`, and
  `exists_subseq_qe_tendsto` gives a further subsequence with `φ_j → w₀` quasi everywhere.
* The left side, for the Borel `w₀` first: integration against diffuse measures
(`tendsto_integral_of_bounded_qe`,
  `integral_eq_of_qe`) gives `∫ φ_j dν → ∫ w₀ dν` and the integrability of `w₀`. Then
  quasi-everywhere uniqueness
  (`qe_eq_of_ae_eq`) gives `w₀ = wt` q.e. on `Ω`, hence `|ν|`-a.e. by integration against diffuse
  measures
  (`ae_of_qe_of_diffuse`), so `wt` is `ν`-integrable with the same integral.
* The right side: `∫ f φ_j → ∫ f w` by dominated convergence (bound `M |f|`), and
  `∫ g · Dφ_j → ∫ g · Dw` by continuity of the Hölder pairing (`DD5_tendsto_integral_dot`,
  through `ContinuousLinearMap.lpPairing`). The test identity passes to the limit.
-/

public section

section DD5Helpers

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.DMOP

/-- Pairing with a fixed `g ∈ Lᵖ'` is continuous on `Lᵖ` vector fields: the integrand
`g · G` is integrable and `∫ g · G_j → ∫ g · G` when `G_j → G` in `Lᵖ`. -/
theorem DD5_tendsto_integral_dot {n : ℕ} {μ : Measure (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) μ)
    {G : ℕ → Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) μ}
    {G₀ : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) μ} (hG : Tendsto G atTop (𝓝 G₀)) :
    Integrable (fun x => dot (g x) (WithLp.ofLp (G₀ x))) μ ∧
      Tendsto (fun j => ∫ x, dot (g x) (WithLp.ofLp (G j x)) ∂μ) atTop
        (𝓝 (∫ x, dot (g x) (WithLp.ofLp (G₀ x)) ∂μ)) := by
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have : Fact (1 ≤ ENNReal.ofReal (p / (p - 1))) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal hpq.lt.le⟩
  have : ENNReal.HolderConjugate (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) :=
    hpq.ennrealOfReal
  let B : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
  have hB : ∀ a z, B a z = dot a (WithLp.ofLp z) := by
    intro a z
    simp [B, dot, PiLp.inner_apply, mul_comm]
  have hint : ∀ G' : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) μ,
      Integrable (fun x => dot (g x) (WithLp.ofLp (G' x))) μ := by
    intro G'
    have h := B.memLp_of_bilin 1 hg (Lp.memLp G')
    exact (memLp_one_iff_integrable.1 h).congr (Eventually.of_forall fun x => hB _ _)
  have hpair : ∀ G' : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) μ,
      B.lpPairing μ (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) (hg.toLp g) G' =
        ∫ x, dot (g x) (WithLp.ofLp (G' x)) ∂μ := by
    intro G'
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hB, hx]
  refine ⟨hint G₀, ?_⟩
  have h := ((B.lpPairing μ (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p)
    (hg.toLp g)).continuous.tendsto G₀).comp hG
  simpa only [Function.comp_def, hpair] using h

end PLaplace.DMOP

end DD5Helpers

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.DMOP

/-- For every representation `ν = f - div g` of a finite signed measure on the bounded open `Ω`
and every bounded `w ∈ W^{1,p}_0(Ω)`, each quasi continuous version `wt` of `w` on `Ω` is
`ν`-integrable and `∫ wt dν = ∫ f w dx + ∫ g · Dw dx`, with integrable integrands. -/
theorem integral_qc_of_representsLoad {n : ℕ} (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) {ν : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {f : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (h : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      ν.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      Integrable (fun x => f x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•ν =
        (∫ x in (Ω : Set (Fin n → ℝ)), f x * φ x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
    (w : SobolevSpace Ω p) (hw0 : w ∈ zeroTraceSubspace Ω p)
    (hw : MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (wt : (Fin n → ℝ) → ℝ) (hwt : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt)
    (hwtw : wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value) :
    ν.Integrable (fun x => wt (x : Fin n → ℝ)) ∧
      Integrable (fun x => f x * w.value x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (g x) (WithLp.ofLp (w.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ᵛ x, wt (x : Fin n → ℝ) ∂<•ν =
        (∫ x in (Ω : Set (Fin n → ℝ)), f x * w.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (w.grad x)) := by
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨hn0.ne'⟩
  -- step 1: `ν` is diffuse
  have hdiff := diffuse_of_representsLoad hn Ω hΩ p hp hf hg h
  -- step 2: bounded smooth approximants
  have hess : eLpNormEssSup (⇑w.value) (volume.restrict (Ω : Set (Fin n → ℝ))) < ⊤ := by
    have h2 := hw.eLpNorm_lt_top
    rwa [eLpNorm_exponent_top] at h2
    exact Lp.aestronglyMeasurable _
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.1 hess
  have hM : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |w.value x| ≤ (C : ℝ) := by
    filter_upwards [eventually_map.1 hC] with x hx
    rw [← Real.norm_eq_abs, ← coe_nnNorm]
    exact_mod_cast hx
  set w' : zeroTraceSubspace Ω p := ⟨w, hw0⟩ with hw'
  obtain ⟨φ, v, hY, hvw, hφM⟩ := exists_bounded_smooth_approx Ω hΩ hp w' C hM
  have hφt : ∀ j, ContDiff ℝ ∞ (φ j) ∧ HasCompactSupport (φ j) ∧
      tsupport (φ j) ⊆ (Ω : Set (Fin n → ℝ)) := fun j => (hY j).1
  -- step 3: an a.e. convergent subsequence on `Ω`
  have hval : Continuous fun z : SobolevSpace Ω p => z.value :=
    continuous_fst.comp ((WithLp.prod_continuous_ofLp _ _ _).comp continuous_subtype_val)
  have hgrad : Continuous fun z : SobolevSpace Ω p => z.grad :=
    continuous_snd.comp ((WithLp.prod_continuous_ofLp _ _ _).comp continuous_subtype_val)
  have hvS : Tendsto (fun j => (v j : SobolevSpace Ω p)) atTop (𝓝 w) :=
    (continuous_subtype_val.tendsto w').comp hvw
  obtain ⟨l, hl, hlae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ((hval.tendsto w).comp hvS)).exists_seq_tendsto_ae
  have hlae' : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun i => (v (l i) : SobolevSpace Ω p).value x) atTop (𝓝 (w.value x)) := hlae
  -- step 4: a further subsequence converging quasi everywhere to a Borel representative
  obtain ⟨Z, hZ⟩ := exists_zeroExtension Ω p
  have hZt : Tendsto (fun j => Z (v (l j))) atTop (𝓝 (Z w')) :=
    (Z.continuous.tendsto w').comp (hvw.comp hl.tendsto_atTop)
  obtain ⟨w₀, hw₀m, hw₀r, -⟩ := Capacity.exists_preciseRep hn0 hp (Z w')
  have haZ : ∀ j, IsQuasiContinuousRep p (Z (v (l j))) (φ (l j)) := fun j =>
    ⟨isQuasiContinuousOn_of_continuous hp _ (hφt (l j)).1.continuous,
      ((indicator_ae_eq_of_tsupport_subset Ω (hφt (l j)).2.2 (hY (l j)).2.1).symm.trans (hZ (v
          (l j))).1.symm)⟩
  obtain ⟨k, hk, hqe⟩ := Capacity.exists_subseq_qe_tendsto hn0 hp hZt hw₀r haZ
  -- step 5: the left side, first for `w₀` by integration against diffuse measures, then for `wt`
  have hSm : MeasurableSet (Problem.dirichlet.carrier Ω) := Ω.isOpen.measurableSet
  have hpolT : IsPolar p (Subtype.val '' {x : ↥(Problem.dirichlet.carrier Ω) |
      ¬ Tendsto (fun j => φ (l (k j)) x) atTop (𝓝 (w₀ x))}) := by
    refine isPolar_of_subset hqe ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨Set.mem_univ _, hx⟩
  have hB : IsPolar p (Subtype.val '' {x : ↥(Problem.dirichlet.carrier Ω) |
      ¬ (|w₀ x| ≤ (C : ℝ) ∧ ∀ j, |φ (l (k j)) x| ≤ (C : ℝ))}) := by
    refine isPolar_of_subset hpolT (Set.image_mono fun x hx ht => hx ?_)
    exact ⟨le_of_tendsto' ht.abs fun j => hφM _ _, fun j => hφM _ _⟩
  have ham : ∀ j, Measurable fun x : ↥(Problem.dirichlet.carrier Ω) => φ (l (k j)) x :=
    fun j => (hφt (l (k j))).1.continuous.measurable.comp measurable_subtype_coe
  have hbm : Measurable fun x : ↥(Problem.dirichlet.carrier Ω) => w₀ x :=
    hw₀m.comp measurable_subtype_coe
  have hI := Capacity.tendsto_integral_of_bounded_qe hp _ hSm ν hdiff ham hbm ⟨C, hB⟩ hpolT
  have hint₀ : Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => w₀ x) ν.totalVariation := by
    refine (Capacity.integral_eq_of_qe hp _ hSm ν hdiff hbm hbm ⟨C, ?_⟩ ?_).1
    · refine isPolar_of_subset hB (Set.image_mono fun x hx h' => hx ⟨h'.1, h'.1⟩)
    · refine isPolar_of_subset hB (Set.image_mono fun x hx => absurd rfl hx)
  have hw₀Ω : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) w₀ := fun ε hε => by
    obtain ⟨G, hG, hc, hcont⟩ := hw₀r.1 ε hε
    exact ⟨G, hG, hc, hcont.mono (Set.sdiff_subset_sdiff_left (Set.subset_univ _))⟩
  have hw₀ae : w₀ =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] wt := by
    have h1 : w₀ =ᵐ[volume] (Ω : Set (Fin n → ℝ)).indicator ⇑(w : SobolevSpace Ω p).value :=
      hw₀r.2.trans (hZ w').1
    filter_upwards [ae_restrict_of_ae h1, hwtw, ae_restrict_mem Ω.isOpen.measurableSet]
      with x h1 h2 h3
    rw [h1, Set.indicator_of_mem h3, h2]
  have hPR2 := Capacity.qe_eq_of_ae_eq hp Ω hw₀Ω hwt hw₀ae
  have hqe2 : IsPolar p (Subtype.val '' {x : ↥(Problem.dirichlet.carrier Ω) |
      ¬ w₀ x = wt x}) := by
    refine isPolar_of_subset hPR2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.2, hx⟩
  have hae : ∀ᵐ x : ↥(Problem.dirichlet.carrier Ω) ∂ν.totalVariation, w₀ x = wt x :=
    Capacity.ae_of_qe_of_diffuse hp _ hSm hdiff hqe2
  have hv : ν.variation = ν.totalVariation := (SignedMeasure.totalVariation_eq_variation ν).symm
  have hνint : ν.Integrable (fun x => wt (x : Fin n → ℝ)) := by
    change Integrable _ ν.variation
    rw [hv]
    exact hint₀.congr hae
  have hνeq : ∫ᵛ x, wt (x : Fin n → ℝ) ∂<•ν = ∫ᵛ x, w₀ x ∂<•ν := by
    apply VectorMeasure.integral_congr_ae
    rw [hv]
    exact hae.mono fun x hx => hx.symm
  -- step 6: the right side
  have hlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => φ (l (k j)) x) atTop (𝓝 (w.value x)) := by
    filter_upwards [hlae', ae_all_iff.2 fun j => (hY j).2.1] with x hx hφx
    exact (hx.comp hk.tendsto_atTop).congr fun j => hφx (l (k j))
  have hfw : Integrable (fun x => f x * w.value x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hf.mul_of_top_left hw
  have hfT : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), f x * φ (l (k j)) x) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), f x * w.value x)) :=
    tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * C)
      (fun j => hf.aestronglyMeasurable.mul
        (hφt (l (k j))).1.continuous.aestronglyMeasurable)
      (hf.norm.mul_const _)
      (fun j => Eventually.of_forall fun x => by
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Real.norm_eq_abs]
        exact hφM _ _)
      (hlim.mono fun x hx => hx.const_mul (f x))
  have hGt : Tendsto (fun j => (v (l (k j)) : SobolevSpace Ω p).grad) atTop (𝓝 w.grad) :=
    (hgrad.tendsto w).comp (hvS.comp (hl.comp hk).tendsto_atTop)
  obtain ⟨hgw, hgT⟩ := DD5_tendsto_integral_dot hp hg hGt
  have hgT' : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      dot (g x) (fun i => fderiv ℝ (φ (l (k j))) x (Pi.single i 1))) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (w.grad x)))) := by
    refine hgT.congr fun j => integral_congr_ae ?_
    filter_upwards [(hY (l (k j))).2.2] with x hx
    rw [hx]
  have hR := hfT.add hgT'
  have hL : Tendsto (fun j => ∫ᵛ x, φ (l (k j)) (x : Fin n → ℝ) ∂<•ν) atTop
      (𝓝 ((∫ x in (Ω : Set (Fin n → ℝ)), f x * w.value x) +
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (w.grad x)))) := by
    refine hR.congr fun j => ?_
    obtain ⟨h1, h2, h3⟩ := hφt (l (k j))
    exact ((h _ h1 h2 h3).2.2.2).symm
  refine ⟨hνint, hfw, hgw, ?_⟩
  rw [hνeq]
  exact tendsto_nhds_unique hI hL

end PLaplace.DMOP

end
