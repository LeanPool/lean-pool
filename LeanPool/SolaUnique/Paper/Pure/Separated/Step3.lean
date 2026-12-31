/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.Separated.Prelude
public import LeanPool.SolaUnique.Paper.Pure.BdryE
public import LeanPool.SolaUnique.Paper.Prelim.Chain
public import LeanPool.SolaUnique.Paper.Pure.Separation.Neighborhoods.Spec
public import LeanPool.SolaUnique.Library.Common.Flux
public import LeanPool.SolaUnique.Library.Common.Potential.WeakGradientProduct
public import LeanPool.SolaUnique.Library.Common.Sobolev.DomainRestriction
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.ZeroTrace
public import LeanPool.SolaUnique.Library.Sobolev.Product.ZeroMultiplier
public import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! # Separated: Step3 -/

public section

open Filter MeasureTheory Topology
open scoped ContDiff

namespace PLaplace.Paper.propSeparated

private theorem continuous_distanceToCarriers {n : ℕ} {P : Problem}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} (K : Fin 4 → Set ↥(P.carrier Ω)) :
    Continuous (distanceToCarriers K) := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let C : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i, (fun y : ↥(P.carrier Ω) => e y) '' K i
  have he (x : Fin n → ℝ) (y : ↥(P.carrier Ω)) :
      edist (e x) (e y) = ENNReal.ofReal (len (x - (y : Fin n → ℝ))) := by
    rw [edist_dist, dist_eq_norm, len_eq_euclideanNorm]
    rfl
  have hC : distanceToCarriers K = fun x => Metric.infEDist (e x) C := by
    funext x
    unfold Metric.infEDist
    refine le_antisymm (le_iInf₂ fun z hz => ?_) (le_iInf fun i => le_iInf₂ fun y hy => ?_)
    · obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.1 hz
      exact (iInf_le _ i).trans ((iInf₂_le y hy).trans_eq (he x y).symm)
    · rw [← he]
      have hmem : e (y : Fin n → ℝ) ∈ C := by
        apply Set.mem_iUnion.2
        exact ⟨i, Set.mem_image_of_mem _ hy⟩
      exact iInf₂_le _ hmem
  rw [hC]
  exact Metric.continuous_infEDist.comp e.continuous

private theorem collar_geometry {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (K : Fin 4 → Set ↥(Problem.dirichlet.carrier Ω)) (hK : ∀ i, IsCompact (K i))
    (hdisj : Pairwise (Function.onFun Disjoint K)) :
    let δ := coverWidth .dirichlet Ω K hK hdisj
    let K₀ := {x | distanceToCarriers K x ≤ ENNReal.ofReal (δ / 12)}
    let V := {x | distanceToCarriers K x < ENNReal.ofReal (δ / 6)}
    let Ω₂ := {x ∈ (Ω : Set (Fin n → ℝ)) | ENNReal.ofReal (δ / 2) ≤ distanceTo x (frontier (Ω :
        Set (Fin n → ℝ)))}
    0 < δ ∧ IsCompact K₀ ∧ K₀ ⊆ V ∧ IsOpen V ∧ closure V ⊆ interior Ω₂ := by
  dsimp only
  let gap : ENNReal := ⨅ (i : Fin 4) (y ∈ K i), distanceTo (y : Fin n → ℝ) (frontier (Ω : Set
      (Fin n → ℝ)))
  have hgap : 0 < gap := by
    refine A17_iInf_pos fun i => ?_
    have hf : IsCompact (frontier (Ω : Set (Fin n → ℝ))) :=
      hΩb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    rcases ((K i) ×ˢ frontier (Ω : Set (Fin n → ℝ))).eq_empty_or_nonempty with hempty | hne
    · refine ENNReal.zero_lt_top.trans_le (le_iInf₂ fun y hy => le_iInf₂ fun z hz => ?_)
      have hmem : (y, z) ∈ K i ×ˢ frontier (Ω : Set (Fin n → ℝ)) := ⟨hy, hz⟩
      rw [hempty] at hmem
      exact hmem.elim
    · have hcont : Continuous fun yz : ↥(Problem.dirichlet.carrier Ω) × (Fin n → ℝ) =>
          len ((yz.1 : Fin n → ℝ) - yz.2) :=
        A17_continuous_len_sub (continuous_subtypeVal.comp continuous_fst) continuous_snd
      obtain ⟨yz, hyz, hmin⟩ := ((hK i).prod hf).exists_isMinOn hne hcont.continuousOn
      have hy : (yz.1 : Fin n → ℝ) ∈ (Ω : Set (Fin n → ℝ)) := yz.1.property
      have hz : yz.2 ∉ (Ω : Set (Fin n → ℝ)) := by
        have hz' := hyz.2
        rw [frontier, Ω.isOpen.interior_eq] at hz'
        exact hz'.2
      have hlen : 0 < len ((yz.1 : Fin n → ℝ) - yz.2) := by
        refine lt_of_le_of_ne (Real.sqrt_nonneg _) (fun he => ?_)
        exact hz ((A17_eq_of_len_sub_eq_zero he.symm) ▸ hy)
      refine (ENNReal.ofReal_pos.2 hlen).trans_le (le_iInf₂ fun y hy => le_iInf₂ fun z hz => ?_)
      exact ENNReal.ofReal_le_ofReal (isMinOn_iff.mp hmin (y, z) ⟨hy, hz⟩)
  let D := min (separationGap .dirichlet Ω K hK hdisj) (min 1 gap)
  let δ := coverWidth .dirichlet Ω K hK hdisj
  have hD1 : D ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hD : D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hD1
  have hδ : 0 < δ := ENNReal.toReal_pos
    (lt_min ((separationNbhd_spec .dirichlet Ω K hK hdisj).1) (lt_min zero_lt_one hgap)).ne' hD
  have hdle (i : Fin 4) (y : ↥(Problem.dirichlet.carrier Ω)) (hy : y ∈ K i)
      (z : Fin n → ℝ) (hz : z ∈ frontier (Ω : Set (Fin n → ℝ))) : δ ≤ len ((y : Fin n → ℝ) - z)
          := by
    have h : D ≤ ENNReal.ofReal (len ((y : Fin n → ℝ) - z)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((iInf_le _ i).trans ((iInf₂_le y hy).trans (iInf₂_le z hz))))
    change D.toReal ≤ _
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_ofReal (show 0 ≤ len ((y : Fin n → ℝ) - z) from Real.sqrt_nonneg _)] at h'
  have hsub {r : ℝ} (hr : r ≤ δ / 4) {x : Fin n → ℝ}
      (hx : distanceToCarriers K x < ENNReal.ofReal r) :
      x ∈ (Ω : Set (Fin n → ℝ)) ∧ ENNReal.ofReal (δ / 2) ≤ distanceTo x (frontier (Ω : Set (Fin
          n → ℝ))) := by
    simp only [distanceToCarriers, iInf_lt_iff] at hx
    obtain ⟨i, y, hy, hxy⟩ := hx
    have hxy' : len (x - (y : Fin n → ℝ)) < r :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.sqrt_nonneg _)).mp hxy
    have hball : (euclidBall (y : Fin n → ℝ) δ).carrier ⊆ (Ω : Set (Fin n → ℝ)) := by
      have hpre : IsPreconnected (euclidBall (y : Fin n → ℝ) δ).carrier := by
        change IsPreconnected (euclidBall (y : Fin n → ℝ) δ : Set (Fin n → ℝ))
        rw [euclidBall_eq_preimage]
        let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
        have he : IsPreconnected (Metric.ball (e (y : Fin n → ℝ)) δ) :=
          (convex_ball _ _).isPreconnected
        have heq : e ⁻¹' Metric.ball (e (y : Fin n → ℝ)) δ =
            e.symm '' Metric.ball (e (y : Fin n → ℝ)) δ := by
          ext x
          exact ⟨fun hx => ⟨e x, hx, e.symm_apply_apply x⟩, fun ⟨z, hz, hx⟩ => by
            rw [← hx, Set.mem_preimage, e.apply_symm_apply]
            exact hz⟩
        exact heq.symm ▸ he.image _ e.symm.continuous.continuousOn
      refine hpre.subset_of_closure_inter_subset Ω.isOpen
        ⟨(y : Fin n → ℝ), mem_euclidBall_self _ hδ, y.property⟩ ?_
      rintro z ⟨hzcl, hzball⟩
      by_contra hzn
      have hzfront : z ∈ frontier (Ω : Set (Fin n → ℝ)) := by
        rw [frontier, Ω.isOpen.interior_eq]
        exact ⟨hzcl, hzn⟩
      have hzlt := mem_euclidBall_iff.1 hzball
      rw [len_sub_comm] at hzlt
      exact (not_lt_of_ge (hdle i y hy z hzfront)) hzlt
    refine ⟨hball (mem_euclidBall_iff.2 (by linarith)), le_iInf₂ fun z hz => ?_⟩
    apply ENNReal.ofReal_le_ofReal
    have htri := len_sub_le (y : Fin n → ℝ) x z
    rw [len_sub_comm (y : Fin n → ℝ) x] at htri
    linarith [hdle i y hy z hz]
  let V := {x | distanceToCarriers K x < ENNReal.ofReal (δ / 6)}
  let K₀ := {x | distanceToCarriers K x ≤ ENNReal.ofReal (δ / 12)}
  have hcont := continuous_distanceToCarriers K
  have hKV : K₀ ⊆ V := fun x hx => hx.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  have hVo : IsOpen V := isOpen_lt hcont continuous_const
  have hVsub : closure V ⊆ interior {x ∈ (Ω : Set (Fin n → ℝ)) |
      ENNReal.ofReal (δ / 2) ≤ distanceTo x (frontier (Ω : Set (Fin n → ℝ)))} := by
    have hcl : closure V ⊆ {x | distanceToCarriers K x ≤ ENNReal.ofReal (δ / 6)} :=
      closure_minimal (fun x hx => (show distanceToCarriers K x < ENNReal.ofReal (δ / 6) from
          hx).le)
        (isClosed_le hcont continuous_const)
    refine hcl.trans ?_
    refine Set.Subset.trans (b := {x | distanceToCarriers K x < ENNReal.ofReal (δ / 4)}) ?_ ?_
    · exact fun x hx => hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
    · exact interior_maximal (fun x hx => hsub le_rfl hx) (isOpen_lt hcont continuous_const)
  have hVΩ : V ⊆ (Ω : Set (Fin n → ℝ)) := fun x hx => (interior_subset (hVsub (subset_closure
      hx))).1
  exact ⟨hδ, Metric.isCompact_of_isClosed_isBounded (isClosed_le hcont continuous_const)
      (hΩb.subset (hKV.trans hVΩ)),
    hKV, hVo, hVsub⟩

private theorem density_variation {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    let μ := volume.comap (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))
    let α : SignedMeasure ↥(Problem.dirichlet.carrier Ω) := μ.withDensityᵥ (fun x => f (x : Fin
        n → ℝ))
    α.totalVariation Set.univ = eLpNorm f 1 (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∀ C : Set (Fin n → ℝ), MeasurableSet C →
        (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), x ∉ C → f x = 0) → α.totalVariation {x |
            (x : Fin n → ℝ) ∉ C} = 0 := by
  dsimp only
  let μ := volume.comap (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))
  have he : MeasurableEmbedding (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ)) :=
    MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet
  have hp : MeasurePreserving (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))
      μ (volume.restrict (Ω : Set (Fin n → ℝ))) := ⟨he.measurable, map_comap_subtypeVal
          Ω.isOpen.measurableSet _⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) := isFiniteMeasure_restrict.2
      hΩb.measure_lt_top.ne
  have hin : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (hf.mono_exponent le_top).integrable (q := 1) le_rfl
  have hint : Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => f x) μ :=
    (hp.map_eq.symm ▸ hin).comp_measurable he.measurable
  rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ hint]
  refine ⟨?_, fun C hC hvan => ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
    exact hp.lintegral_comp_emb he (fun x => ‖f x‖ₑ)
  · have hae : ∀ᵐ (x : ↥(Problem.dirichlet.carrier Ω)) ∂μ, (x : Fin n → ℝ) ∉ C → f (x : Fin n →
      ℝ) = 0 := by
      rw [← hp.map_eq, he.ae_map_iff] at hvan
      exact hvan
    let S : Set ↥(Problem.dirichlet.carrier Ω) := Subtype.val ⁻¹' Cᶜ
    have hS : MeasurableSet S := hC.compl.preimage he.measurable
    change (μ.withDensity fun x => ‖f (x : Fin n → ℝ)‖ₑ) S = 0
    rw [withDensity_apply _ hS]
    have heq : (fun x : ↥(Problem.dirichlet.carrier Ω) => ‖f (x : Fin n → ℝ)‖ₑ) =ᵐ[μ.restrict S]
        0 := by
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hS] with x hx hxC
      simp [hx hxC]
    rw [lintegral_congr_ae heq]
    exact lintegral_zero

private theorem density_is_energy {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin n →
        ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (α : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (L : ↥(zeroTraceSubspace Ω p) →L[ℝ] ℝ)
    (hL : IsEnergyPairing .dirichlet Ω hΩb hΩL p α L) :
    IsEnergyMeasure .dirichlet Ω hΩb p α := by
  have hnorm (z : zeroTraceSubspace Ω p) : ‖L z‖ ≤ ‖L‖ * ‖z‖ :=
    @ContinuousLinearMap.le_opNorm ℝ ℝ _ ℝ _ _ _ _ (zeroTraceSubspace Ω p).normedSpace _
      (RingHom.id ℝ) _ L z
  refine ⟨‖L‖, fun φ hφ => ?_⟩
  obtain ⟨z, hz, hi, he⟩ := hL φ hφ
  refine ⟨z, hz, hi, ?_⟩
  rw [← he, ← Real.norm_eq_abs]
  exact hnorm z

private theorem integrable_flux {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : IsCenteredField Ω p hp hpn b) {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hG : MemLp G (ENNReal.ofReal (p - 1)) (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    Integrable (fun x => b x (G x)) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  obtain ⟨_, Λ, hcar, _, _, _, hstr⟩ := hb
  have hnorm := ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp_memLp' hG).norm
  have hp₁ : 0 < p - 1 := by linarith
  have hLp := hnorm.norm_rpow_div (q := ENNReal.ofReal (p - 1))
    (.inr (ENNReal.ofReal_pos.2 (by linarith)).ne') ENNReal.ofReal_ne_top
  rw [ENNReal.div_self (ENNReal.ofReal_ne_zero_iff.mpr hp₁) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp₁.le] at hLp
  have hdom : Integrable (fun x => Λ * len (G x) ^ (p - 1)) (volume.restrict (Ω : Set (Fin n →
      ℝ))) := by
    have h := (memLp_one_iff_integrable.mp hLp).const_mul Λ
    refine h.congr (ae_of_all _ fun x => ?_)
    change Λ * ‖‖(EuclideanSpace.equiv (Fin n) ℝ).symm (G x)‖‖ ^ (p - 1) = _
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_ofLp_eq_len]
    rfl
  refine hdom.mono' (aestronglyMeasurable_caratheodory_comp hcar hG.aestronglyMeasurable) ?_
  filter_upwards [hstr] with x hx
  exact (norm_le_len _).trans (hx (G x) 0 0).1

private theorem cutoff_test {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)]
    {η χ w : (Fin n → ℝ) → ℝ} {Dw : (Fin n → ℝ) → (Fin n → ℝ)}
    (hη : ContDiff ℝ ∞ η) (hηχ : ∀ x ∈ (Ω : Set (Fin n → ℝ)), χ x ≠ 1 → η x = 0)
    (hw : MemSobolev Ω 1 le_rfl w Dw) (z : zeroTraceSubspace Ω p)
    (hz : (z : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => χ x * w x)
    (k : ℝ) (hk : 0 < k) :
    ∃ φ : zeroTraceSubspace Ω p,
      (φ : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => η x *
          trunc k hk (w x)) ∧
      MemLp (φ : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), χ x ≠ 1 → (φ : SobolevSpace Ω p).value x = 0) ∧
      (fun x => WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n
          → ℝ))]
        fun x => η x • (if |w x| < k then Dw x else 0) +
          trunc k hk (w x) • WithLp.ofLp (smoothGradient η x) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let Dη := fun x => WithLp.ofLp (smoothGradient η x)
  have hDη : Continuous Dη := (PiLp.continuous_ofLp 2 _).comp (continuous_smoothGradient hη)
  obtain ⟨A, hA⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hη.continuous.continuousOn
  obtain ⟨B, hB⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hDη.continuousOn
  have hηm : MemLp η ⊤ μ := MemLp.of_bound hη.continuous.aestronglyMeasurable A
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => hA x (subset_closure hx))
  have hDηm : MemLp Dη ⊤ μ := MemLp.of_bound hDη.aestronglyMeasurable B
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => hB x (subset_closure hx))
  have hηg : HasWeakGradient Ω η Dη := hasWeakGradient_of_contDiff hη
  obtain ⟨v, hv, -⟩ := exists_truncation k hk (z : SobolevSpace Ω p)
  have hvzero := truncW_mem_zero k hk z.property hv
  obtain ⟨M, hM, -⟩ := exists_mul_w1infty (r := p) hηm hDηm hηg
  let φ : zeroTraceSubspace Ω p := ⟨M v, mulW_mem_zero hηm hDηm hηg hvzero (hM v)⟩
  have hφ : (φ : SobolevSpace Ω p).value =ᵐ[μ] fun x => η x * trunc k hk (w x) := by
    filter_upwards [(hM v).1, hv.1, hz, ae_restrict_mem Ω.isOpen.measurableSet] with x h₁ h₂ h₃ hx
    change (M v).value x = _
    rw [h₁, h₂, h₃]
    by_cases hχ : χ x = 1
    · rw [hχ, one_mul]
    · simp [hηχ x hx hχ]
  have hvan : ∀ᵐ x ∂μ, χ x ≠ 1 → (φ : SobolevSpace Ω p).value x = 0 := by
    filter_upwards [hφ, ae_restrict_mem Ω.isOpen.measurableSet] with x hφx hx hχ
    simp [hφx, hηχ x hx hχ]
  have hvb : MemLp (φ : SobolevSpace Ω p).value ⊤ μ := by
    refine MemLp.of_bound (Lp.aestronglyMeasurable _) (A * k) ?_
    filter_upwards [hφ, ae_restrict_mem Ω.isOpen.measurableSet] with x hφx hx
    rw [hφx, norm_mul, Real.norm_eq_abs (trunc k hk (w x))]
    exact mul_le_mul (hA x (subset_closure hx)) (abs_trunc_le_height k hk _) (abs_nonneg _)
      ((norm_nonneg _).trans (hA x (subset_closure hx)))
  refine ⟨φ, hφ, hvb, hvan, ?_⟩
  let T := fun x => trunc k hk (w x)
  let DT := fun x => if |w x| < k then Dw x else 0
  let H := fun x => η x • DT x + T x • Dη x
  have hwl : MemSobolevLoc Ω 1 le_rfl w Dw :=
    ⟨fun V _ hV => hw.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
      fun V _ hV => hw.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV)
          le_rfl), hw.2.2⟩
  have hTr := trunc_locJet le_rfl k hk hwl
  have hwM := hw.1.aestronglyMeasurable
  have hTk : Continuous (trunc k hk) := continuous_const.max (continuous_id.min continuous_const)
  have hT : MemLp T ⊤ μ := MemLp.of_bound (hTk.comp_aestronglyMeasurable hwM)
    k (ae_of_all _ (fun x => abs_trunc_le_height k hk (w x)))
  have hDT : MemLp DT 1 μ := by
    have h := hw.2.1
    rw [ENNReal.ofReal_one] at h
    have hmeas : AEStronglyMeasurable DT μ := by
      have hs : MeasurableSet {x | |hwM.mk w x| < k} :=
        measurableSet_lt (continuous_abs.measurable.comp hwM.measurable_mk) measurable_const
      refine (h.aestronglyMeasurable.indicator hs).congr ?_
      filter_upwards [hwM.ae_eq_mk] with x hx
      simp only [Set.indicator, Set.mem_ofPred_eq, DT, hx]
    refine h.of_le hmeas ?_
    exact ae_of_all _ (fun x => by by_cases hx : |w x| < k <;> simp [DT, hx])
  have hWG := hasWeakGradient_mul_test
    (fun L _ hL => IntegrableOn.mono_set ((hT.mono_exponent le_top).integrable (q := 1) le_rfl) hL)
    (fun L _ hL => IntegrableOn.mono_set (memLp_one_iff_integrable.mp hDT) hL)
    hTr.2.2 (hη.of_le (by simp))
  have hWG' : HasWeakGradient Ω (fun x => η x * T x) H := by
    refine hasWeakGradient_congr_ae_coord hWG (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ _ => ?_)
    rfl
  have hHm : Integrable H μ := by
    have hDη1 : Integrable Dη μ := memLp_one_iff_integrable.mp (hDηm.mono_exponent le_top)
    exact ((memLp_one_iff_integrable.mp hDT).smul_of_top_right hηm).add
      (hDη1.smul_of_top_right hT)
  have hφG := ((memSobolev_of_sobolevSpace (φ : SobolevSpace Ω p)).2.1).integrable
    (by simpa using ENNReal.ofReal_le_ofReal (Fact.out : 1 ≤ p))
  have he := ae_eq_of_hasWeakGradient
    (hasWeakGradient_congr_of_aeEq (φ : SobolevSpace Ω p).property hφ (EventuallyEq.refl _ _)) hWG'
    (locallyIntegrableOn_of_locallyIntegrable_restrict hφG.locallyIntegrable)
    (locallyIntegrableOn_of_locallyIntegrable_restrict hHm.locallyIntegrable)
  rwa [inf_idem] at he

/-- `prop:separated#step3`. On the Dirichlet collar the cutoff difference
`χw` has zero trace. The bounded zero-trace tests `η∂ Tₖ(w)` are supported where `χ = 1` and
satisfy (eq:bdry-id), with both integrands integrable. -/
theorem step3 {d : ℕ} (Ω : TopologicalSpace.Opens (Fin (d + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (d + 1) → ℝ))) (hΩc : IsConnected (Ω : Set (Fin (d
        + 1) → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin (d + 1) → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < ((d + 1 : ℕ) : ℝ))
    (b : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (K : Fin 4 → Set ↥(Problem.dirichlet.carrier Ω)) (lam : Fin 4 → FiniteMeasure
        ↥(Problem.dirichlet.carrier Ω))
    (hsep : IsSeparatedMeasure p hp .dirichlet Ω hΩb K lam)
    (cover : AdaptedCover .dirichlet Ω K hsep.compact hsep.disjoint)
    (f : Fin 2 → ℕ → (Fin (d + 1) → ℝ) → ℝ)
    (hf : ∀ ι, IsAdaptedSequence p hp hpn .dirichlet Ω hΩb b hb K lam hsep (f ι))
    (U : Fin 2 → ℕ → SobolevSpace Ω p) (hU : EnergyEquations .dirichlet Ω hΩb hΩL p b f U)
    (g : TraceSpace Ω hΩb hΩL p) (hbdry : BoundaryBehavior .dirichlet Ω hΩb hΩL p g U)
    (u : Fin 2 → (Fin (d + 1) → ℝ) → ℝ) (G : Fin 2 → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (hconv : StrongLimits Ω p hp hpn U u G) (hae : AELimits Ω p U u G) :
    let δ := coverWidth .dirichlet Ω K hsep.compact hsep.disjoint
    let K₀ := {x | distanceToCarriers K x ≤ ENNReal.ofReal (δ / 12)}
    let V := {x | distanceToCarriers K x < ENNReal.ofReal (δ / 6)}
    let Ω₂ := {x ∈ (Ω : Set (Fin (d + 1) → ℝ)) | ENNReal.ofReal (δ / 2) ≤ distanceTo x (frontier
        (Ω : Set (Fin (d + 1) → ℝ)))}
    let η := fun x => 1 - ∑ β, cover.cutoff β x
    IsCompact K₀ ∧ K₀ ⊆ (Ω : Set (Fin (d + 1) → ℝ)) ∧ IsOpen V ∧ closure V ⊆ interior Ω₂ ∧
    ∃ (χ : (Fin (d + 1) → ℝ) → ℝ), ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∃ W : Set (Fin (d + 1) → ℝ), IsOpen W ∧ K₀ ⊆ W ∧ ∀ x ∈ W, χ x = 0) ∧
      (∀ x ∉ V, χ x = 1) ∧ HasCompactSupport (fun x => χ x - 1) ∧
      tsupport (fun x => χ x - 1) ⊆ (Ω : Set (Fin (d + 1) → ℝ)) ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ (∀ x ∈ Ω₂, η x = 0) ∧
      (∀ x ∈ tsupport η, χ x = 1) ∧
      ∃ lift : SobolevSpace Ω p, Submodule.Quotient.mk lift = g ∧
      ∃ z : zeroTraceSubspace Ω p,
        (z : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin (d + 1) → ℝ))] (fun x => χ
            x * (u 0 x - u 1 x)) ∧
        ∀ (k : ℝ) (hk : 0 < k),
          (∃ φ : zeroTraceSubspace Ω p,
            (φ : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin (d + 1) → ℝ))] (fun x
                => η x * trunc k hk (u 0 x - u 1 x)) ∧
            MemLp (φ : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin (d + 1) → ℝ))) ∧
            (∀ᵐ x ∂volume.restrict (Ω : Set (Fin (d + 1) → ℝ)), χ x ≠ 1 → (φ : SobolevSpace Ω
                p).value x = 0)) ∧
          IntegrableOn (fun x => η x * bandIntegrand b u G k x) (Ω : Set (Fin (d + 1) → ℝ)) ∧
          IntegrableOn (cutoffIntegrand b u G k hk η) (Ω : Set (Fin (d + 1) → ℝ)) ∧
          (∫ x in (Ω : Set (Fin (d + 1) → ℝ)), η x * bandIntegrand b u G k x) +
            (∫ x in (Ω : Set (Fin (d + 1) → ℝ)), cutoffIntegrand b u G k hk η x) = 0 := by
  let δ := coverWidth .dirichlet Ω K hsep.compact hsep.disjoint
  let K₀ := {x | distanceToCarriers K x ≤ ENNReal.ofReal (δ / 12)}
  let V := {x | distanceToCarriers K x < ENNReal.ofReal (δ / 6)}
  let Ω₂ := {x ∈ (Ω : Set (Fin (d + 1) → ℝ)) | ENNReal.ofReal (δ / 2) ≤ distanceTo x (frontier
      (Ω : Set (Fin (d + 1) → ℝ)))}
  let η := fun x => 1 - ∑ β, cover.cutoff β x
  obtain ⟨hδ, hK₀, hKV, hVo, hV₂⟩ := collar_geometry Ω hΩb K hsep.compact hsep.disjoint
  have hVΩ : closure V ⊆ (Ω : Set (Fin (d + 1) → ℝ)) := hV₂.trans (interior_subset.trans
      (fun x hx => hx.1))
  have hKΩ : K₀ ⊆ (Ω : Set (Fin (d + 1) → ℝ)) := hKV.trans (subset_closure.trans hVΩ)
  refine ⟨hK₀, hKΩ, hVo, hV₂, ?_⟩
  obtain ⟨ψ, hψ, hψc, hψs, hψ01, W, hWo, hKW, _, hWon⟩ := exists_smooth_cutoff_eq_one hVo hK₀ hKV
  let χ := fun x => 1 - ψ x
  have hχ : ContDiff ℝ ∞ χ := contDiff_const.sub hψ
  have hχ01 x : 0 ≤ χ x ∧ χ x ≤ 1 := ⟨sub_nonneg.mpr (hψ01 x).2, sub_le_self _ (hψ01 x).1⟩
  have hχK : ∃ W : Set _, IsOpen W ∧ K₀ ⊆ W ∧ ∀ x ∈ W, χ x = 0 :=
    ⟨W, hWo, hKW, fun x hx => by simp [χ, hWon x hx]⟩
  have hχ1 : ∀ x ∉ V, χ x = 1 := fun x hx => by
    simp [χ, image_eq_zero_of_notMem_tsupport (fun hm => hx (hψs hm))]
  have hχbdry : ∃ W : Set _, IsOpen W ∧ frontier (Ω : Set (Fin (d + 1) → ℝ)) ⊆ W ∧ ∀ x ∈ W, χ x
      = 1 := by
    refine ⟨(closure V)ᶜ, isClosed_closure.isOpen_compl, ?_, fun x hx => hχ1 x (fun h => hx
        (subset_closure h))⟩
    rw [frontier, Ω.isOpen.interior_eq]
    exact fun x hx h => hx.2 (hVΩ h)
  have hχsub : (fun x => χ x - 1) = -ψ := by funext x; simp [χ]
  have hχc : HasCompactSupport (fun x => χ x - 1) := hχsub ▸ hψc.neg
  have hχs : tsupport (fun x => χ x - 1) ⊆ (Ω : Set (Fin (d + 1) → ℝ)) := by
    rw [hχsub, tsupport_neg]
    exact hψs.trans (subset_closure.trans hVΩ)
  obtain ⟨lift, hlift⟩ := Submodule.Quotient.mk_surjective (zeroTraceSubspace Ω p) g
  have hη01 x : 0 ≤ η x ∧ η x ≤ 1 :=
    ⟨sub_nonneg.mpr (cover.partition.1 x), sub_le_self _ (Finset.sum_nonneg fun β _ =>
        (cover.smooth β).2.2.2 x)⟩
  have hη₂ : ∀ x ∈ Ω₂, η x = 0 := fun x hx =>
    sub_eq_zero.mpr ((cover.partition.2 x hx.1 hx.2).symm)
  have hηV : ∀ x ∈ V, η x = 0 := fun x hx => hη₂ x
    (interior_subset (hV₂ (subset_closure hx)))
  have hηs : tsupport η ⊆ Vᶜ := closure_minimal (fun x hx hy => hx (hηV x hy)) hVo.isClosed_compl
  refine ⟨χ, hχ, hχ01, hχK, hχ1, hχc, hχs, hη01, hη₂, fun x hx => hχ1 x (hηs hx), lift, hlift, ?_⟩
  have hdata ι := (hf ι).support (δ / 12) (by positivity)
  choose N hN using hdata
  let σ : ℕ → ℕ := fun j => max (N 0) (N 1) + j
  have hσ : StrictMono σ := fun _ _ h => Nat.add_lt_add_left h _
  have hNσ (ι : Fin 2) (j : ℕ) : N ι ≤ σ j := by
    fin_cases ι
    · exact (le_max_left _ _).trans (Nat.le_add_right _ _)
    · exact (le_max_right _ _).trans (Nat.le_add_right _ _)
  let α : Fin 2 → ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω) := fun ι j =>
    (volume.comap Subtype.val).withDensityᵥ (fun x => f ι (σ j) (x : Fin (d + 1) → ℝ))
  let gs (ι : Fin 2) (j : ℕ) : TraceSpace Ω hΩb hΩL p := Submodule.Quotient.mk (U ι (σ j))
  have hgs (ι : Fin 2) : Tendsto (gs ι) atTop (𝓝 g) := (hbdry ι).comp hσ.tendsto_atTop
  have hα ι j : IsEnergyMeasure .dirichlet Ω hΩb p (α ι j) := by
    obtain ⟨L, hL, _⟩ := hU ι (σ j)
    exact density_is_energy Ω hΩb hΩL p _ L hL
  have hαv ι j := density_variation Ω hΩb (f ι (σ j)) ((hf ι).memLp (σ j))
  have hαK ι j : (α ι j).totalVariation {x | (x : Fin (d + 1) → ℝ) ∉ K₀} = 0 := by
    refine (hαv ι j).2 K₀ hK₀.isClosed.measurableSet ?_
    filter_upwards [hN ι (σ j) (hNσ ι j)] with x hx hxK
    exact hx fun i => (le_of_lt (lt_of_not_ge hxK)).trans (iInf_le _ i)
  have hαb ι : (⨆ j, (α ι j).totalVariation Set.univ) < ⊤ := by
    refine lt_of_le_of_lt (iSup_le (fun j => ?_)) (hf ι).bounded
    exact ((hαv ι j).1).trans_le (le_iSup (fun l => eLpNorm (f ι l) 1
      (volume.restrict (Ω : Set (Fin (d + 1) → ℝ)))) (σ j))
  obtain ⟨ν, Λ, _, _, hbstr, -⟩ := hb
  have hb' : IsCenteredField Ω p hp hpn b := ⟨ν, Λ, hbstr⟩
  have hs : 1 < sStar (d + 1) p hp hpn := by
    have := (sStar_spec (d + 1) p hp hpn).1
    linarith
  have hm ι := (hconv ι 1 le_rfl hs).1
  have hW : MemSobolev Ω 1 le_rfl (fun x => u 0 x - u 1 x) (fun x => G 0 x - G 1 x) :=
    ⟨(hm 0).1.sub (hm 1).1, (hm 0).2.1.sub (hm 1).2.1,
      hasWeakGradient_sub (hm 0).2.2 (hm 1).2.2⟩
  have hcollar ι := (lem_bdry_E Ω hΩb hΩc hΩL p hp hpn b hb' K₀ hK₀ hKΩ χ hχ hχ01
    hχK hχbdry (α ι) (hα ι) (hαK ι) (hαb ι) (gs ι) (Metric.isBounded_range_of_tendsto _ (hgs ι))
    (fun j => U ι (σ j)) (fun j => ⟨hU ι (σ j), rfl⟩)).2 g (hgs ι) (u ι) (G ι)
    (hm ι).2.2 ((hae ι).1.mono fun _ hx => hx.comp hσ.tendsto_atTop)
    ((hae ι).2.mono fun _ hx => hx.comp hσ.tendsto_atTop)
  obtain ⟨z₀, hz₀⟩ := (hcollar 0).1.1 lift hlift
  obtain ⟨z₁, hz₁⟩ := (hcollar 1).1.1 lift hlift
  let z := z₀ - z₁
  have hz : (z : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin (d + 1) → ℝ))] (fun x
      => χ x * (u 0 x - u 1 x)) := by
    filter_upwards [Lp.coeFn_sub (z₀ : SobolevSpace Ω p).value (z₁ : SobolevSpace Ω p).value,
      hz₀, hz₁] with x hsub hx₀ hx₁
    change ((z₀ : SobolevSpace Ω p).value - (z₁ : SobolevSpace Ω p).value) x = _
    rw [hsub, Pi.sub_apply, hx₀, hx₁]
    ring
  refine ⟨z, hz, ?_⟩
  have hη : ContDiff ℝ ∞ η := contDiff_const.sub (ContDiff.sum (fun β _ => (cover.smooth β).2.1))
  have hηχ : ∀ x ∈ (Ω : Set (Fin (d + 1) → ℝ)), χ x ≠ 1 → η x = 0 :=
    fun x _ hχx => hηV x (not_not.mp (mt (hχ1 x) hχx))
  have hF : Integrable (fluxDifference b G) (volume.restrict (Ω : Set (Fin (d + 1) → ℝ))) :=
    (integrable_flux hb' (hconv 0 (p - 1) (by linarith) (sStar_spec _ _ _ _).1).1.2.1).sub
    (integrable_flux hb' (hconv 1 (p - 1) (by linarith) (sStar_spec _ _ _ _).1).1.2.1)
  intro k hk
  obtain ⟨φ, hφ, hφb, hvan, hφG⟩ := cutoff_test hΩb hη hηχ hW z hz k hk
  refine ⟨⟨φ, hφ, hφb, hvan⟩, ?_⟩
  obtain ⟨hi₀, he₀⟩ := (hcollar 0).2 φ hvan
  obtain ⟨hi₁, he₁⟩ := (hcollar 1).2 φ hvan
  have hfφ : Integrable (fun x => dot (fluxDifference b G x) (WithLp.ofLp ((φ : SobolevSpace Ω
      p).grad x)))
      (volume.restrict (Ω : Set (Fin (d + 1) → ℝ))) := by
    refine (hi₀.sub hi₁).congr (ae_of_all _ fun x => ?_)
    exact (dot_sub_left (b x (G 0 x)) (b x (G 1 x)) _).symm
  have heφ : (∫ x in (Ω : Set (Fin (d + 1) → ℝ)), dot (fluxDifference b G x) (WithLp.ofLp ((φ :
      SobolevSpace Ω p).grad x))) = 0 := by
    simp only [fluxDifference, dot_sub_left]
    exact (integral_sub hi₀ hi₁).trans (by rw [he₀, he₁, sub_self])
  have he : (fun x => dot (fluxDifference b G x) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
      =ᵐ[volume.restrict (Ω : Set (Fin (d + 1) → ℝ))] fun x => η x * bandIntegrand b u G k x +
          cutoffIntegrand b u G k hk η x := by
    filter_upwards [hφG] with x hx
    rw [hx, dot_add_right, dot_smul, dot_smul]
    by_cases h : |u 0 x - u 1 x| < k <;> simp [bandIntegrand, h, dot_zero]
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin (d + 1) → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let H : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) :=
    fun x => trunc k hk (u 0 x - u 1 x) • WithLp.ofLp (smoothGradient η x)
  have hHc : Continuous (fun x => WithLp.ofLp (smoothGradient η x)) :=
    (PiLp.continuous_ofLp 2 _).comp (continuous_smoothGradient hη)
  obtain ⟨B, hB⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hHc.continuousOn
  have hH : MemLp H ⊤ (volume.restrict (Ω : Set (Fin (d + 1) → ℝ))) := by
    have hT : Continuous (trunc k hk) := continuous_const.max (continuous_id.min continuous_const)
    refine MemLp.of_bound
      ((hT.comp_aestronglyMeasurable hW.1.aestronglyMeasurable).smul hHc.aestronglyMeasurable)
      (k * B) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (abs_trunc_le_height k hk _) (hB x (subset_closure hx)) (norm_nonneg _) hk.le
  have hJ : IntegrableOn (cutoffIntegrand b u G k hk η) (Ω : Set (Fin (d + 1) → ℝ)) := by
    have hi := integrable_dot (p := ⊤) (q := 1) (memLp_one_iff_integrable.mpr hF) hH
    exact hi.congr (ae_of_all _ fun x => dot_smul _ _ _)
  have hI : IntegrableOn (fun x => η x * bandIntegrand b u G k x) (Ω : Set (Fin (d + 1) → ℝ)) := by
    have h := (hfφ.congr he).sub hJ
    refine h.congr (ae_of_all _ fun x => ?_)
    exact add_sub_cancel_right _ _
  exact ⟨hI, hJ, (integral_add hI hJ).symm.trans ((integral_congr_ae he).symm.trans heφ)⟩

end PLaplace.Paper.propSeparated

end
