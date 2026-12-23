/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Flux.Super
public import LeanPool.SolaUnique.Paper.Prelim.Potential

import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.Sobolev.MollifierSequence
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
import all LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.AmbientDensity
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Compact Lipschitz tests (`lem:cv-local#lip-test`)

Compactly supported mollification extends the smooth testing
identity to Lipschitz tests, including the distributional identity.
-/

public section

open Filter MeasureTheory Topology
open scoped CompactlySupported ContDiff Convolution

namespace PLaplace.Paper

private theorem lip_mollification {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → ℝ} {C : NNReal} (hφ : LipschitzWith C φ)
    (hc : HasCompactSupport φ) (hQ : tsupport φ ⊆ Q) :
    ∃ (K : Set (Fin n → ℝ)) (L : ℝ) (φs : ℕ → (Fin n → ℝ) → ℝ),
      IsCompact K ∧ K ⊆ Q ∧ tsupport φ ⊆ K ∧
      (∀ j, ContDiff ℝ ∞ (φs j) ∧ tsupport (φs j) ⊆ K) ∧
      (∀ j x, ‖φs j x‖ ≤ L) ∧ (∀ x, ‖φ x‖ ≤ L) ∧
      (∀ x, Tendsto (fun j => φs j x) atTop (𝓝 (φ x))) ∧
      (∀ j x i, ‖fderiv ℝ (φs j) x (Pi.single i 1)‖ ≤ (C : ℝ)) ∧
      (∀ x i, ‖fderiv ℝ φ x (Pi.single i 1)‖ ≤ (C : ℝ)) ∧
      ∀ᵐ x ∂volume, ∀ i, Tendsto (fun j => fderiv ℝ (φs j) x (Pi.single i 1))
        atTop (𝓝 (fderiv ℝ φ x (Pi.single i 1))) := by
  obtain ⟨δ, hδ, hδQ⟩ := hc.exists_cthickening_subset_open Q.isOpen hQ
  let K := Metric.cthickening δ (tsupport φ)
  have hr : Tendsto (fun j => (mollifierBumpAtLevel n j).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds hδ))
  let φs := fun j => mollifyAtLevel (j + N) φ
  have hshift : Tendsto (fun j : ℕ => j + N) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right j N) tendsto_id
  obtain ⟨L, hL⟩ := hφ.continuous.bounded_above_of_compact_support hc
  let G := fun x (i : Fin n) => fderiv ℝ φ x (Pi.single i 1)
  have hG : ∀ x i, ‖G x i‖ ≤ C := by
    intro x i
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hφ) (norm_nonneg _)).trans
        (by rw [Pi.norm_single, norm_one, mul_one]))
  have hW : HasWeakGradient (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) φ G := by
    refine hasWeakGradient_congr_ae_coord (hasWeakGradient_of_lipschitz hφ)
      (EventuallyEq.refl _ _) ?_
    rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
    filter_upwards [hφ.ae_differentiableAt (μ := volume)] with x hx i
    exact hx.lineDeriv_eq_fderiv
  have hgrad (j : ℕ) (x : Fin n → ℝ) (i : Fin n) :
      fderiv ℝ (φs j) x (Pi.single i 1) = mollifyAtLevel (j + N) (fun x => G x i) x := by
    apply fderiv_mollifyAtLevel _ hφ.continuous.locallyIntegrable i _ x
    intro χ hχ hχc
    simpa using (hW i χ hχ hχc (by simp)).2.2
  refine ⟨K, L, φs, hc.cthickening, hδQ, fun _ hx => Metric.self_subset_cthickening _ hx,
    ?_, fun j x => by
      simpa only [Real.norm_eq_abs, X9_conv, φs] using
        X9_abs_conv_le (j + N) (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs]
            using hL x) x, hL, ?_, ?_, hG, ?_⟩
  · intro j
    refine ⟨contDiff_mollifyAtLevel _ hφ.continuous.locallyIntegrable, ?_⟩
    exact (tsupport_mollify_subset (mollifierBumpAtLevel n (j + N))
      (fun x hx => image_eq_zero_of_notMem_tsupport hx)).trans
      (Metric.cthickening_mono (hN _ (Nat.le_add_left N j)).le _)
  · intro x
    exact (ContDiffBump.convolution_tendsto_right_of_continuous hr hφ.continuous x).comp hshift
  · intro j x i
    rw [hgrad]
    simpa only [Real.norm_eq_abs, X9_conv] using
      X9_abs_conv_le (j + N) (Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs] using hG x i) x
  · refine ae_all_iff.2 fun i => ?_
    have hg : LocallyIntegrable (fun x => G x i) volume :=
      locallyIntegrable_iff.2 fun S hS =>
        Measure.integrableOn_of_bounded hS.measure_lt_top.ne
          ((measurable_fderiv_apply_const ℝ φ (Pi.single i 1)).aestronglyMeasurable)
          (Eventually.of_forall fun x => hG x i)
    have ht := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
      (K := 2) hr (Eventually.of_forall fun j => by
        change 1 / ((j : ℝ) + 1) ≤ 2 * (1 / (2 * ((j : ℝ) + 1)))
        field_simp
        rfl) hg
    filter_upwards [ht] with x hx
    simp only [hgrad]
    change Tendsto ((fun k => mollifyAtLevel k (fun y => G y i) x) ∘ (fun j : ℕ => j + N))
      atTop (𝓝 (G x i))
    exact hx.comp hshift

private theorem weighted_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K : Set X} (hK : MeasurableSet K) {a g : X → ℝ} {gs : ℕ → X → ℝ} {C : ℝ}
    (ha : IntegrableOn a K μ)
    (hgm : AEStronglyMeasurable g μ) (hgsm : ∀ j, AEStronglyMeasurable (gs j) μ)
    (hg0 : ∀ x ∉ K, g x = 0) (hgs0 : ∀ j x, x ∉ K → gs j x = 0)
    (hgC : ∀ x, ‖g x‖ ≤ C) (hgsC : ∀ j x, ‖gs j x‖ ≤ C)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun j => gs j x) atTop (𝓝 (g x))) :
    Integrable (fun x => a x * g x) μ ∧ (∀ j, Integrable (fun x => a x * gs j x) μ) ∧
      Tendsto (fun j => ∫ x, a x * gs j x ∂μ) atTop (𝓝 (∫ x, a x * g x ∂μ)) := by
  have hai : Integrable (K.indicator a) μ := (integrable_indicator_iff hK).2 ha
  have hb (u : X → ℝ) (hu : ∀ x, ‖u x‖ ≤ C) (x : X) :
      ‖K.indicator a x * u x‖ ≤ ‖K.indicator a x‖ * C := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hu x) (norm_nonneg _)
  have he (u : X → ℝ) (hu : ∀ x ∉ K, u x = 0) :
      (fun x => K.indicator a x * u x) = fun x => a x * u x := by
    funext x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
    · rw [hu x hx, mul_zero, mul_zero]
  have hi := hai.norm.mul_const C
  have hm (u : X → ℝ) (hu : AEStronglyMeasurable u μ) :
      AEStronglyMeasurable (fun x => K.indicator a x * u x) μ :=
    hai.aestronglyMeasurable.mul hu
  refine ⟨he g hg0 ▸ hi.mono' (hm g hgm) (Eventually.of_forall (hb g hgC)),
    fun j => he (gs j) (hgs0 j) ▸ hi.mono' (hm _ (hgsm j))
      (Eventually.of_forall (hb _ (hgsC j))), ?_⟩
  have ht := tendsto_integral_of_dominated_convergence (fun x => ‖K.indicator a x‖ * C)
    (fun j => hm _ (hgsm j)) hi (fun j => Eventually.of_forall (hb _ (hgsC j)))
    (hl.mono fun x hx => hx.const_mul (K.indicator a x))
  simpa only [he g hg0] using
    ht.congr (fun j => congrArg (fun u : X → ℝ => ∫ x, u x ∂μ) (he _ (hgs0 j)))

private theorem extend_smooth_identity {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {A : (Fin n → ℝ) → ℝ} {B : (Fin n → ℝ) → (Fin n → ℝ)} {D : Q → ℝ}
    {md mc : Measure Q} {c : ℝ}
    (hs : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      IntegrableOn (fun x => A x * φ x) (Q : Set _) ∧
      IntegrableOn (fun x => dot (B x) (fun i => fderiv ℝ φ x (Pi.single i 1))) (Q : Set _) ∧
      Integrable (fun x : Q => D x * φ x) md ∧ Integrable (fun x : Q => φ x) mc ∧
      (∫ x in (Q : Set _), A x * φ x) +
        (∫ x in (Q : Set _), dot (B x) (fun i => fderiv ℝ φ x (Pi.single i 1))) =
        (∫ x : Q, D x * φ x ∂md) + c * ∫ x : Q, φ x ∂mc)
    {φ : (Fin n → ℝ) → ℝ} {C : NNReal} (hφ : LipschitzWith C φ)
    (hc : HasCompactSupport φ) (hQ : tsupport φ ⊆ Q) :
    IntegrableOn (fun x => A x * φ x) (Q : Set _) ∧
    IntegrableOn (fun x => dot (B x) (fun i => fderiv ℝ φ x (Pi.single i 1))) (Q : Set _) ∧
    Integrable (fun x : Q => D x * φ x) md ∧ Integrable (fun x : Q => φ x) mc ∧
    (∫ x in (Q : Set _), A x * φ x) +
      (∫ x in (Q : Set _), dot (B x) (fun i => fderiv ℝ φ x (Pi.single i 1))) =
      (∫ x : Q, D x * φ x ∂md) + c * ∫ x : Q, φ x ∂mc := by
  obtain ⟨K, L, φs, hK, hKQ, hφK, hφs, hφsL, hφL, hlim, hDsC, hDC, hDlim⟩ :=
    lip_mollification hφ hc hQ
  obtain ⟨χ, hχ, hχc, hχQ, _, U, hU, hKU, _, hχ1⟩ :=
    exists_smooth_cutoff_eq_one Q.isOpen hK hKQ
  let μ := volume.restrict (Q : Set (Fin n → ℝ))
  let KQ : Set Q := Subtype.val ⁻¹' K
  have hKm : MeasurableSet K := hK.measurableSet
  have hKQm : MeasurableSet KQ := measurable_subtype_coe hKm
  obtain ⟨hA, _, hD, hmc, _⟩ := hs χ hχ hχc hχQ
  have hAi : IntegrableOn A K μ :=
    (hA.integrableOn).congr_fun (fun x hx => by simp only [hχ1 x (hKU hx), mul_one]) hKm
  have hDi : IntegrableOn D KQ md :=
    (hD.integrableOn).congr_fun (fun x hx => by simp only [hχ1 x (hKU hx), mul_one]) hKQm
  have hci : IntegrableOn (fun _ : Q => (1 : ℝ)) KQ mc :=
    (hmc.integrableOn).congr_fun (fun x hx => hχ1 x (hKU hx)) hKQm
  have hBi (i : Fin n) : IntegrableOn (fun x => B x i) K μ := by
    let ψ := fun x => χ x * x i
    have hψsupp : tsupport ψ ⊆ tsupport χ := tsupport_mul_subset_left
    have hψ : ContDiff ℝ ∞ ψ := hχ.mul (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)
    have hψc : HasCompactSupport ψ := hχc.of_isClosed_subset (isClosed_tsupport _) hψsupp
    have hi := (hs ψ hψ hψc (hψsupp.trans hχQ)).2.1
    refine hi.integrableOn.congr_fun (fun x hx => ?_) hKm
    have hEq : ψ =ᶠ[𝓝 x] fun y => y i :=
      Filter.mem_of_superset (hU.mem_nhds (hKU hx)) fun y hy => by simp [ψ, hχ1 y hy]
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).fderiv (x := x)
    dsimp only
    rw [hEq.fderiv_eq]
    change dot (B x) (fun k => fderiv ℝ
      (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)) x (Pi.single k 1)) = _
    rw [hproj]
    unfold dot
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Ne.symm hki]
    · simp
  have hφ0 (x : Fin n → ℝ) (hx : x ∉ K) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hφK h))
  have hφs0 (j : ℕ) (x : Fin n → ℝ) (hx : x ∉ K) : φs j x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx ((hφs j).2 h))
  have hD0 {g : (Fin n → ℝ) → ℝ} (hg : tsupport g ⊆ K) (x : Fin n → ℝ)
      (hx : x ∉ K) (i : Fin n) : fderiv ℝ g x (Pi.single i 1) = 0 := by
    rw [fderiv_eq_zero_of_notMem hg hx, zero_apply]
  have ⟨hiA, _, hlimA⟩ := weighted_limit hKm hAi hφ.continuous.aestronglyMeasurable
    (fun j => (hφs j).1.continuous.aestronglyMeasurable) hφ0 hφs0 hφL hφsL
    (Eventually.of_forall hlim)
  have ⟨hiD, _, hlimD⟩ := weighted_limit hKQm hDi
    (hφ.continuous.comp continuous_subtype_val).aestronglyMeasurable
    (fun j => ((hφs j).1.continuous.comp continuous_subtype_val).aestronglyMeasurable)
    (fun x hx => hφ0 x hx) (fun j x hx => hφs0 j x hx)
    (fun x : Q => hφL x) (fun j (x : Q) => hφsL j x) (Eventually.of_forall fun x => hlim x)
  have ⟨hic, _, hlimc⟩ := weighted_limit hKQm hci
    (hφ.continuous.comp continuous_subtype_val).aestronglyMeasurable
    (fun j => ((hφs j).1.continuous.comp continuous_subtype_val).aestronglyMeasurable)
    (fun x hx => hφ0 x hx) (fun j x hx => hφs0 j x hx)
    (fun x : Q => hφL x) (fun j (x : Q) => hφsL j x) (Eventually.of_forall fun x => hlim x)
  have hcoord (i : Fin n) := weighted_limit hKm (hBi i)
    ((measurable_fderiv_apply_const ℝ φ (Pi.single i 1)).aestronglyMeasurable)
    (fun j => (measurable_fderiv_apply_const ℝ (φs j) (Pi.single i 1)).aestronglyMeasurable)
    (fun x hx => hD0 hφK x hx i) (fun j x hx => hD0 (hφs j).2 x hx i)
    (fun x => hDC x i) (fun j x => hDsC j x i)
    ((ae_restrict_of_ae hDlim).mono fun _ hx => hx i)
  have hiB := integrable_finsetSum Finset.univ (fun i _ => (hcoord i).1)
  have hlimB : Tendsto (fun j => ∫ x, dot (B x) (fun i => fderiv ℝ (φs j) x (Pi.single i 1)) ∂μ)
      atTop (𝓝 (∫ x, dot (B x) (fun i => fderiv ℝ φ x (Pi.single i 1)) ∂μ)) := by
    unfold dot
    rw [integral_finsetSum _ (fun i _ => (hcoord i).1)]
    exact (tendsto_finsetSum Finset.univ fun i _ => (hcoord i).2.2).congr fun j =>
      (integral_finsetSum _ (fun i _ => (hcoord i).2.1 j)).symm
  refine ⟨hiA, hiB, hiD, by simpa only [Function.comp_apply, one_mul] using hic, ?_⟩
  simp only [Function.comp_apply, one_mul] at hlimc
  exact tendsto_nhds_unique (hlimA.add hlimB)
    ((hlimD.add (hlimc.const_mul c)).congr fun j =>
      (hs (φs j) (hφs j).1 (hK.of_isClosed_subset (isClosed_tsupport _) (hφs j).2)
        ((hφs j).2.trans hKQ)).2.2.2.2.symm)

private theorem distributional_lip {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {m : Radon.LocalSigned Q} (hm : m.neg = 0)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hw : fieldlem.WeakEquation Q b H m.pos m.neg)
    {φ : (Fin n → ℝ) → ℝ} {C : NNReal} (hφ : LipschitzWith C φ)
    (hc : HasCompactSupport φ) (hQ : tsupport φ ⊆ Q) :
    IntegrableOn (fun x => dot (b x (H x)) (WithLp.ofLp (smoothGradient φ x))) (Q : Set _) ∧
    ∫ x in (Q : Set _), dot (b x (H x)) (WithLp.ofLp (smoothGradient φ x)) =
      (∫ x : Q, φ x ∂m.pos) - ∫ x : Q, φ x ∂m.neg := by
  let : IsLocallyFiniteMeasure m.pos := m.pos_lf
  have hs (χ : (Fin n → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
      (hχQ : tsupport χ ⊆ Q) :
      IntegrableOn (fun x : Fin n → ℝ => (0 : ℝ) * χ x) (Q : Set _) ∧
      IntegrableOn (fun x => dot (b x (H x)) (fun k => fderiv ℝ χ x (Pi.single k 1))) (Q : Set _) ∧
      Integrable (fun x : Q => (1 : ℝ) * χ x) m.pos ∧ Integrable (fun x : Q => χ x) (0 : Measure
          Q) ∧
      (∫ x in (Q : Set _), (0 : ℝ) * χ x) +
        (∫ x in (Q : Set _), dot (b x (H x)) (fun k => fderiv ℝ χ x (Pi.single k 1))) =
        (∫ x : Q, (1 : ℝ) * χ x ∂m.pos) + (0 : ℝ) * ∫ x : Q, χ x ∂(0 : Measure Q) := by
    have hcc : HasCompactSupport (fun x : Q => χ x) := by
      have hsc : tsupport (fun x : Q => χ x) ⊆ Subtype.val ⁻¹' tsupport χ :=
        closure_minimal (fun _ hx => subset_closure hx)
          ((isClosed_tsupport χ).preimage continuous_subtype_val)
      have hcompact : IsCompact (Subtype.val ⁻¹' tsupport χ : Set Q) := by
        rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset]
        · exact hχc
        · exact fun x hx => ⟨⟨x, hχQ hx⟩, rfl⟩
      exact hcompact.of_isClosed_subset (isClosed_tsupport _) hsc
    have hi : Integrable (fun x : Q => χ x) m.pos :=
      (hχ.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (μ := m.pos) hcc
    obtain ⟨hb, he⟩ := hw χ hχ hχc hχQ
    simp only [hm, integral_zero_measure, sub_zero] at he
    simpa only [zero_mul, integral_zero, zero_add, one_mul, integrable_zero_measure, add_zero,
      integrableOn_zero, true_and, and_true] using And.intro hb (And.intro hi he)
  have he := extend_smooth_identity hs hφ hc hQ
  simp only [zero_mul, integral_zero, zero_add, one_mul, add_zero] at he
  simpa only [ofLp_smoothGradient, hm, integral_zero_measure, sub_zero] using ⟨he.2.1, he.2.2.2.2⟩

/-- `lem:cv-local#lip-test`: the local renormalized identity for smooth
tests extends to compact Lipschitz tests, including the distributional identity for `h ≡ 1`.
The local measure limit, capacitary decomposition, and truncation representative are written
in their defining form so this module can be used by the final lemma. -/
theorem lem_cv_local.lip_test {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (I : ℕ) (hI : 1 ≤ I) (mSeq : Fin I → ℕ → Radon.LocalSigned Q)
    (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (hL : SatisfiesLocalFluxAssumptions Q p hp hpn b I hI mSeq vSeq)
    (hnonneg : ∀ i j, (mSeq i j).neg = 0)
    (_hrec : IsCenteredFieldWithRecessionRate Q p hp hpn b)
    (m : Radon.LocalSigned Q)
    (hm : ∀ (i : Fin I) (φ : C_c(Q, ℝ)),
      Tendsto (fun j => (∫ x, φ x ∂(mSeq i j).pos) - ∫ x, φ x ∂(mSeq i j).neg)
        atTop (𝓝 ((∫ x, φ x ∂m.pos) - ∫ x, φ x ∂m.neg)))
    (i : Fin I) (v : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ))
    (hv : IsLocalFluxLimit Q p hp hpn (vSeq i) v H) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    (∀ md mc : Measure Q, m.pos = md + mc →
      (∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) → md E = 0) →
      (∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧ mc Nᶜ = 0) →
      ∀ vt : (Fin n → ℝ) → ℝ,
      (∀ (k : ℝ) (hk : 0 < k) (w : (Fin n → ℝ) → ℝ),
        IsQuasiContinuousOn p (Q : Set _) w →
        w =ᵐ[volume.restrict (Q : Set _)] (fun x => trunc k hk (v x)) →
        QuasiEverywhereOn p (Q : Set _) (fun x => trunc k hk (vt x) = w x)) →
      ∀ φ : (Fin n → ℝ) → ℝ, (∃ K : NNReal, LipschitzWith K φ) → HasCompactSupport φ →
      tsupport φ ⊆ Q →
      ∀ h : ℝ → ℝ, (∃ K : NNReal, LipschitzWith K h) → HasCompactSupport (deriv h) →
      ∃ hInf : ℝ, Tendsto h atTop (𝓝 hInf) ∧
      IntegrableOn (fun x => deriv h (v x) * φ x * dot (b x (H x)) (H x)) (Q : Set _) ∧
      IntegrableOn (fun x => h (v x) * dot (b x (H x)) (WithLp.ofLp (smoothGradient φ x)))
        (Q : Set _) ∧
      Integrable (fun x : Q => h (vt x) * φ x) md ∧ Integrable (fun x : Q => φ x) mc ∧
      (∫ x in (Q : Set _), deriv h (v x) * φ x * dot (b x (H x)) (H x)) +
        (∫ x in (Q : Set _), h (v x) * dot (b x (H x)) (WithLp.ofLp (smoothGradient φ x))) =
        (∫ x : Q, h (vt x) * φ x ∂md) + hInf * ∫ x : Q, φ x ∂mc) ∧
    (∀ φ : (Fin n → ℝ) → ℝ, (∃ K : NNReal, LipschitzWith K φ) → HasCompactSupport φ →
      tsupport φ ⊆ Q →
      IntegrableOn (fun x => dot (b x (H x)) (WithLp.ofLp (smoothGradient φ x))) (Q : Set _) ∧
      ∫ x in (Q : Set _), dot (b x (H x)) (WithLp.ofLp (smoothGradient φ x)) =
        (∫ x : Q, φ x ∂m.pos) - ∫ x : Q, φ x ∂m.neg) := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  obtain ⟨_, _, u, hu, huv, hnon, hriesz, hw, hrep, _⟩ :=
    lem_super Q p hp hpn b I hI mSeq vSeq hL hnonneg m hm i v H hv
  refine ⟨?_, fun φ ⟨C, hφ⟩ hc hQ => distributional_lip hnon hw hφ hc hQ⟩
  intro md mc hsplit hd hmPolar vt hvt φ ⟨C, hφ⟩ hc hQ h ⟨J, hh⟩ hh'
  obtain ⟨ν, Λ, hb⟩ := hL.1
  obtain ⟨_, _, hpot⟩ := thm_potential n p hp hpn ν Λ
  have hsStar : 1 < sStar n p hp hpn := by
    rw [sStar, lt_div_iff₀ (by linarith)]
    have hn : (0 : ℝ) < n := by linarith
    nlinarith [mul_pos hn (show 0 < p - 2 by linarith)]
  obtain ⟨_, _, hconv, _⟩ := hv
  have hv1 := (hconv 1 le_rfl hsStar).1
  have huvR : (fun x => (u x).toReal) =ᵐ[volume.restrict (Q : Set _)] v :=
    huv.mono fun x hx => by
      change (u x).toReal = v x
      exact (congrArg EReal.toReal hx).trans (EReal.toReal_coe _)
  have hu1 : MemSobolevLoc Q 1 le_rfl (fun x => (u x).toReal) H := by
    exact ⟨fun V hV hVQ => (hv1.1 V hV hVQ).ae_eq
      (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVQ) huvR.symm),
      hv1.2.1, hasWeakGradient_congr_ae hv1.2.2 huvR.symm (EventuallyEq.refl _ _)⟩
  have huvt : ∀ᵐ x : Q ∂md, (u x).toReal = vt x := by
    have hq := hrep (fun x => (vt x : EReal)) (fun k hk w hw hwae => by
      have ht := hvt k hk w hw hwae
      unfold QuasiEverywhereOn at ht ⊢
      refine isPolar_mono (fun x hx => ?_) ht
      obtain ⟨hxQ, hne⟩ := hx
      refine ⟨hxQ, fun he => hne ?_⟩
      simpa only [← EReal.coe_neg, ← EReal.coe_strictMono.monotone.map_min, ←
          EReal.coe_strictMono.monotone.map_max,
        EReal.toReal_coe, trunc, min_comm]
        using he.symm)
    unfold QuasiEverywhereOn at hq
    refine ae_of_isPolar_exception hd (isPolar_mono ?_ hq)
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨y.property, fun he => hy ?_⟩
    change (u (y : Fin n → ℝ)).toReal = vt y
    rw [← he.1, EReal.toReal_coe]
  have hpote := (hpot Q b hb).2.2.2.2 u hu m.pos hriesz md mc hsplit hd hmPolar H hu1
  obtain ⟨hInf, hhInf, _⟩ := hpote 0 contDiff_zero_fun .zero
    (by simp only [tsupport_zero, Set.empty_subset]) h J hh hh'
  refine ⟨hInf, hhInf, ?_⟩
  let A := fun x => deriv h (v x) * dot (b x (H x)) (H x)
  let B := fun x => h (v x) • b x (H x)
  let D := fun x : Q => h (vt x)
  have hscalar (χ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
      dot (B x) (fun k => fderiv ℝ χ x (Pi.single k 1)) =
        h (v x) * dot (b x (H x)) (fun k => fderiv ℝ χ x (Pi.single k 1)) := by
    simp only [B, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hterm (χ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
      A x * χ x = deriv h (v x) * χ x * dot (b x (H x)) (H x) := by
    dsimp only [A]
    ring
  have hs (χ : (Fin n → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
      (hχQ : tsupport χ ⊆ Q) :
      IntegrableOn (fun x => A x * χ x) (Q : Set _) ∧
      IntegrableOn (fun x => dot (B x) (fun k => fderiv ℝ χ x (Pi.single k 1))) (Q : Set _) ∧
      Integrable (fun x : Q => D x * χ x) md ∧ Integrable (fun x : Q => χ x) mc ∧
      (∫ x in (Q : Set _), A x * χ x) +
        (∫ x in (Q : Set _), dot (B x) (fun k => fderiv ℝ χ x (Pi.single k 1))) =
        (∫ x : Q, D x * χ x ∂md) + hInf * ∫ x : Q, χ x ∂mc := by
    obtain ⟨l, hl, hA, hB, hD, hc, he⟩ :=
      hpote χ hχ hχc hχQ h J hh hh'
    have hAeq : (fun x => deriv h (u x).toReal * χ x * dot (b x (H x)) (H x))
        =ᵐ[volume.restrict (Q : Set _)] (fun x => A x * χ x) :=
      huvR.mono fun x hx => by simp only [hterm, hx]
    have hBeq : (fun x => h (u x).toReal * dot (b x (H x)) (fun k => fderiv ℝ χ x (Pi.single k 1)))
        =ᵐ[volume.restrict (Q : Set _)] (fun x => dot (B x) (fun k => fderiv ℝ χ x (Pi.single k
            1))) :=
      huvR.mono fun x hx => by simp only [hscalar, hx]
    have hDeq : (fun x : Q => h (u x).toReal * χ x) =ᵐ[md] (fun x : Q => D x * χ x) :=
      huvt.mono fun x hx => by simp only [D, hx]
    refine ⟨hA.congr hAeq, hB.congr hBeq, hD.congr hDeq, hc, ?_⟩
    simpa only [integral_congr_ae hAeq, integral_congr_ae hBeq, integral_congr_ae hDeq,
      tendsto_nhds_unique hl hhInf] using he
  simpa only [hterm, hscalar, ofLp_smoothGradient, D] using extend_smooth_identity hs hφ hc hQ

end PLaplace.Paper

end
