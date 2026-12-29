/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.CvLocal.LipTest
public import LeanPool.SolaUnique.Paper.Prelim.Ramps

import LeanPool.SolaUnique.Paper.Prelim.Chain
import LeanPool.SolaUnique.Paper.Prelim.Qc
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.Sobolev.ConjugateExponent
import LeanPool.SolaUnique.Library.Common.Sobolev.MollifierSequence
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import all LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.AmbientDensity
import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Compact Sobolev tests (`lem:cv-local#sobolev-test`)

Bounded Sobolev mollification extends the renormalized identity
to compactly supported Sobolev tests, with the quasi continuous representative on the
diffuse measure.
-/

public section

open Filter MeasureTheory Topology
open scoped CompactlySupported ContDiff Convolution ENNReal

namespace PLaplace.Paper

private theorem gradient_zero_off_compact {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] {ψ : (Fin n → ℝ) → ℝ} {Ψ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hψ : MemSobolev Q p Fact.out ψ Ψ) {K : Set (Fin n → ℝ)} (hK : IsClosed K)
    (hψK : ∀ᵐ x ∂volume.restrict (Q : Set _), x ∉ K → ψ x = 0) :
    ∀ᵐ x ∂volume.restrict (Q : Set _), x ∉ K → Ψ x = 0 := by
  obtain ⟨w, hw, hwg⟩ := exists_sobolev_of_memSobolev Fact.out hψ
  have hwK : ∀ᵐ x ∂volume.restrict (Q : Set _), x ∉ K → w.value x = 0 := by
    filter_upwards [hw, hψK] with x hx hKx hn
    exact hx.trans (hKx hn)
  filter_upwards [P3_grad_ae_eq_zero w hK hwK, hwg] with x hx hg hn
  rw [← hg, hx hn]
  rfl

private theorem bounded_mollification {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] {ψ : (Fin n → ℝ) → ℝ} {Ψ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hψ : MemSobolev Q p Fact.out ψ Ψ) (hbounded : MemLp ψ ⊤ (volume.restrict (Q : Set _)))
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKQ : K ⊆ Q)
    (hψK : ∀ᵐ x ∂volume.restrict (Q : Set _), x ∉ K → ψ x = 0) :
    ∃ (S : Set (Fin n → ℝ)) (L : ℝ) (ψs : ℕ → (Fin n → ℝ) → ℝ),
      let Gs := fun j x i => fderiv ℝ (ψs j) x (Pi.single i 1)
      IsCompact S ∧ S ⊆ Q ∧ K ⊆ S ∧
      (∀ j, ContDiff ℝ ∞ (ψs j) ∧ tsupport (ψs j) ⊆ S) ∧
      (∀ j x, ‖ψs j x‖ ≤ L) ∧
      (∀ᵐ x ∂volume.restrict (Q : Set _),
        Tendsto (fun j => ψs j x) atTop (𝓝 (ψ x))) ∧
      Tendsto (fun j => eLpNorm (ψs j - ψ) (ENNReal.ofReal p) (volume.restrict (Q : Set _)))
        atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (Gs j - Ψ) (ENNReal.ofReal p) (volume.restrict (Q : Set _)))
        atTop (𝓝 0) := by
  let μ := volume.restrict (Q : Set (Fin n → ℝ))
  have hp : 1 ≤ p := Fact.out
  have hp' := ENNReal.one_le_ofReal.2 hp
  obtain ⟨w, hw, hwg⟩ := exists_sobolev_of_memSobolev hp hψ
  have hwK : ∀ᵐ x ∂μ, x ∉ K → w.value x = 0 := by
    filter_upwards [hw, hψK] with x hx hKx hn
    exact hx.trans (hKx hn)
  obtain ⟨Z, hZ⟩ := exists_zeroExtension Q p
  let z := Z ⟨w, mem_zeroTraceSubspace_of_isCompact w hK hKQ hwK⟩
  let a := K.indicator ψ
  let G := fun x => WithLp.ofLp (z.grad x)
  obtain ⟨hz, hzG⟩ := hZ ⟨w, mem_zeroTraceSubspace_of_isCompact w hK hKQ hwK⟩
  have haz : (⇑z.value : (Fin n → ℝ) → ℝ) =ᵐ[volume] a := by
    refine hz.trans ?_
    have h := (ae_restrict_iff' Q.isOpen.measurableSet).1 (hw.and hψK)
    filter_upwards [h] with x hx
    by_cases hQx : x ∈ (Q : Set (Fin n → ℝ))
    · obtain ⟨he, ho⟩ := hx hQx
      rw [Set.indicator_of_mem hQx, he]
      by_cases hkx : x ∈ K
      · exact (Set.indicator_of_mem hkx _).symm
      · simp only [a, Set.indicator_of_notMem hkx, ho hkx]
    · simp only [Set.indicator_of_notMem hQx, a, Set.indicator_of_notMem (fun hkx => hQx (hKQ hkx))]
  have haψ : a =ᵐ[μ] ψ := by
    filter_upwards [hψK] with x hx
    by_cases hkx : x ∈ K
    · exact Set.indicator_of_mem hkx _
    · simp only [a, Set.indicator_of_notMem hkx, hx hkx]
  have hGΨ : G =ᵐ[μ] Ψ := by
    filter_upwards [ae_restrict_of_ae hzG, hwg, ae_restrict_mem Q.isOpen.measurableSet] with x
        hx hg hQx
    change WithLp.ofLp (z.grad x) = Ψ x
    rw [hx, Set.indicator_of_mem hQx, hg]
  have ha := (X9_memLp_top (Lp.memLp z.value)).ae_eq haz
  have hG : MemLp G (ENNReal.ofReal p) volume :=
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' (X9_memLp_top (Lp.memLp
        z.grad))
  have hW : HasWeakGradient (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) a G :=
    hasWeakGradient_congr_ae z.property (X9_ae_eq_top' haz) (EventuallyEq.refl _ _)
  obtain ⟨δ, hδ, hδQ⟩ := hK.exists_cthickening_subset_open Q.isOpen hKQ
  let S := Metric.cthickening δ K
  have hr : Tendsto (fun j => (mollifierBumpAtLevel n j).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds hδ))
  have hshift : Tendsto (fun j : ℕ => j + N) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right j N) tendsto_id
  let ψs := fun j => mollifyAtLevel (j + N) a
  let Gs := fun j x i => fderiv ℝ (ψs j) x (Pi.single i 1)
  have hconvG (j : ℕ) :
      Gs j = (mollifierBumpAtLevel n (j + N)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
          volume] G := by
    funext x i
    exact fderiv_mollify hW (by simp) (by simp) (ha.locallyIntegrable hp') (hG.locallyIntegrable
        hp')
      _ x (by simp) i
  let L := (eLpNorm ψ ⊤ μ).toReal
  have hψL : ∀ᵐ x ∂μ, |ψ x| ≤ L := by
    filter_upwards [ae_le_eLpNormEssSup (f := ψ) (μ := μ)] with x hx
    rw [← eLpNorm_exponent_top hbounded.aestronglyMeasurable] at hx
    simpa only [toReal_eNorm, Real.norm_eq_abs] using ENNReal.toReal_mono
        hbounded.eLpNorm_lt_top.ne hx
  have haL : ∀ᵐ x ∂volume, |a x| ≤ L := by
    filter_upwards [(ae_restrict_iff' Q.isOpen.measurableSet).1 hψL] with x hx
    by_cases hkx : x ∈ K
    · simp only [a, Set.indicator_of_mem hkx]
      exact hx (hKQ hkx)
    · simp only [a, Set.indicator_of_notMem hkx, abs_zero]
      exact ENNReal.toReal_nonneg
  have hsupp (j : ℕ) : tsupport (ψs j) ⊆ S :=
    (tsupport_mollify_subset (mollifierBumpAtLevel n (j + N))
      (fun x hx => Set.indicator_of_notMem hx _)).trans
      (Metric.cthickening_mono (hN _ (Nat.le_add_left N j)).le _)
  refine ⟨S, L, ψs, hK.cthickening, hδQ, fun _ hx => Metric.self_subset_cthickening _ hx,
    fun j => ⟨contDiff_mollifyAtLevel _ (ha.locallyIntegrable hp'), hsupp j⟩,
    fun j x => by simpa only [Real.norm_eq_abs, x9Conv, ψs] using X9_abs_conv_le (j + N) haL x,
        ?_, ?_, ?_⟩
  · have hlim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
      (K := 2) hr (Eventually.of_forall fun j => by
        change 1 / ((j : ℝ) + 1) ≤ 2 * (1 / (2 * ((j : ℝ) + 1)))
        field_simp
        rfl) (ha.locallyIntegrable hp')
    filter_upwards [ae_restrict_of_ae hlim, haψ] with x hx he
    rw [← he]
    change Tendsto ((fun k => mollifyAtLevel k a x) ∘ (fun j : ℕ => j + N)) atTop (𝓝 (a x))
    exact hx.comp hshift
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_mollify hp' ENNReal.ofReal_ne_top hr ha).comp hshift) (fun _ => zero_le) fun j => ?_
    change eLpNorm (ψs j - ψ) _ μ ≤ eLpNorm (ψs j - a) _ volume
    exact (le_of_eq (eLpNorm_congr_ae (haψ.mono fun x hx => by simp only [Pi.sub_apply, hx]))).trans
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_mollify hp' ENNReal.ofReal_ne_top hr hG).comp hshift) (fun _ => zero_le) fun j => ?_
    change eLpNorm (Gs j - Ψ) _ μ ≤ eLpNorm
      ((mollifierBumpAtLevel n (j + N)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G
          - G)
      _ volume
    rw [← hconvG]
    exact (le_of_eq (eLpNorm_congr_ae (hGΨ.mono fun x hx => by simp only [Pi.sub_apply, hx]))).trans
      (eLpNorm_mono_measure _ Measure.restrict_le_self)

private theorem weighted_sobolev_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K : Set X} (hK : MeasurableSet K) {a g : X → ℝ} {gs : ℕ → X → ℝ} {L : ℝ}
    (ha : IntegrableOn a K μ) (hm : ∀ j, AEStronglyMeasurable (gs j) μ)
    (h0 : ∀ j x, x ∉ K → gs j x = 0) (hL : ∀ j x, ‖gs j x‖ ≤ L)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun j => gs j x) atTop (𝓝 (g x))) :
    Integrable (fun x => a x * g x) μ ∧
      Tendsto (fun j => ∫ x, a x * gs j x ∂μ) atTop (𝓝 (∫ x, a x * g x ∂μ)) := by
  have hai : Integrable (K.indicator a) μ := (integrable_indicator_iff hK).2 ha
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun j => K.indicator a x * gs j x) atTop
      (𝓝 (K.indicator a x * g x)) := hl.mono fun x hx => hx.const_mul _
  have hb : ∀ j x, ‖K.indicator a x * gs j x‖ ≤ ‖K.indicator a x‖ * L := by
    intro j x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hL _ _) (norm_nonneg _)
  have he (j : ℕ) : (fun x => K.indicator a x * gs j x) = fun x => a x * gs j x := by
    funext x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
    · rw [h0 j x hx, mul_zero, mul_zero]
  have hg : (fun x => K.indicator a x * g x) =ᵐ[μ] (fun x => a x * g x) := by
    filter_upwards [hl] with x hx
    by_cases hxK : x ∈ K
    · simp [Set.indicator_of_mem hxK]
    · have hzero : (fun j => gs j x) = fun _ => 0 := funext fun j => h0 j x hxK
      have heq : g x = 0 := tendsto_nhds_unique (hzero ▸ hx) tendsto_const_nhds
      simp only [heq, mul_zero]
  have hi := hai.norm.mul_const L
  have hms (j : ℕ) := hai.aestronglyMeasurable.mul (hm j)
  have ht := tendsto_integral_of_dominated_convergence (fun x => ‖K.indicator a x‖ * L)
    hms hi (fun j => Eventually.of_forall (hb j)) hlim
  have hint := hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hms hlim)
    (hlim.mono fun x hx => le_of_tendsto_of_tendsto' hx.norm tendsto_const_nhds fun j => hb j x)
  exact ⟨hint.congr hg, by
    simpa only [integral_congr_ae hg] using
      ht.congr (fun j => congrArg (fun u : X → ℝ => ∫ x, u x ∂μ) (he j))⟩

private theorem dot_limit {n : ℕ} {μ : Measure (Fin n → ℝ)} {P R : ENNReal}
    [Fact (1 ≤ P)] [ENNReal.HolderTriple P R 1]
    {F G : (Fin n → ℝ) → (Fin n → ℝ)} {Gs : ℕ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : MemLp F R μ) (hG : MemLp G P μ) (hGs : ∀ j, MemLp (Gs j) P μ)
    (hl : Tendsto (fun j => eLpNorm (Gs j - G) P μ) atTop (𝓝 0)) :
    Integrable (fun x => dot (F x) (G x)) μ ∧
      Tendsto (fun j => ∫ x, dot (F x) (Gs j x) ∂μ) atTop (𝓝 (∫ x, dot (F x) (G x) ∂μ)) := by
  let gc (i : Fin n) (x : Fin n → ℝ) := G x i
  let gcs (i : Fin n) (j : ℕ) (x : Fin n → ℝ) := Gs j x i
  let fc (i : Fin n) (x : Fin n → ℝ) := F x i
  have hg (i : Fin n) : MemLp (gc i) P μ := (memLp_pi_iff.1 hG) i
  have hgs (i : Fin n) (j : ℕ) : MemLp (gcs i j) P μ := (memLp_pi_iff.1 (hGs j)) i
  have hf (i : Fin n) : MemLp (fc i) R μ := (memLp_pi_iff.1 hF) i
  have hint (i : Fin n) {g : (Fin n → ℝ) → ℝ} (hg : MemLp g P μ) :
      Integrable (fun x => g x * fc i x) μ :=
    memLp_one_iff_integrable.1 (MemLp.of_bilin (fun a c : ℝ => a * c) 1 hg (hf i)
      continuous_mul (Eventually.of_forall fun x => by rw [nnNorm_mul, one_mul]))
  have hlim (i : Fin n) : Tendsto (fun j => ∫ x, gcs i j x * fc i x ∂μ)
      atTop (𝓝 (∫ x, gc i x * fc i x ∂μ)) := by
    obtain ⟨ℓ, hℓ⟩ := exists_pairing (p := P) (hf i)
    have hgc : Tendsto (fun j => (hgs i j).toLp (gcs i j)) atTop (𝓝 ((hg i).toLp (gc i))) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le)
          fun j => ?_
      calc
        _ = eLpNorm (gcs i j - gc i) P μ := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [Lp.coeFn_sub ((hgs i j).toLp (gcs i j)) ((hg i).toLp (gc i)),
            (hgs i j).coeFn_toLp, (hg i).coeFn_toLp] with x _ h₂ h₃
          simp only [Pi.sub_apply, h₂, h₃]
        _ ≤ eLpNorm (Gs j - G) P μ :=
          eLpNorm_mono_ae ((hgs i j).sub (hg i)).aestronglyMeasurable
            (Eventually.of_forall fun x => norm_le_pi_norm ((Gs j - G) x) i)
    have hrepr (g : (Fin n → ℝ) → ℝ) (hg : MemLp g P μ) :
        ℓ (hg.toLp g) = ∫ x, g x * fc i x ∂μ :=
      (hℓ _).trans (integral_congr_ae (hg.coeFn_toLp.mono fun x hx => by simp only [hx]))
    simpa only [hrepr, Function.comp_def] using (ℓ.continuous.tendsto _).comp hgc
  have he (g : (Fin n → ℝ) → (Fin n → ℝ)) :
      (fun x => dot (F x) (g x)) = fun x => ∑ i, g x i * fc i x := by
    funext x
    simp only [dot, fc, mul_comm]
  refine ⟨he G ▸ ?_, ?_⟩
  · exact integrable_finsetSum Finset.univ (fun i _ => hint i (hg i))
  · simp only [he]
    rw [integral_finsetSum _ (fun i _ => hint i (hg i))]
    exact (tendsto_finsetSum Finset.univ fun i _ => hlim i).congr fun j =>
      (integral_finsetSum _ (fun i _ => hint i (hgs i j))).symm

private theorem memLp_of_integrable_length_power {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {p : ℝ} (hp : 0 < p) {H : (Fin n → ℝ) → Fin n → ℝ}
    (hmeas : AEStronglyMeasurable H μ) (hInt : Integrable (fun x => len (H x) ^ p) μ) :
    MemLp H (ENNReal.ofReal p) μ := by
  refine (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.2 hp).ne'
    ENNReal.ofReal_ne_top).1 ?_
  rw [ENNReal.toReal_ofReal hp.le]
  exact hInt.mono' (hmeas.norm.aemeasurable.pow_const _).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_le_len _) hp.le)

private theorem memSobolevLoc_of_memSobolev {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} {hp1 : 1 ≤ p} {a : (Fin n → ℝ) → ℝ} {Y : (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : MemSobolev Q p hp1 a Y) : MemSobolevLoc Q p hp1 a Y :=
  ⟨fun _ _ hV => ha.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
    fun _ _ hV => ha.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
    ha.2.2⟩

private theorem dot_indicator_eq {n : ℕ} {S : Set (Fin n → ℝ)} {F G : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : ∀ x ∉ S, G x = 0) :
    (fun x => dot (S.indicator F x) (G x)) = fun x => dot (F x) (G x) := by
  funext x
  by_cases hxS : x ∈ S
  · simp only [Set.indicator_of_mem hxS]
  · simp [h x hxS, dot]

/-- The product of a cutoff composition `f ∘ v` and a bounded Sobolev function `ψ`: the weak chain
rule identifies the derivative, and the `Lᵖ` bound for the gradient of the truncation of `v`
upgrades it to a local `Lᵖ` function. -/
private theorem memSobolevLoc_cutoff_mul {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    (hp : 2 < p) (hpn : p < n) (hp1 : 1 ≤ p) {f : ℝ → ℝ} {C : NNReal} (hf : LipschitzWith C f)
    {M k : ℝ} (hM : ∀ t, ‖f t‖ ≤ M) (hf'0 : ∀ {t : ℝ}, ¬ |t| < k → deriv f t = 0)
    {v : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hHkp : ∀ {T : Set (Fin n → ℝ)}, IsCompact T → T ⊆ Q →
      MemLp (fun x => if |v x| < k then H x else 0) (ENNReal.ofReal p) (volume.restrict T))
    (hfv1 : MemSobolevLoc Q 1 le_rfl (fun x => f (v x)) (fun x => deriv f (v x) • H x))
    {ψ : (Fin n → ℝ) → ℝ} {Ψ : (Fin n → ℝ) → (Fin n → ℝ)} (hψ : MemSobolevLoc Q p hp1 ψ Ψ)
    (hbounded : MemLp ψ ⊤ (volume.restrict (Q : Set _))) :
    MemSobolevLoc Q p hp1 (fun x => f (v x) * ψ x)
      (fun x => (deriv f (v x) * ψ x) • H x + f (v x) • Ψ x) := by
  have hfv : MemSobolevLoc Q p hp1 (fun x => f (v x)) (fun x => deriv f (v x) • H x) := by
    refine ⟨?_, ?_, hfv1.2.2⟩
    · intro V hV hVQ
      let : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
        isFiniteMeasure_restrict.2
          ((measure_mono subset_closure).trans_lt hV.measure_lt_top).ne
      exact MemLp.of_bound (hfv1.1 V hV hVQ).aestronglyMeasurable M
        (Eventually.of_forall fun x => hM _)
    · intro V hV hVQ
      have hY := (hHkp hV hVQ).mono_measure (Measure.restrict_mono subset_closure le_rfl)
      refine (hY.norm.const_mul (C : ℝ)).of_le (hfv1.2.1 V hV hVQ).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      by_cases hx : |v x| < k
      · simp only [ite_eq_left hx, norm_smul, norm_mul, norm_norm,
          Real.norm_of_nonneg C.coe_nonneg]
        exact mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz hf) (norm_nonneg _)
      · simp only [hf'0 hx, zero_smul, norm_zero]
        exact norm_nonneg _
  have h := (lem_chain Q p hp hpn).2.2.2.2 (fun x => f (v x)) ψ
    (fun x => deriv f (v x) • H x) Ψ hfv hψ
    (fun V hV hVQ => memLp_top_of_bound (hfv.1 V hV hVQ).aestronglyMeasurable M
      (Eventually.of_forall fun x => hM _))
    (fun _ _ hVQ => hbounded.mono_measure (Measure.restrict_mono (subset_closure.trans hVQ)
        le_rfl))
  exact memSobolevLoc_congr h.1 (fun _ _ => rfl) (Eventually.of_forall fun x => by
    simp only [smul_smul, mul_comm, add_comm])

/-- `lem:cv-local#sobolev-test`: the local renormalized identity for
compact Lipschitz tests extends to bounded compact Sobolev tests. The gradient of the product
is expressed by the compact-value chain and product formula. -/
theorem lem_cv_local.sobolev_test {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (I : ℕ) (hI : 1 ≤ I) (mSeq : Fin I → ℕ → Radon.LocalSigned Q)
    (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (hL : SatisfiesLocalFluxAssumptions Q p hp hpn b I hI mSeq vSeq)
    (hnonneg : ∀ i j, (mSeq i j).neg = 0)
    (hrec : IsCenteredFieldWithRecessionRate Q p hp hpn b)
    (m : Radon.LocalSigned Q)
    (hm : ∀ (i : Fin I) (φ : C_c(Q, ℝ)),
      Tendsto (fun j => (∫ x, φ x ∂(mSeq i j).pos) - ∫ x, φ x ∂(mSeq i j).neg)
        atTop (𝓝 ((∫ x, φ x ∂m.pos) - ∫ x, φ x ∂m.neg)))
    (i : Fin I) (v : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ))
    (hv : IsLocalFluxLimit Q p hp hpn (vSeq i) v H) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∀ md mc : Measure Q, m.pos = md + mc →
      (∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) → md E = 0) →
      (∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧ mc Nᶜ = 0) →
      ∀ vt : (Fin n → ℝ) → ℝ,
      (∀ (k : ℝ) (hk : 0 < k) (w : (Fin n → ℝ) → ℝ),
        IsQuasiContinuousOn p (Q : Set _) w →
        w =ᵐ[volume.restrict (Q : Set _)] (fun x => trunc k hk (v x)) →
        QuasiEverywhereOn p (Q : Set _) (fun x => trunc k hk (vt x) = w x)) →
      ∀ f : ℝ → ℝ, IsLipc f →
      ∀ (ψ : (Fin n → ℝ) → ℝ) (Ψ : (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolev Q p (by linarith) ψ Ψ → MemLp ψ ⊤ (volume.restrict (Q : Set _)) →
      (∃ K : Set (Fin n → ℝ), IsCompact K ∧ K ⊆ Q ∧
        ∀ᵐ x ∂volume.restrict (Q : Set _), x ∉ K → ψ x = 0) →
      ∀ ψt : (Fin n → ℝ) → ℝ,
      IsQuasiContinuousOn p (Q : Set _) ψt → ψt =ᵐ[volume.restrict (Q : Set _)] ψ →
      MemSobolevLoc Q p (by linarith) (fun x => f (v x) * ψ x)
        (fun x => (deriv f (v x) * ψ x) • H x + f (v x) • Ψ x) ∧
      IntegrableOn (fun x => dot (b x (H x)) ((deriv f (v x) * ψ x) • H x + f (v x) • Ψ x))
        (Q : Set _) ∧
      Integrable (fun x : Q => f (vt x) * ψt x) md ∧
      ∫ x in (Q : Set _), dot (b x (H x)) ((deriv f (v x) * ψ x) • H x + f (v x) • Ψ x) =
        ∫ x : Q, f (vt x) * ψt x ∂md := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  let μ := volume.restrict (Q : Set (Fin n → ℝ))
  have hp1 : 1 ≤ p := Fact.out
  intro md mc hsplit hd hmPolar vt hvt f ⟨⟨C, hf⟩, hfc⟩ ψ Ψ hψ hbounded
    ⟨K, hK, hKQ, hψK⟩ ψt hψt hψt_eq
  obtain ⟨S, L, ψs, hS, hSQ, hKS, hψs, hψsL, hψlim, hψLp, hΨLp⟩ :=
    bounded_mollification hψ hbounded hK hKQ hψK
  let Gs := fun j x k => fderiv ℝ (ψs j) x (Pi.single k 1)
  have hc (j : ℕ) : HasCompactSupport (ψs j) :=
    hS.of_isClosed_subset (isClosed_tsupport _) (hψs j).2
  have hψGs (j : ℕ) : MemSobolev Q p hp1 (ψs j) (Gs j) := by
    refine ⟨((hψs j).1.continuous.memLp_of_hasCompactSupport (μ := volume) (hc j)).restrict _,
      memLp_pi_iff.2 fun k => ?_, hasWeakGradient_of_contDiff (hψs j).1⟩
    exact (((hψs j).1.continuous_fderiv (by simp)).clm_apply continuous_const
      |>.memLp_of_hasCompactSupport (μ := volume) ((hc j).fderiv_apply (𝕜 := ℝ) _)).restrict _
  obtain ⟨τ, hτ, hq⟩ := (lem_qc p hp hpn).2.2.2.2.1 Q ψ Ψ ψs Gs
    (memSobolevLoc_of_memSobolev hψ)
    (fun j => memSobolevLoc_of_memSobolev (hψGs j)) (fun V _ hV => by
      have hμ : volume.restrict (V : Set (Fin n → ℝ)) ≤ μ :=
        Measure.restrict_mono (subset_closure.trans hV) le_rfl
      exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hψLp
        (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ hμ),
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hΨLp
          (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ hμ)⟩)
  have hqd : ∀ᵐ x : Q ∂md, Tendsto (fun j => ψs (τ j) x) atTop (𝓝 (ψt x)) := by
    have hq' := hq ψt ψs hψt hψt_eq (fun j =>
      isQuasiContinuousOn_of_continuous (by linarith) (Q : Set _) (hψs j).1.continuous)
      (fun _ => EventuallyEq.refl _ _)
    unfold QuasiEverywhereOn at hq'
    exact ae_of_isPolar_exception hd (isPolar_mono (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x.property, hx⟩) hq')
  obtain ⟨k, hk, hkf⟩ := hfc.isBounded.subset_ball_lt 0 (0 : ℝ)
  have hf0 {t : ℝ} (ht : ¬ |t| < k) : f t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => ht (by simpa [Real.norm_eq_abs] using hkf h))
  have hf'0 {t : ℝ} (ht : ¬ |t| < k) : deriv f t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => ht (by
      simpa [Real.norm_eq_abs] using hkf (tsupport_deriv_subset h)))
  have hfInf : Tendsto f atTop (𝓝 0) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop k] with t ht
    exact (hf0 (by rw [abs_of_pos (hk.trans ht)]; exact not_lt_of_ge ht.le)).symm)
  have hLip := (lem_cv_local.lip_test Q p hp hpn b I hI mSeq vSeq hL hnonneg hrec m hm i v H hv).1
    md mc hsplit hd hmPolar vt hvt
  let A := fun x => deriv f (v x) * dot (b x (H x)) (H x)
  let F := fun x => f (v x) • b x (H x)
  let D := fun x : Q => f (vt x)
  obtain ⟨χ, hχ, hχc, hχQ, _, U, _, hSU, _, hχ1⟩ :=
    exists_smooth_cutoff_eq_one Q.isOpen hS hSQ
  obtain ⟨Cχ, hχlip⟩ := hχ.lipschitzWith_of_hasCompactSupport hχc (by simp)
  obtain ⟨_, _, hχtest⟩ := hLip χ ⟨Cχ, hχlip⟩ hχc hχQ f ⟨C, hf⟩ hfc.deriv
  have hAi : IntegrableOn A S μ := hχtest.1.integrableOn.congr_fun
    (fun x hx => by simp only [A, hχ1 x (hSU hx), mul_one]) hS.measurableSet
  have hDi : IntegrableOn D (Subtype.val ⁻¹' S : Set Q) md :=
    hχtest.2.2.1.integrableOn.congr_fun
      (fun x hx => by simp only [D, hχ1 x (hSU hx), mul_one])
      (measurable_subtypeVal hS.measurableSet)
  have hψs0 (j : ℕ) (x : Fin n → ℝ) (hx : x ∉ S) : ψs j x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx ((hψs j).2 h))
  have ⟨hiA, hlA⟩ := weighted_sobolev_limit (μ := μ) hS.measurableSet hAi
    (fun j => (hψs (τ j)).1.continuous.aestronglyMeasurable)
    (fun j => hψs0 (τ j)) (fun j => hψsL (τ j))
    (hψlim.mono fun _ hx => hx.comp hτ.tendsto_atTop)
  have ⟨hiD, hlD⟩ := weighted_sobolev_limit (measurable_subtypeVal hS.measurableSet) hDi
    (fun j => ((hψs (τ j)).1.continuous.comp continuous_subtypeVal).aestronglyMeasurable)
    (fun j x hx => hψs0 (τ j) x hx) (fun j (x : Q) => hψsL (τ j) x) hqd
  -- On the values where the multiplier is nonzero, the flux is the flux of a truncation.
  have hsStar : 1 < sStar n p hp hpn := by
    rw [sStar, lt_div_iff₀ (by linarith)]
    have hn : (0 : ℝ) < n := by linarith
    nlinarith [mul_pos hn (show 0 < p - 2 by linarith)]
  obtain ⟨_, henergy, _⟩ := lem_super Q p hp hpn b I hI mSeq vSeq hL hnonneg m hm i v H hv
  obtain ⟨_, _, hconv, _⟩ := hv
  have hv1 := (hconv 1 le_rfl hsStar).1
  let Hk := fun x => if |v x| < k then H x else 0
  have htr : MemSobolevLoc Q 1 le_rfl (fun x => trunc k hk (v x)) Hk :=
    ((lem_chain Q p hp hpn).2.1 v H hv1).2 k hk
  have hHkp {T : Set (Fin n → ℝ)} (hT : IsCompact T) (hTQ : T ⊆ Q) :
      MemLp Hk (ENNReal.ofReal p) (volume.restrict T) := by
    obtain ⟨_, _, hen⟩ := henergy T hT hTQ
    have hInt := (hen k hk Hk htr).1
    have hmeas := (memLp_of_isCompact htr.2.1 hT hTQ).aestronglyMeasurable
    exact memLp_of_integrable_length_power (by linarith : 0 < p) hmeas hInt
  -- The weak chain rule identifies the derivative, and the truncation estimate upgrades it
  -- to local Lᵖ on the support of the derivative of the multiplier.
  obtain ⟨M, hM⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have hprod := memSobolevLoc_cutoff_mul hp hpn hp1 hf hM hf'0 hHkp
    (((lem_chain Q p hp hpn).2.1 v H hv1).1 C f hf) (memSobolevLoc_of_memSobolev hψ) hbounded
  let R := ENNReal.ofReal (p / (p - 1))
  have hFp : MemLp F R (volume.restrict S) := by
    obtain ⟨ν, Λ, hb⟩ := hL.1
    have hμS : volume.restrict S ≤ μ := Measure.restrict_mono hSQ le_rfl
    have hmeas := aestronglyMeasurable_comp_of_caratheodory
      (fun z => (hb.1.1 z).mono_measure hμS) (ae_mono hμS hb.1.2)
      (memLp_of_isCompact hv1.2.1 hS hSQ).aestronglyMeasurable
    have hmf := hf.continuous.comp_aestronglyMeasurable (memLp_of_isCompact hv1.1 hS
        hSQ).aestronglyMeasurable
    have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
    have hΛ0 : 0 ≤ Λ := zero_le_one.trans hb.2.2.2.1
    have hpw := (memLp_len (hHkp hS hSQ)).norm_rpow_div (q := ENNReal.ofReal (p - 1))
      (.inr (ENNReal.ofReal_pos.2 (by linarith)).ne') ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (show 0 ≤ p - 1 by linarith),
      ← ENNReal.ofReal_div_of_pos (show 0 < p - 1 by linarith)] at hpw
    refine (hpw.const_mul (M * Λ)).of_le (hmf.smul hmeas) ?_
    filter_upwards [ae_mono hμS hb.2.2.2.2] with x hx
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hM0 hΛ0),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (len_nonneg _)]
    by_cases h : |v x| < k
    · simp only [F, norm_smul, Hk, ite_eq_left h]
      calc
        ‖f (v x)‖ * ‖b x (H x)‖ ≤ M * (Λ * len (H x) ^ (p - 1)) :=
          mul_le_mul (hM _) ((norm_le_len _).trans (hx (H x) 0 0).1) (norm_nonneg _) hM0
        _ = M * Λ * len (H x) ^ (p - 1) := by ring
    · simp only [F, hf0 h, zero_smul, norm_zero]
      exact mul_nonneg (mul_nonneg hM0 hΛ0) (Real.rpow_nonneg (len_nonneg _) _)
  have hFi : MemLp (S.indicator F) R μ := by
    apply (memLp_indicator_iff_restrict hS.measurableSet.nullMeasurableSet).2
    simpa only [μ, Measure.restrict_restrict hS.measurableSet, Set.inter_eq_left.2 hSQ] using hFp
  let P := ENNReal.ofReal p
  let : Fact (1 ≤ P) := ⟨ENNReal.one_le_ofReal.2 hp1⟩
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent (by linarith)).2 rfl
  let : ENNReal.HolderTriple P R 1 := hpq.ennrealOfReal
  have ⟨hiF, hlF⟩ := dot_limit hFi hψ.2.1 (fun j => (hψGs (τ j)).2.1)
    (hΨLp.comp hτ.tendsto_atTop)
  have hFΨ : (fun x => dot (S.indicator F x) (Ψ x)) =ᵐ[μ] (fun x => dot (F x) (Ψ x)) := by
    filter_upwards [gradient_zero_off_compact hψ hK.isClosed hψK] with x hx
    by_cases hxS : x ∈ S
    · simp only [Set.indicator_of_mem hxS]
    · simp [hx (fun hxK => hxS (hKS hxK)), dot]
  have hFGs (j : ℕ) := dot_indicator_eq (F := F) (G := Gs j) (S := S) fun x hxS => by
    funext k
    change fderiv ℝ (ψs j) x (Pi.single k 1) = 0
    rw [fderiv_eq_zero_of_notMem (hψs j).2 hxS, zero_apply]
  have hiF' := hiF.congr hFΨ
  have hlF' : Tendsto (fun j => ∫ x, dot (F x) (Gs (τ j) x) ∂μ) atTop
      (𝓝 (∫ x, dot (F x) (Ψ x) ∂μ)) := by
    simpa only [hFGs, integral_congr_ae hFΨ] using hlF
  have he (j : ℕ) : (∫ x, A x * ψs (τ j) x ∂μ) +
      (∫ x, dot (F x) (Gs (τ j) x) ∂μ) = ∫ x : Q, D x * ψs (τ j) x ∂md := by
    obtain ⟨J, hJ⟩ := (hψs (τ j)).1.lipschitzWith_of_hasCompactSupport (hc _) (by simp)
    obtain ⟨l, hl, _, _, _, _, he⟩ :=
      hLip (ψs (τ j)) ⟨J, hJ⟩ (hc _) ((hψs (τ j)).2.trans hSQ) f ⟨C, hf⟩ hfc.deriv
    have hzero := tendsto_nhds_unique hl hfInf
    have hA (x : Fin n → ℝ) : A x * ψs (τ j) x =
        deriv f (v x) * ψs (τ j) x * dot (b x (H x)) (H x) := by
      dsimp only [A]
      ring
    have hF (x : Fin n → ℝ) : dot (F x) (Gs (τ j) x) =
        f (v x) * dot (b x (H x)) (WithLp.ofLp (smoothGradient (ψs (τ j)) x)) := by
      simp only [F, Gs, dot, ofLp_smoothGradient, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          mul_assoc]
    simpa only [μ, D, hA, hF, hzero, zero_mul, add_zero] using he
  have hlim := tendsto_nhds_unique (hlA.add hlF') (hlD.congr fun j => (he j).symm)
  have hsum (x : Fin n → ℝ) : A x * ψ x + dot (F x) (Ψ x) =
      dot (b x (H x)) ((deriv f (v x) * ψ x) • H x + f (v x) • Ψ x) := by
    simp only [A, F, dot, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib, mul_add]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hsum' := funext hsum
  refine ⟨hprod, (hiA.add hiF').congr (EventuallyEq.of_eq hsum'), hiD, ?_⟩
  rw [← hsum', integral_add hiA hiF']
  exact hlim

end PLaplace.Paper

end
