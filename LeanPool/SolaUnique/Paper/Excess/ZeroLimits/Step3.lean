/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.ZeroLimits.Step2
public import LeanPool.SolaUnique.Paper.Excess.ZeroLimits.StrongValues
public import LeanPool.SolaUnique.Paper.Prelim.Chain
public import LeanPool.SolaUnique.Library.DMOP.Products.Ball
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Limit
public import LeanPool.SolaUnique.Library.Testing.ReachableReplacement.TruncationData.GradientConvergence

/-! # Zero Limits: Step3 -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
variable {p : ℝ} [Fact (1 ≤ p)]

private theorem truncation_gradient {W : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → Fin n → ℝ}
    (hW : MemSobolev Ω 1 le_rfl W G) (k : ℝ) (hk : 0 < k) {v : SobolevSpace Ω p}
    (hv : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (W x))) :
    (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => if |W x| < k then G x else 0) := by
  have hloc : MemSobolevLoc Ω 1 le_rfl W G :=
    ⟨fun _ _ hV => hW.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
      fun _ _ hV => hW.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
      hW.2.2⟩
  have hvjet := memSobolevLoc_of_sobolevSpace (Fact.out : 1 ≤ p) v
  refine weakGradient_ae_eq_of_memLpLoc (r := p) (r' := 1) (hr := Fact.out) (hr' := le_rfl)
    (f := fun x => trunc k hk (W x)) ?_ (trunc_locJet le_rfl k hk hloc)
  exact ⟨fun V hVc hV => (hvjet.1 V hVc hV).ae_eq
      (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hV) hv),
    hvjet.2.1, hasWeakGradient_congr_ae hvjet.2.2 hv (EventuallyEq.refl _ _)⟩

private theorem tested_flux_clm (hp : 1 < p)
    {A : (Fin n → ℝ) → (Fin n → ℝ)}
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hA : MemLp (fun x => len (A x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ∃ ℓ : StrongDual ℝ (SobolevSpace Ω p), ∀ w : SobolevSpace Ω p,
      ℓ w = ∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (WithLp.ofLp (w.grad x)) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have hAi (i : Fin n) : MemLp (fun x => A x i) (ENNReal.ofReal (p / (p - 1))) μ :=
    hA.of_le ((continuous_apply i).comp_aestronglyMeasurable hAm)
      (ae_of_all _ fun x => (norm_le_pi_norm _ _).trans
        ((norm_le_len _).trans (Real.le_norm_self _)))
  choose ℓ hℓ using fun i => exists_grad_functional (W := Ω) hp i (hAi i)
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal (p / (p - 1))) :=
    (Real.HolderConjugate.conjExponent hp).ennrealOfReal
  refine ⟨∑ i, ℓ i, fun w => ?_⟩
  rw [sum_apply]
  simp_rw [hℓ]
  have hi (i : Fin n) : Integrable (fun x => WithLp.ofLp (w.grad x) i * A x i) μ :=
    (memLp_gradCoord w i).integrable_mul (hAi i)
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem tendsto_tested_flux_of_bounded_comparison
    (hp : 1 < p) [IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ)))]
    {A : (Fin n → ℝ) → (Fin n → ℝ)}
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hA : MemLp (fun x => len (A x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (z : ℕ → SobolevSpace Ω p) (Z : SobolevSpace Ω p)
    (hbd : ∃ K : ℝ, ∀ j, ‖z j‖ ≤ K)
    {t : ℝ} (hz : ∀ j, ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), |(z j).value x| ≤ t)
    (hZ : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), |Z.value x| ≤ t)
    (hval : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      Tendsto (fun j => (z j).value x) atTop (𝓝 (Z.value x))) :
    Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (WithLp.ofLp ((z j).grad x)))
      atTop (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (WithLp.ofLp (Z.grad x)))) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have hp0 : 0 < p := by linarith
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp.le⟩
  have hLp : Tendsto (fun j => (z j).value) atTop (𝓝 Z.value) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine DMOP.DF4_tendsto_eLpNorm_of_dominated hp0
      (fun j => ⇑(z j).value - ⇑Z.value)
      (fun j => (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))
      (fun _ => 2 * t) (memLp_const _) (fun j => ?_) ?_
    · filter_upwards [hz j, hZ] with x hx hx'
      simp only [Pi.sub_apply]
      exact (norm_sub_le _ _).trans (by simpa [Real.norm_eq_abs, two_mul] using add_le_add hx hx')
    · filter_upwards [hval] with x hx
      simpa only [Pi.sub_apply, sub_self] using hx.sub_const (Z.value x)
  obtain ⟨ℓ, hℓ⟩ := tested_flux_clm hp hAm hA
  simp_rw [← hℓ]
  obtain ⟨K, hK⟩ := hbd
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨V, ks, hks, hV⟩ := exists_weakly_convergent_subseq (reflexive_w1p Ω p hp)
    (fun j => z (ns j)) ⟨K, fun j => hK (ns j)⟩
  let valueL : SobolevSpace Ω p →L[ℝ] Lp ℝ (ENNReal.ofReal p) μ :=
    (WithLp.fstL _ ℝ _ _).comp (sobolevSubmodule Ω p).subtypeL
  have e : V.value = Z.value := Testing.RR4_eq_of_weak valueL hV
    (hLp.comp (hns.comp hks.tendsto_atTop))
  have e' : V = Z := T4_ext e (Lp.ext (sobolev_grad_ae_eq (by rw [e])))
  exact ⟨ks, e' ▸ hV ℓ⟩

private theorem bounded_comparison_pairing
    {P : Problem} (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (hp : 2 < p) (hpn : p < n) (σ : SignedMeasure ↥(P.carrier Ω))
    (hσ : IsEnergyMeasure P Ω hb p σ)
    (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (hpair : IsEnergyPairing P Ω hb hL p σ L)
    (w : ↥(P.testSubmodule Ω p)) {t : ℝ} (ht : 0 ≤ t)
    (hw : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), |(w : SobolevSpace Ω p).value x| ≤ t) :
    L w ≤ t * σ.totalVariation.real Set.univ := by
  have hm : MemLp (w : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) t (by simpa only [Real.norm_eq_abs] using hw)
  obtain ⟨g, -, hg, hgr, -⟩ := lem_qc.borel_version p hp hpn P Ω hb hc hL w hm
  obtain ⟨-, hrep⟩ := ((energylem_measure Ω hb hc hL p hp hpn).1 P σ hσ).2.2 L hpair w hm g hgr
  have hn : (eLpNorm (w : SobolevSpace Ω p).value ⊤
      (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal ≤ t := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _), ← ENNReal.toReal_ofReal ht]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound (by simpa only [Real.norm_eq_abs] using hw))
  rw [hrep]
  exact (le_abs_self _).trans (Radon.R2_abs_integral_le σ ht fun x => (hg x).trans hn)

private theorem test_norm_le (hp : 1 < p)
    {A : (Fin n → ℝ) → Fin n → ℝ}
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hA : MemLp (fun x => len (A x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ)))) (w : SobolevSpace Ω p) :
    |∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (WithLp.ofLp (w.grad x))| ≤
      (eLpNorm (fun x => len (A x)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal * ‖w.grad‖ := by
  have hr : 0 < p / (p - 1) := by positivity
  have hn := lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.2 hr).ne'
    ENNReal.ofReal_ne_top hA.aestronglyMeasurable
  simp only [← toReal_eLpNorm, ENNReal.toReal_ofReal hr.le, Real.norm_of_nonneg (len_nonneg _)]
      at hn
  rw [hn, ← one_div]
  exact (Testing.RR4_holder hp hAm hA w.grad).2

/-- Fluxes with a common dominating function which converge almost everywhere converge in norm. -/
private theorem tendsto_eLpNorm_len_sub {n : ℕ} {μ : Measure (Fin n → ℝ)} {r : ℝ} (hr : 0 < r)
    {Fs : ℕ → (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → (Fin n → ℝ)} {b : (Fin n → ℝ) → ℝ}
    (hb : MemLp b (ENNReal.ofReal r) μ) (hFsm : ∀ j, AEStronglyMeasurable (Fs j) μ)
    (hFm : AEStronglyMeasurable F μ) (hFs : ∀ j, ∀ᵐ x ∂μ, len (Fs j x) ≤ b x)
    (hF : ∀ᵐ x ∂μ, len (F x) ≤ b x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => Fs j x) atTop (𝓝 (F x))) :
    Tendsto (fun j => eLpNorm (fun x => len (Fs j x - F x)) (ENNReal.ofReal r) μ)
      atTop (𝓝 0) := by
  let B : ℕ → (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun j x => WithLp.toLp 2 (Fs j x - F x)
  have hBm (j : ℕ) : AEStronglyMeasurable (B j) μ :=
    (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable ((hFsm j).sub hFm)
  have hmain := DMOP.DF4_tendsto_eLpNorm_of_dominated hr B hBm
    (fun x => 2 * b x) (hb.const_mul 2) (fun j => ?_) ?_
  · refine hmain.congr fun j => ?_
    rw [← eLpNorm_norm _ (hBm j)]
    simp only [B, norm_toLp_eq_len]
  · filter_upwards [hF, hFs j] with x hx hx'
    rw [show ‖B j x‖ = len (Fs j x - F x) from norm_toLp_eq_len _, two_mul]
    exact (V2_len_sub_le _ _).trans (add_le_add hx' hx)
  · filter_upwards [hlim] with x hx
    have hh := hx.sub (tendsto_const_nhds (x := F x))
    rw [sub_self] at hh
    have hto : Tendsto (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
        (𝓝 0) (𝓝 0) := by simpa only [WithLp.toLp_zero] using
      (PiLp.continuous_toLp 2 fun _ : Fin n => ℝ).tendsto (0 : Fin n → ℝ)
    exact hto.comp hh

section ComparisonLimsup

variable (P : Problem)
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (as : ℕ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (has : ∀ j, IsCaratheodory Ω (as j))
    (hsg : ∀ j, SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ (as j))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ha : IsCaratheodory Ω a)
    (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    (hzl : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      ∀ (zs : ℕ → Fin n → ℝ) (z : Fin n → ℝ), Tendsto zs atTop (𝓝 z) →
        Tendsto (fun j => as j x (zs j)) atTop (𝓝 (a x z)))
    (σs : ℕ → SignedMeasure ↥(P.carrier Ω))

include P hΩb hΩc hΩL hp hpn ν Λ hν hνΛ as has hsg a ha hg ha0 hzl σs

private theorem comparison_limsup
    (hσs : ∀ j, IsEnergyMeasure P Ω hΩb p (σs j))
    (M₀ : NNReal) (hM₀ : ∀ j, (σs j).totalVariation Set.univ ≤ (M₀ : ENNReal))
    (Ws : ℕ → SobolevSpace Ω p)
    (hWs : ∀ j, Ws j ∈ P.testSubmodule Ω p ∧
      SatisfiesEnergyEquation P Ω hΩb hΩL p (as j) (σs j) 0 (Ws j))
    (W : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → Fin n → ℝ)
    (hW : MemSobolev Ω 1 le_rfl W G)
    (hae : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      Tendsto (fun j => (Ws j).value x) atTop (𝓝 (W x)))
    (hT : ∀ (k : ℝ) (hk : 0 < k), ∃ w : ↥(P.testSubmodule Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k hk (W x)))
    (t H : ℝ) (ht : 0 < t) (hH : 0 < H)
    (uH : ↥(P.testSubmodule Ω p))
    (huH : (uH : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => trunc H hH (W x))) :
    ∃ ψ : ℕ → ↥(P.testSubmodule Ω p),
      (∀ j, IsTruncationOf t ht (Ws j - (uH : SobolevSpace Ω p)) (ψ j)) ∧
      (∃ K : ℝ, ∀ j, ‖(ψ j : SobolevSpace Ω p).grad‖ ^ p ≤ K) ∧
      atTop.limsup (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), ‖(ψ j : SobolevSpace Ω p).grad x‖ ^ p) ≤
        t * (M₀ : ℝ) / ν := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hp1 : 1 < p := by linarith
  let r := p / (p - 1)
  have hr : 0 < r := by dsimp [r]; positivity
  let Z : SobolevSpace Ω p := uH
  let D := fun x => WithLp.ofLp (Z.grad x)
  let F := fun x => a x (D x)
  let Fjs := fun j x => as j x (D x)
  let b := fun x => Λ * (1 + ‖Z.grad x‖ ^ (p - 1))
  have hΛ : 0 < Λ := hν.trans hνΛ
  have hb₀ (x : Fin n → ℝ) : 0 ≤ b x := by dsimp [b]; positivity
  have hb : MemLp b (ENNReal.ofReal r) μ := by
    have h := (Lp.memLp Z.grad).norm_rpow_div (q := ENNReal.ofReal (p - 1))
      (.inr (ENNReal.ofReal_pos.2 (by linarith)).ne') ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ p - 1),
      ← ENNReal.ofReal_div_of_pos (by linarith : 0 < p - 1)] at h
    exact ((memLp_const (1 : ℝ)).add h).const_mul Λ
  have hD := (memSobolev_of_sobolevSpace Z).2.1.aestronglyMeasurable
  have hFm : AEStronglyMeasurable F μ := aestronglyMeasurable_caratheodory_comp ha hD
  have hFjm (j : ℕ) : AEStronglyMeasurable (Fjs j) μ :=
    aestronglyMeasurable_caratheodory_comp (has j) hD
  have hFle : ∀ᵐ x ∂μ, len (F x) ≤ b x := by
    filter_upwards [hg] with x hx
    simpa only [b, norm_ofLp_eq_len] using (hx (D x) 0 0).1
  have hFjle (j : ℕ) : ∀ᵐ x ∂μ, len (Fjs j x) ≤ b x := by
    filter_upwards [hsg j] with x hx
    simpa only [b, norm_ofLp_eq_len] using (hx (D x) 0 0).1
  have hF : MemLp (fun x => len (F x)) (ENNReal.ofReal r) μ :=
    hb.of_le (continuous_len.comp_aestronglyMeasurable hFm)
      (hFle.mono fun x hx => by rwa [norm_len, Real.norm_of_nonneg (hb₀ x)])
  have hFjs (j : ℕ) : MemLp (fun x => len (Fjs j x)) (ENNReal.ofReal r) μ :=
    hb.of_le (continuous_len.comp_aestronglyMeasurable (hFjm j))
      ((hFjle j).mono fun x hx => by rwa [norm_len, Real.norm_of_nonneg (hb₀ x)])
  have hFC : Tendsto (fun j => eLpNorm (fun x => len (Fjs j x - F x))
      (ENNReal.ofReal r) μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_len_sub hr hb hFjm hFm hFjle hFle
      (hzl.mono fun x hx => hx (fun _ => D x) (D x) tendsto_const_nhds)
  have hψex (j : ℕ) : ∃ w : ↥(P.testSubmodule Ω p),
      IsTruncationOf t ht (Ws j - Z) (w : SobolevSpace Ω p) := by
    obtain ⟨v, hv, -⟩ := exists_truncation t ht (Ws j - Z)
    have hv0 : v ∈ P.testSubmodule Ω p := by
      cases P
      · exact truncW_mem_zero t ht (sub_mem (hWs j).1 uH.property) hv
      · exact Submodule.mem_top
    exact ⟨⟨v, hv0⟩, hv⟩
  choose ψ hψ using hψex
  let v := fun j => (ψ j : SobolevSpace Ω p)
  let J := fun j => ∫ x, dot (Fjs j x) (WithLp.ofLp ((v j).grad x)) ∂μ
  have hψb (j : ℕ) : ∀ᵐ x ∂μ, |(v j).value x| ≤ t := (hψ j).1.mono fun x hx =>
    hx ▸ abs_trunc_le_height t ht ((Ws j - Z).value x)
  have hE (j : ℕ) : ν * ‖(v j).grad‖ ^ p ≤ t * M₀ - J j := by
    obtain ⟨L, hL, htest⟩ := (hWs j).2
    have hLp := bounded_comparison_pairing hΩb hΩc hΩL hp hpn (σs j) (hσs j)
      L hL (ψ j) ht.le (hψb j)
    have hσ := ENNReal.toReal_mono ENNReal.coe_ne_top (hM₀ j)
    have hdat : L (ψ j) ≤ t * M₀ := hLp.trans (mul_le_mul_of_nonneg_left hσ ht.le)
    have htest' := (htest (ψ j)).2
    simp only [zero_apply, add_zero] at htest'
    have hI := (Testing.RR4_holder hp1 (hFjm j) (hFjs j) (v j).grad).1
    have h := integral_mono_ae ((integrable_norm_rpow (v j).grad).const_mul ν)
      ((htest (ψ j)).1.sub hI) ?_
    · rw [integral_const_mul, integral_Lp_norm_rpow] at h
      rw [show (∫ x, ((fun x => dot (as j x (WithLp.ofLp ((Ws j).grad x)))
          (WithLp.ofLp ((v j).grad x))) - fun x => dot (Fjs j x) (WithLp.ofLp ((v j).grad x))) x
              ∂μ) =
          L (ψ j) - J j from (integral_sub (htest (ψ j)).1 hI).trans (congrArg (· - J j)
              htest')] at h
      exact h.trans (sub_le_sub_right hdat _)
    · filter_upwards [(hψ j).2, Lp.coeFn_sub (Ws j).grad Z.grad, hsg j] with x hx hsub hmono
      change ν * ‖(v j).grad x‖ ^ p ≤ dot (as j x (WithLp.ofLp ((Ws j).grad x)))
        (WithLp.ofLp ((v j).grad x)) - dot (Fjs j x) (WithLp.ofLp ((v j).grad x))
      change (v j).grad x = if |(Ws j - Z).value x| < t then ((Ws j).grad - Z.grad) x else 0 at hx
      rw [hx, ← dot_sub_left]
      split_ifs
      · rw [hsub, Pi.sub_apply, WithLp.ofLp_sub, norm_ofLp_eq_len]
        exact (hmono 0 (WithLp.ofLp ((Ws j).grad x)) (D x)).2
      · simp [Real.zero_rpow (by linarith : p ≠ 0), dot]
  let B : ℝ := (eLpNorm b (ENNReal.ofReal r) μ).toReal
  have hJ (j : ℕ) : |J j| ≤ B * ‖(v j).grad‖ := by
    refine (test_norm_le hp1 (hFjm j) (hFjs j) (v j)).trans ?_
    refine mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hb.eLpNorm_ne_top ?_) (norm_nonneg _)
    refine eLpNorm_mono_ae (hFjs j).aestronglyMeasurable ?_
    filter_upwards [hFjle j] with x hx
    rwa [norm_len, Real.norm_of_nonneg (hb₀ x)]
  obtain ⟨R, hR, hRlarge⟩ := exists_coercive_radius (E := ℝ) hp1 zero_lt_one hν
    (mul_nonneg ht.le M₀.val_nonneg)
    (fun q => ν * ‖q‖ ^ p - t * M₀) norm (fun q => by simp) (fun _ => le_rfl) (B + 1)
  have hRg (j : ℕ) : ‖(v j).grad‖ ≤ R := by
    by_contra! h
    have hz : 0 < ‖(v j).grad‖ := hR.trans h
    have hs := hRlarge ‖(v j).grad‖ (by simpa [Real.norm_of_nonneg hz.le] using h.le)
    rw [Real.norm_of_nonneg hz.le, le_div_iff₀ hz] at hs
    linarith [hE j, (neg_le_abs (J j)).trans (hJ j)]
  have hRv (j : ℕ) : ‖(v j).value‖ ≤
      (μ Set.univ ^ (ENNReal.ofReal p).toReal⁻¹ * ENNReal.ofReal t).toReal := by
    rw [Lp.norm_def]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ _)) ENNReal.ofReal_ne_top) ?_
    exact eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable _) (by
      simpa [Real.norm_eq_abs] using hψb j)
  have hRfull : ∃ K : ℝ, ∀ j, ‖v j‖ ≤ K :=
    ⟨_, fun j => (norm_le_value_add_grad (v j)).trans (add_le_add (hRv j) (hRg j))⟩
  obtain ⟨uHt, huHt⟩ := hT (H + t) (by linarith)
  let Zt : SobolevSpace Ω p := uHt
  let ψ₀ := Zt - Z
  have hid (s : ℝ) :
      trunc t ht (s - trunc H hH s) = trunc (H + t) (by linarith) s - trunc H hH s := by
    unfold trunc
    simp only [max_def, min_def]
    split_ifs <;> linarith
  have hψ₀v : ψ₀.value =ᵐ[μ] (fun x => trunc t ht (W x - trunc H hH (W x))) := by
    change ⇑(Zt.value - Z.value) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_sub Zt.value Z.value, huHt, huH] with x hx hx1 hx2
    rw [hx, Pi.sub_apply, hx1, hx2, hid]
  have hψ₀b : ∀ᵐ x ∂μ, |ψ₀.value x| ≤ t := hψ₀v.mono fun x hx =>
    hx ▸ abs_trunc_le_height t ht _
  have hψa : ∀ᵐ x ∂μ, Tendsto (fun j => (v j).value x) atTop (𝓝 (ψ₀.value x)) := by
    filter_upwards [hae, hψ₀v, huH, ae_all_iff.2 fun j => (hψ j).1,
      ae_all_iff.2 fun j => Lp.coeFn_sub (Ws j).value Z.value] with x hx hx₀ hxH h1 h2
    have he (j : ℕ) : (v j).value x = trunc t ht ((Ws j).value x - Z.value x) := by
      have e := h1 j
      change (v j).value x = trunc t ht (((Ws j).value - Z.value) x) at e
      rw [e, h2 j, Pi.sub_apply]
    simp_rw [he, hx₀, ← hxH]
    exact (continuous_trunc t ht).continuousAt.tendsto.comp (hx.sub_const _)
  have hzero : (∫ x, dot (F x) (WithLp.ofLp (ψ₀.grad x)) ∂μ) = 0 := by
    rw [← integral_zero]
    apply integral_congr_ae
    filter_upwards [truncation_gradient hW H hH huH,
      truncation_gradient hW (H + t) (by linarith) huHt, Lp.coeFn_sub Zt.grad Z.grad, ha0]
      with x hxH hxHt hxg hx₀
    change WithLp.ofLp (Z.grad x) = _ at hxH
    change WithLp.ofLp (Zt.grad x) = _ at hxHt
    change dot (a x (WithLp.ofLp (Z.grad x))) (WithLp.ofLp ((Zt.grad - Z.grad) x)) = 0
    rw [hxg, Pi.sub_apply, WithLp.ofLp_sub, hxH, hxHt]
    by_cases h : |W x| < H
    · have h' : |W x| < H + t := by linarith
      simp [h, h', dot]
    · simp [h, hx₀, dot]
  have hfix := tendsto_tested_flux_of_bounded_comparison hp1 hFm hF v ψ₀ hRfull hψb hψ₀b hψa
  rw [hzero] at hfix
  have hJlim : Tendsto J atTop (𝓝 0) := by
    have hCto : Tendsto (fun j => (eLpNorm (fun x => len (Fjs j x - F x))
        (ENNReal.ofReal r) μ).toReal * R) atTop (𝓝 0) := by
      simpa using ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hFC).mul_const R
    have hterm : Tendsto (fun j => J j - ∫ x, dot (F x) (WithLp.ofLp ((v j).grad x)) ∂μ) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm (fun j => ?_) hCto
      rw [Real.norm_eq_abs, show J j = _ from rfl, ← integral_sub
        (Testing.RR4_holder hp1 (hFjm j) (hFjs j) _).1 (Testing.RR4_holder hp1 hFm hF _).1]
      simp_rw [← dot_sub_left]
      have hdiffm := (hFjm j).sub hFm
      have hdiff : MemLp (fun x => len (Fjs j x - F x)) (ENNReal.ofReal r) μ :=
        ((hFjs j).add hF).of_le (continuous_len.comp_aestronglyMeasurable hdiffm)
          (ae_of_all _ fun x => by
            rw [norm_len, Pi.add_apply, Real.norm_of_nonneg (add_nonneg (len_nonneg _)
                (len_nonneg _))]
            exact V2_len_sub_le _ _)
      exact (test_norm_le hp1 hdiffm hdiff (v j)).trans
        (mul_le_mul_of_nonneg_left (hRg j) ENNReal.toReal_nonneg)
    change Tendsto (fun j => ∫ x, dot (F x) (WithLp.ofLp ((v j).grad x)) ∂μ) atTop (𝓝 0) at hfix
    simpa only [sub_add_cancel, add_zero] using hterm.add hfix
  have hB (j : ℕ) : ‖(v j).grad‖ ^ p ≤ R ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) (hRg j) (by linarith)
  refine ⟨ψ, hψ, ⟨R ^ p, hB⟩, ?_⟩
  simp_rw [integral_Lp_norm_rpow]
  have hup : Tendsto (fun j => (t * (M₀ : ℝ) - J j) / ν) atTop (𝓝 (t * (M₀ : ℝ) / ν)) := by
    simpa using (tendsto_const_nhds.sub hJlim).div_const ν
  apply le_of_forall_pos_le_add
  intro ε hε
  refine limsup_le_of_le
    (isCoboundedUnder_le_of_le atTop (fun j => Real.rpow_nonneg (norm_nonneg ((v j).grad)) p)) ?_
  filter_upwards [hup.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with j hj
  exact ((le_div_iff₀ hν).2 (by simpa only [mul_comm] using hE j)).trans hj.le

end ComparisonLimsup

private theorem comparison_in_measure
    (P : Problem) (ν : ℝ) (hν : 0 < ν) (M₀ : NNReal)
    [IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ)))]
    (Ws : ℕ → SobolevSpace Ω p) {W : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → Fin n → ℝ}
    (hW : MemSobolev Ω 1 le_rfl W G)
    (hae : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      Tendsto (fun j => (Ws j).value x) atTop (𝓝 (W x)))
    (hT : ∀ (k : ℝ) (hk : 0 < k), ∃ w : ↥(P.testSubmodule Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k hk (W x)))
    (hcomp : ∀ (t H : ℝ) (ht : 0 < t) (hH : 0 < H) (uH : ↥(P.testSubmodule Ω p)),
      (uH : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc H hH (W x)) →
      ∃ ψ : ℕ → ↥(P.testSubmodule Ω p),
        (∀ j, IsTruncationOf t ht (Ws j - (uH : SobolevSpace Ω p)) (ψ j)) ∧
        (∃ K : ℝ, ∀ j, ‖(ψ j : SobolevSpace Ω p).grad‖ ^ p ≤ K) ∧
        atTop.limsup (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), ‖(ψ j : SobolevSpace Ω p).grad x‖ ^
            p) ≤
          t * (M₀ : ℝ) / ν) :
    TendstoInMeasure (volume.restrict (Ω : Set (Fin n → ℝ)))
      (fun j x => WithLp.ofLp ((Ws j).grad x)) atTop G := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  let D := fun j x => WithLp.ofLp ((Ws j).grad x)
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro δ hδ
  refine tendsto_order.2 ⟨fun ε hε => Eventually.of_forall fun _ => hε.trans_le measureReal_nonneg,
    fun ε hε => ?_⟩
  have hTail : Tendsto (fun j : ℕ => μ.real {x | (j : ℝ) + 1 ≤ |W x|}) atTop (𝓝 0) := by
    refine Testing.RR4_measureReal_tendsto_zero _ (fun j => ?_) (ae_of_all _ fun x => ?_)
    · exact nullMeasurableSet_le aemeasurable_const
        (continuous_abs.comp_aestronglyMeasurable hW.1.aestronglyMeasurable).aemeasurable
    · obtain ⟨k, hk⟩ := exists_nat_gt |W x|
      filter_upwards [eventually_ge_atTop k] with j hj
      linarith [show (k : ℝ) ≤ j from Nat.cast_le.2 hj]
  obtain ⟨m, hm⟩ := (hTail.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by positivity))).exists
  let H := (m : ℝ) + 1
  have hH : 0 < H := by dsimp [H]; positivity
  let t := ε * δ ^ p * ν / (6 * ((M₀ : ℝ) + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  have htbd : t * (M₀ : ℝ) / ν < ε / 3 * δ ^ p := by
    have e : t * (M₀ : ℝ) / ν = (ε / 3 * δ ^ p) * ((M₀ : ℝ) / (2 * ((M₀ : ℝ) + 1))) := by
      dsimp [t]
      field_simp [hν.ne', show (M₀ : ℝ) + 1 ≠ 0 by positivity]
      ring
    rw [e]
    exact mul_lt_of_lt_one_right (by positivity)
      ((div_lt_one (by positivity)).2 (by
        have hM : (0 : ℝ) ≤ (M₀ : ℝ) := M₀.val_nonneg
        linarith))
  obtain ⟨uH, huH⟩ := hT H hH
  obtain ⟨ψ, hψ, ⟨K, hK⟩, hlimsup⟩ := hcomp t H ht hH uH huH
  let E := fun j => ‖(ψ j : SobolevSpace Ω p).grad‖ ^ p
  have hbound : atTop.IsBoundedUnder (· ≤ ·) E := isBoundedUnder_of_eventually_le
      (Eventually.of_forall hK)
  have hElim : ∀ᶠ j in atTop, E j < ε / 3 * δ ^ p := by
    simp_rw [integral_Lp_norm_rpow] at hlimsup
    exact eventually_lt_of_limsup_lt (hlimsup.trans_lt htbd) hbound
  have hWm := tendstoInMeasure_of_tendsto_ae (fun j => Lp.aestronglyMeasurable (Ws j).value) hae
  have hBad : Tendsto (fun j => μ.real {x | t ≤ |(Ws j).value x - W x|}) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using tendstoInMeasure_iff_measureReal_norm.1 hWm t ht
  have hEg (j : ℕ) :
      μ.real {x | δ ≤ ‖(ψ j : SobolevSpace Ω p).grad x‖} ≤ E j / δ ^ p := by
    let g := (ψ j : SobolevSpace Ω p).grad
    have hg : Integrable (fun x => ‖g x‖ ^ p / δ ^ p) μ :=
      (integrable_norm_rpow g).div_const _
    have hb := hg.measure_le_integral (ae_of_all _ fun x => by positivity)
      (s := {x | δ ≤ ‖g x‖}) (fun x hx =>
        (one_le_div (Real.rpow_pos_of_pos hδ p)).2 (Real.rpow_le_rpow hδ.le hx hp0.le))
    rw [integral_div, integral_Lp_norm_rpow] at hb
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ ‖g‖ ^ p / δ ^ p)] at h
    exact h
  have hSplit (j : ℕ) : μ.real {x | δ ≤ ‖D j x - G x‖} ≤
      μ.real {x | H ≤ |W x|} + μ.real {x | t ≤ |(Ws j).value x - W x|} +
        μ.real {x | δ ≤ ‖(ψ j : SobolevSpace Ω p).grad x‖} := by
    let z : SobolevSpace Ω p := uH
    let A := {x | H ≤ |W x|}
    let B := {x | t ≤ |(Ws j).value x - W x|}
    let C := {x | δ ≤ ‖(ψ j : SobolevSpace Ω p).grad x‖}
    have hinc : μ {x | δ ≤ ‖D j x - G x‖} ≤ μ ((A ∪ B) ∪ C) := by
      refine measure_mono_ae ?_
      filter_upwards [huH, truncation_gradient hW H hH huH, (hψ j).2,
        Lp.coeFn_sub (Ws j).value z.value, Lp.coeFn_sub (Ws j).grad z.grad]
        with x hv hg htj hvj hgj hx
      by_cases h : |W x| < H
      · by_cases h' : |(Ws j).value x - W x| < t
        · right
          have hvx : z.value x = W x := hv.trans (T6_trunc_eq_self H hH h.le)
          have htval : |(Ws j - z).value x| < t := by
            change |((Ws j).value - z.value) x| < t
            rwa [hvj, Pi.sub_apply, hvx]
          change (ψ j : SobolevSpace Ω p).grad x =
            (if |(Ws j - z).value x| < t then ((Ws j).grad - z.grad) x else 0) at htj
          change WithLp.ofLp (z.grad x) = _ at hg
          change δ ≤ ‖(ψ j : SobolevSpace Ω p).grad x‖
          rw [htj, ite_eq_left htval, hgj, Pi.sub_apply, norm_ofLp_eq_len, WithLp.ofLp_sub, hg,
              ite_eq_left h]
          exact hx.trans (norm_le_len _)
        · exact Or.inl (Or.inr (not_lt.1 h'))
      · exact Or.inl (Or.inl (not_lt.1 h))
    exact (ENNReal.toReal_mono (measure_ne_top μ _) hinc).trans
      ((measureReal_union_le (μ := μ) (A ∪ B) C).trans
        (add_le_add_left (measureReal_union_le (μ := μ) A B) _))
  filter_upwards [hElim, hBad.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by positivity))]
    with j hE hB
  have hG := (div_lt_iff₀ (Real.rpow_pos_of_pos hδ p)).2 hE
  exact (hSplit j).trans_lt (by linarith [hm, hB, hG, hEg j])

private theorem moving_field_on_subsequence
    {as : ℕ → (Fin n → ℝ) → (Fin n → ℝ)} {a : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : ∀ (zs : ℕ → Fin n → ℝ) (z : Fin n → ℝ), Tendsto zs atTop (𝓝 z) →
      Tendsto (fun j => as j (zs j)) atTop (𝓝 (a z)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {zs : ℕ → Fin n → ℝ} {z : Fin n → ℝ} (hz : Tendsto zs atTop (𝓝 z)) :
    Tendsto (fun j => as (φ j) (zs j)) atTop (𝓝 (a z)) := by
  classical
  let Z := fun i => if hi : i ∈ Set.range φ then zs (Classical.choose hi) else z
  have hZ : Tendsto Z atTop (𝓝 z) := by
    intro O hO
    obtain ⟨m, hm⟩ := eventually_atTop.1 (hz hO)
    refine eventually_atTop.2 ⟨φ m, fun i hi => ?_⟩
    unfold Z
    split_ifs with h
    · exact hm _ (hφ.le_iff_le.1 (by rwa [Classical.choose_spec h]))
    · exact mem_of_mem_nhds hO
  refine ((h Z z hZ).comp hφ.tendsto_atTop).congr fun j => ?_
  have hi : φ j ∈ Set.range φ := ⟨j, rfl⟩
  have hj : Classical.choose hi = j := hφ.injective (Classical.choose_spec hi)
  simp [Z, hj]


/-- `lem:zero-limits#step3`.
The comparison estimate implies convergence of the gradients in measure. One further
subsequence gives all the strong Sobolev and flux convergences in (zl1). -/
theorem lem_zero_limits.step3 {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (as : ℕ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (has : ∀ j, IsCaratheodory Ω (as j))
    (hsg : ∀ j, SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ (as j))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ha : IsCaratheodory Ω a)
    (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    (hzl : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      ∀ (zs : ℕ → Fin n → ℝ) (z : Fin n → ℝ), Tendsto zs atTop (𝓝 z) →
        Tendsto (fun j => as j x (zs j)) atTop (𝓝 (a x z)))
    (σs : ℕ → SignedMeasure ↥(P.carrier Ω))
    (hσs : ∀ j, IsEnergyMeasure P Ω hΩb p (σs j))
    (M₀ : NNReal) (hM₀ : ∀ j, (σs j).totalVariation Set.univ ≤ (M₀ : ENNReal))
    (Ws : ℕ → SobolevSpace Ω p)
    (hWs : ∀ j, Ws j ∈ P.testSubmodule Ω p ∧
      SatisfiesEnergyEquation P Ω hΩb hΩL p (as j) (σs j) 0 (Ws j))
    (W : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → Fin n → ℝ)
    (hW : ∀ (s : ℝ) (hs : 1 ≤ s), s < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) →
      MemSobolev Ω s hs W G)
    (hL1 : Tendsto (fun j => eLpNorm (fun x => (Ws j).value x - W x) 1
      (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0))
    (hB : ∀ (s : ℝ) (hs : 1 ≤ s), s < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) →
      ∃ C : NNReal, ∀ j, MemSobolev Ω s hs (Ws j).value (fun x => WithLp.ofLp ((Ws j).grad x)) ∧
        eLpNorm (Ws j).value (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) +
          eLpNorm (fun x => WithLp.ofLp ((Ws j).grad x)) (ENNReal.ofReal s)
            (volume.restrict (Ω : Set (Fin n → ℝ))) ≤ (C : ENNReal))
    (hae : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      Tendsto (fun j => (Ws j).value x) atTop (𝓝 (W x)))
    (hT : ∀ (k : ℝ) (hk : 0 < k), ∃ w : ↥(P.testSubmodule Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k hk (W x)))
    :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    let S := (n : ℝ) * (p - 1) / ((n : ℝ) - 1)
    let D := fun j x => WithLp.ofLp ((Ws j).grad x)
    (∀ (t H : ℝ) (ht : 0 < t) (hH : 0 < H) (uH : ↥(P.testSubmodule Ω p)),
      (uH : SobolevSpace Ω p).value =ᵐ[μ] (fun x => trunc H hH (W x)) →
      ∃ ψ : ℕ → ↥(P.testSubmodule Ω p),
        (∀ j, IsTruncationOf t ht (Ws j - (uH : SobolevSpace Ω p)) (ψ j)) ∧
        atTop.limsup (fun j => ∫ x, ‖(ψ j : SobolevSpace Ω p).grad x‖ ^ p ∂μ) ≤ t * (M₀ : ℝ) / ν) ∧
    TendstoInMeasure μ D atTop G ∧
    ∃ φs : ℕ → ℕ, StrictMono φs ∧
      (∀ (s : ℝ) (hs : 1 ≤ s), s < S →
        MemSobolev Ω s hs W G ∧
        Tendsto (fun j => eLpNorm (fun x => (Ws (φs j)).value x - W x) (ENNReal.ofReal s) μ)
          atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fun x => D (φs j) x - G x) (ENNReal.ofReal s) μ)
          atTop (𝓝 0)) ∧
      (∀ᵐ x ∂μ, Tendsto (fun j => D (φs j) x) atTop (𝓝 (G x))) ∧
      ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
        (∀ j, MemLp (fun x => as (φs j) x (D (φs j) x)) (ENNReal.ofReal q) μ) ∧
        MemLp (fun x => a x (G x)) (ENNReal.ofReal q) μ ∧
        Tendsto (fun j => eLpNorm (fun x => as (φs j) x (D (φs j) x) - a x (G x))
          (ENNReal.ofReal q) μ) atTop (𝓝 0) := by
  dsimp only
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have hfin : μ Set.univ < ⊤ := by simpa [μ] using hΩb.measure_lt_top (μ := volume)
  have : IsFiniteMeasure μ := ⟨hfin⟩
  let S := sStar n p hp hpn
  have hS : 1 < S := by have := (sStar_spec n p hp hpn).1; linarith
  have hW₁ := hW 1 le_rfl hS
  have hcomp := comparison_limsup P hΩb hΩc hΩL hp hpn ν Λ hν hνΛ as has hsg a ha hg ha0 hzl
    σs hσs M₀ hM₀ Ws hWs W G hW₁ hae hT
  have hconv := comparison_in_measure P ν hν M₀ Ws hW₁ hae hT hcomp
  obtain ⟨φs, hφs, hGae⟩ := hconv.exists_seq_tendsto_ae
  let D := fun j x => WithLp.ofLp ((Ws j).grad x)
  have hDm (j : ℕ) : AEStronglyMeasurable (D j) μ :=
    (memSobolev_of_sobolevSpace (Ws j)).2.1.aestronglyMeasurable
  have hDa : TendstoInMeasure μ (fun j => D (φs j)) atTop G :=
    tendstoInMeasure_of_tendsto_ae (fun j => hDm (φs j)) hGae
  have hDb (r : ℝ) (hr : 1 ≤ r) (hrS : r < S) :
      ∃ C : NNReal, ∀ j, eLpNorm (fun x => len (D j x)) (ENNReal.ofReal r) μ ≤ (C : ENNReal) := by
    obtain ⟨C, hC⟩ := hB r hr hrS
    refine ⟨(n : NNReal) * C, fun j => ?_⟩
    rw [ENNReal.coe_mul]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := D j) (c := (n : ℝ))
      (continuous_len.comp_aestronglyMeasurable (hDm j))
      (ae_of_all _ fun x => by simpa only [norm_len] using len_le (D j x)) _).trans ?_
    rw [ENNReal.ofReal_natCast, ENNReal.coe_natCast]
    exact mul_le_mul' le_rfl (le_trans le_add_self (hC j).2)
  have hv := lem_zero_limits.strong_values Ω hΩb p hp hpn (fun j => (Ws (φs j)).value)
    (fun j => D (φs j)) W (hae.mono fun x hx => hx.comp hφs.tendsto_atTop)
    (hL1.comp hφs.tendsto_atTop) (fun r hr hrS => by
      obtain ⟨C, hC⟩ := hB r hr hrS
      exact ⟨C, fun j => hC (φs j)⟩)
  refine ⟨fun t H ht hH uH huH => ?_, hconv, φs, hφs, fun s hs hsS => ?_, hGae, ?_⟩
  · obtain ⟨ψ, hψ, _, hE⟩ := hcomp t H ht hH uH huH
    exact ⟨ψ, hψ, hE⟩
  · obtain ⟨r, hsr, hrS⟩ := exists_between hsS
    obtain ⟨C, hC⟩ := hDb r (hs.trans hsr.le) hrS
    obtain ⟨_, _, hlim⟩ := vec_vitali_below_exponent Ω.isOpen.measurableSet.nullMeasurableSet
      hfin (fun j => D (φs j)) G (fun j => hDm (φs j)) hDa r (hs.trans_lt hsr) C
      (fun j => hC (φs j)) s hs hsr
    refine ⟨hW s hs hsS, (hv s hs hsS).2, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
        fun j => ?_
    refine eLpNorm_mono ((hDm (φs j)).sub hW₁.2.1.aestronglyMeasurable) fun x => ?_
    rw [Real.norm_of_nonneg (len_nonneg _)]
    exact norm_le_len _
  · intro q hq hqS
    have hp1 : 0 < p - 1 := by linarith
    have hqS' : (p - 1) * q < S := by
      dsimp [S, sStar]
      convert mul_lt_mul_of_pos_left hqS hp1 using 1
      ring
    obtain ⟨s, hqs, hsS⟩ := exists_between hqS'
    have hqs1 : 1 < s := by nlinarith
    let r := s / (p - 1)
    have hqr : q < r := (lt_div_iff₀ hp1).2 (by simpa only [mul_comm] using hqs)
    have hr : 1 < r := hq.trans_lt hqr
    obtain ⟨C, hC⟩ := hDb s hqs1.le hsS
    let Fjs := fun j x => as (φs j) x (D (φs j) x)
    let F := fun x => a x (G x)
    have hFjm (j : ℕ) : AEStronglyMeasurable (Fjs j) μ :=
      aestronglyMeasurable_caratheodory_comp (has (φs j)) (hDm (φs j))
    have hFae : ∀ᵐ x ∂μ, Tendsto (fun j => Fjs j x) atTop (𝓝 (F x)) := by
      filter_upwards [hGae, hzl] with x hx hxz
      exact moving_field_on_subsequence (hxz) hφs hx
    have hFT := tendstoInMeasure_of_tendsto_ae hFjm hFae
    let B : ENNReal := ENNReal.ofReal Λ *
      (eLpNorm (fun _ : Fin n → ℝ => (1 : ℝ)) (ENNReal.ofReal r) μ + (C : ENNReal) ^ (p - 1))
    have hBfin : B ≠ ⊤ := by
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
      · exact (memLp_const (1 : ℝ) (p := ENNReal.ofReal r) (μ := μ)).eLpNorm_ne_top
      · exact ENNReal.rpow_ne_top_of_nonneg hp1.le ENNReal.coe_ne_top
    have hFb (j : ℕ) : eLpNorm (fun x => len (Fjs j x)) (ENNReal.ofReal r) μ ≤ B := by
      let g := fun x => len (D (φs j) x)
      have hgm := continuous_len.comp_aestronglyMeasurable (hDm (φs j))
      have hΛ : 0 ≤ Λ := (hν.trans hνΛ).le
      calc eLpNorm (fun x => len (Fjs j x)) (ENNReal.ofReal r) μ
          ≤ eLpNorm (Λ • ((fun _ => (1 : ℝ)) + fun x => ‖g x‖ ^ (p - 1))) (ENNReal.ofReal r) μ := by
            refine eLpNorm_mono_ae (continuous_len.comp_aestronglyMeasurable (hFjm j)) ?_
            filter_upwards [hsg (φs j)] with x hx
            rw [norm_len, Pi.smul_apply, smul_eq_mul, Pi.add_apply, norm_mul,
              Real.norm_of_nonneg hΛ, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg
                  (len_nonneg _)]
            exact (hx (D (φs j) x) 0 0).1
        _ ≤ ENNReal.ofReal Λ *
              (eLpNorm (fun _ : Fin n → ℝ => (1 : ℝ)) (ENNReal.ofReal r) μ +
                eLpNorm (fun x => ‖g x‖ ^ (p - 1)) (ENNReal.ofReal r) μ) := by
            rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hΛ]
            exact mul_le_mul' le_rfl (eLpNorm_add_le (ENNReal.one_le_ofReal.2 hr.le))
        _ ≤ B := by
            rw [eLpNorm_norm_rpow g hgm hp1, ← ENNReal.ofReal_mul (zero_le_one.trans hr.le)]
            have e : r * (p - 1) = s := div_mul_cancel₀ _ hp1.ne'
            rw [e]
            exact mul_le_mul' le_rfl (add_le_add le_rfl (ENNReal.rpow_le_rpow (hC (φs j)) hp1.le))
    obtain ⟨hFj, hF, hlim⟩ := vec_vitali_below_exponent Ω.isOpen.measurableSet.nullMeasurableSet
      hfin Fjs F hFjm hFT r hr B.toNNReal
      (fun j => by rw [ENNReal.coe_toNNReal hBfin]; exact hFb j) q hq hqr
    have ofLen {U : (Fin n → ℝ) → Fin n → ℝ} (hm : AEStronglyMeasurable U μ)
        (hU : MemLp (fun x => len (U x)) (ENNReal.ofReal q) μ) :
        MemLp U (ENNReal.ofReal q) μ :=
      hU.of_le hm (ae_of_all _ fun x => (norm_le_len _).trans (Real.le_norm_self _))
    refine ⟨fun j => ofLen (hFj j).1 (hFj j).2, ofLen hF.1 hF.2, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
        fun j => ?_
    refine eLpNorm_mono ((hFjm j).sub hF.1) fun x => ?_
    rw [Real.norm_of_nonneg (len_nonneg _)]
    exact norm_le_len _

end PLaplace.Paper

end
