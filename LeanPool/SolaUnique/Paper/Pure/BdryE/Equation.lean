/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsEnergyDirichletSolution
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.NullPreimage
import LeanPool.SolaUnique.Library.Classical.Vitali.WeakEndpoint
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Sobolev.Product.ZeroMultiplier
import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.Density
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! # Bdry E: Equation -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace PLaplace.Paper.lem_bdry_E

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]

private theorem zero_pairing_of_cutoff
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
    {K : Set (Fin n → ℝ)} {χ : (Fin n → ℝ) → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχK : ∀ x ∈ K, χ x = 0)
    {α : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    (hαK : α.totalVariation {x | (x : Fin n → ℝ) ∉ K} = 0)
    {L : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ}
    (hL : IsEnergyPairing Problem.dirichlet Ω hΩb hΩL p α L)
    (hp : 1 < p) (φ : ↥(zeroTraceSubspace Ω p))
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      χ x ≠ 1 → (φ : SobolevSpace Ω p).value x = 0) : L φ = 0 := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have hbounded {E : Type} [NormedAddCommGroup E] {f : (Fin n → ℝ) → E}
      (hf : Continuous f) : MemLp f ⊤ μ := by
    obtain ⟨C, hC⟩ := (hΩb.isCompact_closure.bddAbove_image hf.norm.continuousOn : BddAbove
      ((fun x => ‖f x‖) '' closure (Ω : Set (Fin n → ℝ))))
    refine memLp_top_of_bound hf.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact hC ⟨x, subset_closure hx, rfl⟩
  let H := fun (x : Fin n → ℝ) (i : Fin n) => fderiv ℝ χ x (Pi.single i 1)
  have hH : Continuous H :=
    continuous_pi fun i => (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨M, hM, -⟩ := exists_mul_w1infty (Ω := Ω) (r := p) (η := χ) (H := H)
    (hbounded hχ.continuous) (hbounded hH) (hasWeakGradient_of_contDiff hχ)
  have hMzero {v : SobolevSpace Ω p} (hv : v ∈ zeroTraceSubspace Ω p) :
      M v ∈ zeroTraceSubspace Ω p :=
    P5_map_mem M (fun v => (hM v).1) hv
  obtain ⟨ψ, z, hz, hzlim⟩ := Capacity.exists_smooth_approx_zero hp Ω φ
  have hext {v w : SobolevSpace Ω p} (h : v.value =ᵐ[μ] w.value) : v = w := by
    apply Subtype.ext
    apply WithLp.ofLp_injective
    exact Prod.ext (Lp.ext h) (Lp.ext (sobolev_grad_ae_eq h))
  have hfix : M (φ : SobolevSpace Ω p) = φ := by
    apply hext
    filter_upwards [(hM φ).1, hφ] with x hx hx'
    rw [hx]
    by_cases h : χ x = 1
    · simp [h]
    · simp [hx' h]
  let w (j : ℕ) : ↥(zeroTraceSubspace Ω p) := ⟨M (z j), hMzero (z j).2⟩
  have hwlim : Tendsto w atTop (𝓝 φ) := by
    apply tendsto_subtype_rng.2
    change Tendsto (fun j => M (z j)) atTop (𝓝 (φ : SobolevSpace Ω p))
    rw [← hfix]
    exact (M.continuous.tendsto (φ : SobolevSpace Ω p)).comp
      ((continuous_subtype_val.tendsto φ).comp hzlim)
  have hw : ∀ j, L (w j) = 0 := by
    intro j
    obtain ⟨hs, hc, hsupport, hv, -⟩ := hz j
    obtain ⟨v, hva, -, hLv⟩ := hL (fun x => χ x * ψ j x)
      ⟨hχ.mul hs, hc.mul_left, tsupport_mul_subset_right.trans hsupport⟩
    have he : (v : SobolevSpace Ω p) = (w j : SobolevSpace Ω p) := by
      apply hext
      filter_upwards [hva, hv, (hM (z j)).1] with x h₁ h₂ h₃
      change v.val.value x = (M (z j)).value x
      rw [h₁, h₃, h₂]
    rw [← Subtype.ext he, hLv]
    have hae : ∀ᵐ (x : ↥(Problem.dirichlet.carrier Ω)) ∂α.variation, (x : Fin n → ℝ) ∈ K := by
      rw [← SignedMeasure.totalVariation_eq_variation, ae_iff]
      exact hαK
    rw [VectorMeasure.integral_congr_ae (g := fun _ => 0) (by
      filter_upwards [hae] with x hx
      simp [hχK _ hx]), VectorMeasure.integral_zero]
  exact tendsto_nhds_unique ((L.continuous.tendsto φ).comp hwlim)
    (tendsto_const_nhds.congr (fun j => (hw j).symm))

omit [Fact (1 ≤ p)] in
private theorem flux_bound_from_energy
    {D : Set (Fin n → ℝ)} {χ : (Fin n → ℝ) → ℝ}
    (hD : D ⊆ (Ω : Set (Fin n → ℝ))) (hDmeas : MeasurableSet D)
    (hχD : ∀ x ∈ D, χ x = 1) (hp : 1 < p)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hgr : ∀ᵐ x ∂volume.restrict D, ∀ z, len (b x z) ≤ Λ * len z ^ (p - 1))
    (U : ℕ → SobolevSpace Ω p)
    (hm : ∀ j, AEStronglyMeasurable (fun x => len (b x (WithLp.ofLp ((U j).grad x))))
      (volume.restrict D))
    (hco1 : (⨆ j, ∫⁻ x in (Ω : Set (Fin n → ℝ)),
        ENNReal.ofReal (χ x ^ p * len (WithLp.ofLp ((U j).grad x)) ^ p)) < ⊤) :
    ∃ C : NNReal, ∀ j, eLpNorm (fun x => len (b x (WithLp.ofLp ((U j).grad x))))
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict D) ≤ (C : ENNReal) := by
  let q := p / (p - 1)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq : 0 < q := div_pos hp0 (sub_pos.mpr hp)
  have he : (p - 1) * q = p := by dsimp [q]; field_simp
  let A := ⨆ j, ∫⁻ x in (Ω : Set (Fin n → ℝ)),
        ENNReal.ofReal (χ x ^ p * len (WithLp.ofLp ((U j).grad x)) ^ p)
  let B := (ENNReal.ofReal (Λ ^ q) * A) ^ q⁻¹
  have hB : B < ⊤ := ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hq.le)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hco1).ne
  refine ⟨B.toNNReal, fun j => ?_⟩
  rw [ENNReal.coe_toNNReal hB.ne]
  let f := fun x => len (b x (WithLp.ofLp ((U j).grad x)))
  have hi : eLpNorm f (ENNReal.ofReal q) (volume.restrict D) ^ q =
      ∫⁻ x in D, ENNReal.ofReal (‖f x‖ ^ q) :=
    (lintegral_ofReal_norm_rpow_eq hq (hm j)).symm
  have hle : (∫⁻ x in D, ENNReal.ofReal (‖f x‖ ^ q)) ≤ ENNReal.ofReal (Λ ^ q) * A := by
    calc
      _ ≤ ∫⁻ x in D, ENNReal.ofReal (Λ ^ q *
          (χ x ^ p * len (WithLp.ofLp ((U j).grad x)) ^ p)) := by
        apply lintegral_mono_ae
        filter_upwards [hgr, ae_restrict_mem hDmeas] with x hx hxD
        apply ENNReal.ofReal_le_ofReal
        rw [Real.norm_of_nonneg (len_nonneg _), hχD x hxD, Real.one_rpow, one_mul]
        refine (Real.rpow_le_rpow (len_nonneg _) (hx _) hq.le).trans_eq ?_
        rw [Real.mul_rpow hΛ (Real.rpow_nonneg (len_nonneg _) _),
          ← Real.rpow_mul (len_nonneg _), he]
      _ = ENNReal.ofReal (Λ ^ q) * ∫⁻ x in D,
          ENNReal.ofReal (χ x ^ p * len (WithLp.ofLp ((U j).grad x)) ^ p) := by
        simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg hΛ _)]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Λ ^ q) * A := by
        gcongr
        exact (lintegral_mono_set hD).trans (le_iSup (fun k => ∫⁻ x in (Ω : Set (Fin n → ℝ)),
          ENNReal.ofReal (χ x ^ p * len (WithLp.ofLp ((U k).grad x)) ^ p)) j)
  change eLpNorm f (ENNReal.ofReal q) (volume.restrict D) ≤ B
  have hpow := ENNReal.rpow_le_rpow (hi.trans_le hle) (inv_nonneg.mpr hq.le)
  rwa [ENNReal.rpow_rpow_inv hq.ne'] at hpow

/-- `lem:bdry-E#equation`: under (co1) and the additional convergence
assumptions of `lem:bdry-E`, the limiting flux pairs to zero with every zero-trace test
vanishing a.e. off `{χ = 1}`. The gradient of the test also vanishes there, and the flux
pairing is integrable over the full domain. -/
theorem equation (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (hb : IsCenteredField Ω p hp hpn b)
    (K₀ : Set (Fin n → ℝ)) (_hK₀ : IsCompact K₀) (_hK₀Ω : K₀ ⊆ (Ω : Set (Fin n → ℝ)))
    (χ : (Fin n → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ) (_hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχK₀ : ∃ W : Set (Fin n → ℝ), IsOpen W ∧ K₀ ⊆ W ∧ ∀ x ∈ W, χ x = 0)
    (_hχbdry : ∃ W : Set (Fin n → ℝ), IsOpen W ∧ frontier (Ω : Set (Fin n → ℝ)) ⊆ W ∧
      ∀ x ∈ W, χ x = 1)
    (α : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (_hα : ∀ j, IsEnergyMeasure Problem.dirichlet Ω hΩb p (α j))
    (hαK₀ : ∀ j, (α j).totalVariation {x | (x : Fin n → ℝ) ∉ K₀} = 0)
    (_hαbd : (⨆ j, (α j).totalVariation Set.univ) < ⊤)
    (gs : ℕ → TraceSpace Ω hΩb hΩL p) (_hgs : Bornology.IsBounded (Set.range gs))
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, IsEnergyDirichletSolution Ω hΩb hΩL p b (α j) 0 (gs j) (U j))
    (hco1 : (⨆ j, ∫⁻ x in (Ω : Set (Fin n → ℝ)),
        ENNReal.ofReal (χ x ^ p * len (WithLp.ofLp ((U j).grad x)) ^ p)) < ⊤)
    (g : TraceSpace Ω hΩb hΩL p) (_hgs_lim : Tendsto gs atTop (𝓝 g))
    (u : (Fin n → ℝ) → ℝ) (Gu : (Fin n → ℝ) → (Fin n → ℝ)) (_hGu : HasWeakGradient Ω u Gu)
    (_hu : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      Tendsto (fun j => (U j).value x) atTop (𝓝 (u x)))
    (hgrad : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      Tendsto (fun j => WithLp.ofLp ((U j).grad x)) atTop (𝓝 (Gu x))) :
    ∀ φ : ↥(zeroTraceSubspace Ω p),
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
        χ x ≠ 1 → (φ : SobolevSpace Ω p).value x = 0) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
        χ x ≠ 1 → WithLp.ofLp ((φ : SobolevSpace Ω p).grad x) = 0) ∧
      Integrable (fun x => dot (b x (Gu x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (b x (Gu x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) = 0 := by
  intro φ hφ
  let D : Set (Fin n → ℝ) := (Ω : Set (Fin n → ℝ)) ∩ {x | χ x = 1}
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let μD := volume.restrict D
  have hDΩ : D ⊆ (Ω : Set (Fin n → ℝ)) := Set.inter_subset_left
  have hD : MeasurableSet D := Ω.isOpen.measurableSet.inter
    (isClosed_eq hχ.continuous continuous_const).measurableSet
  have hμ : μD ≤ μ := Measure.restrict_mono hDΩ le_rfl
  have hμD : μ.restrict D = μD := by
    rw [Measure.restrict_restrict hD, Set.inter_eq_left.mpr hDΩ]
  have hfin : μD Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hDΩ).trans_lt hΩb.measure_lt_top
  have : IsFiniteMeasure μD := ⟨hfin⟩
  have hp' : 1 < p := one_lt_two.trans hp
  let q := p / (p - 1)
  have hq : 1 < q := (lt_div_iff₀ (sub_pos.mpr hp')).2 (by linarith)
  have hqp : q / (q - 1) = p := by
    have h : q - 1 = 1 / (p - 1) := by dsimp [q]; field_simp; ring
    rw [h]
    simp [q, sub_ne_zero.mpr hp'.ne']
  have hpq : q.HolderConjugate p := by
    rw [← hqp]
    exact (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  have : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal p) 1 :=
    hpq.ennrealOfReal
  obtain ⟨ν, Λ, hstruct⟩ := hb
  let Fj := fun j x => b x (WithLp.ofLp ((U j).grad x))
  let F := fun x => b x (Gu x)
  have hF : ∀ j, AEStronglyMeasurable (Fj j) μD := fun j =>
    (aestronglyMeasurable_caratheodory_comp hstruct.1
      ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable
          _))).mono_measure hμ
  have hlim : TendstoInMeasure μD Fj atTop F := by
    apply tendstoInMeasure_of_tendsto_ae hF
    filter_upwards [ae_mono hμ hstruct.1.2, ae_mono hμ hgrad] with x hx hx'
    exact (hx.tendsto _).comp hx'
  have hgr : ∀ᵐ x ∂μD, ∀ z, len (b x z) ≤ Λ * len z ^ (p - 1) := by
    filter_upwards [ae_mono hμ hstruct.2.2.2.2] with x hx z
    exact (hx z z z).1
  obtain ⟨C, hC⟩ := flux_bound_from_energy hDΩ hD (fun _ hx => hx.2) hp'
    (zero_le_one.trans hstruct.2.2.2.1)
    hgr U (fun j => continuous_len.comp_aestronglyMeasurable (hF j)) hco1
  obtain ⟨⟨hFm, hFp⟩, hweak⟩ :=
    vec_weak_limit_at_exponent hD.nullMeasurableSet hfin Fj F hF hlim q hq C hC
  let V := fun x => WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)
  have hVm : MemLp (fun x => len (V x)) (ENNReal.ofReal p) μD := by
    simpa only [V, ← norm_ofLp_eq_len] using
      ((Lp.memLp (φ : SobolevSpace Ω p).grad).mono_measure hμ).norm
  have hVa : AEStronglyMeasurable V μD :=
    (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (φ : SobolevSpace Ω p).grad).mono_measure hμ)
  have hV0 : ∀ᵐ x ∂μ, χ x ≠ 1 → V x = 0 := by
    have hzero := grad_zero_on_null_preimage (Fact.out : 1 ≤ p)
      (memSobolevLoc_of_sobolevSpace Fact.out (φ : SobolevSpace Ω p)) (measure_singleton (0 : ℝ))
    filter_upwards [hzero, hφ] with x hx hφx hχx
    exact hx (hφx hχx)
  have hind (B : (Fin n → ℝ) → (Fin n → ℝ)) :
      D.indicator (fun x => dot (B x) (V x)) =ᵐ[μ] fun x => dot (B x) (V x) := by
    filter_upwards [hV0, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    by_cases h : x ∈ D
    · simp [h]
    · have hχx : χ x ≠ 1 := fun h' => h ⟨hxΩ, h'⟩
      simp [h, hx hχx, dot]
  have heq (B : (Fin n → ℝ) → (Fin n → ℝ)) :
      ∫ x, dot (B x) (V x) ∂μD = ∫ x, dot (B x) (V x) ∂μ := by
    rw [← hμD, ← integral_indicator hD]
    exact integral_congr_ae (hind B)
  have hj : ∀ j, ∫ x, dot (Fj j x) (V x) ∂μD = 0 := by
    intro j
    obtain ⟨L, hL, htest⟩ := (hU j).1
    obtain ⟨W, _, hKW, hχW⟩ := hχK₀
    rw [heq]
    have hL0 := zero_pairing_of_cutoff hχ (fun x hx => hχW x (hKW hx)) (hαK₀ j) hL hp' φ hφ
    have hload : (0 : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ) φ = 0 := rfl
    simpa only [Fj, V, μ, hL0, hload, add_zero] using (htest φ).2
  have hi : Integrable (fun x => dot (F x) (V x)) μD :=
    V2_integrable_dot hFm hVa hFp.eLpNorm_lt_top hVm.eLpNorm_lt_top
  have hw := hweak V hVa (hqp ▸ hVm : MemLp (fun x => len (V x))
    (ENNReal.ofReal (q / (q - 1))) μD)
  have hiD : IntegrableOn (fun x => dot (F x) (V x)) D μ := by
    rw [IntegrableOn, hμD]
    exact hi
  refine ⟨hV0, ((integrable_indicator_iff hD).2 hiD).congr (hind F), ?_⟩
  rw [← heq]
  exact tendsto_nhds_unique hw (tendsto_const_nhds.congr (fun j => (hj j).symm))

end PLaplace.Paper.lem_bdry_E

end
