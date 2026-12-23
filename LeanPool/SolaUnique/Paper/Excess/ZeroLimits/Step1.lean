/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.EnergylemMeasure
public import LeanPool.SolaUnique.Paper.Prelim.Qc.BorelVersion
public import LeanPool.SolaUnique.Paper.Prelim.Ramps.Spec
public import LeanPool.SolaUnique.Paper.Excess.A0.Calculus
public import LeanPool.SolaUnique.Frozen.Solution.SatisfiesEnergyEquation
public import LeanPool.SolaUnique.Library.Common.ZeroTraceTruncation
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.ZeroTrace
public import LeanPool.SolaUnique.Library.Sobolev.Product.BoundedZero
public import LeanPool.SolaUnique.Library.Classical.Vitali.WeakEndpoint
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Variation
public import LeanPool.SolaUnique.Library.Common.Flux

/-! # Zero Limits: Step1 -/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Paper

variable {n : ℕ} {P : Problem} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
variable {p : ℝ} [Fact (1 ≤ p)]

private theorem bounded_energy_pairing
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (hp : 2 < p) (hpn : p < n)
    (σ : SignedMeasure ↥(P.carrier Ω)) (hσ : IsEnergyMeasure P Ω hb p σ)
    (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (hpair : IsEnergyPairing P Ω hb hL p σ L)
    (w : ↥(P.testSubmodule Ω p)) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), |(w : SobolevSpace Ω p).value x| ≤ C) :
    |L w| ≤ C * σ.totalVariation.real Set.univ := by
  let v : SobolevSpace Ω p := w
  have hm : MemLp v.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) C (by simpa only [Real.norm_eq_abs] using hw)
  obtain ⟨f, -, hfbd, hfrep, -⟩ :=
    lem_qc.borel_version p hp hpn P Ω hb hc hL v hm
  obtain ⟨-, hrep⟩ := ((energylem_measure Ω hb hc hL p hp hpn).1 P σ hσ).2.2 L hpair w hm f hfrep
  have hn : (eLpNorm v.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal ≤ C := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _), ← ENNReal.toReal_ofReal hC]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound (by simpa only [Real.norm_eq_abs] using hw))
  rw [hrep]
  exact Radon.R2_abs_integral_le σ hC fun x => (hfbd x).trans hn

private theorem continuous_memLp_top
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {E : Type*} [NormedAddCommGroup E]
    {f : (Fin n → ℝ) → E} (hf : Continuous f) :
    MemLp f ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have hK := (Metric.isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure, hb.closure⟩ :
    IsCompact (closure (Ω : Set (Fin n → ℝ))))
  obtain ⟨C, hC⟩ := (hK.image hf.norm).bddAbove
  exact memLp_top_of_bound hf.aestronglyMeasurable C <|
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx =>
      hC (Set.mem_image_of_mem _ (subset_closure hx))

private theorem smooth_test_gradient
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {w : SobolevSpace Ω p}
    (hw : w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ) :
    (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x i => fderiv ℝ φ x (Pi.single i 1)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hD : Continuous (fun x => (fun i => fderiv ℝ φ x (Pi.single i 1) : Fin n → ℝ)) :=
    continuous_pi fun i => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hjet : MemSobolev Ω p Fact.out φ (fun x i => fderiv ℝ φ x (Pi.single i 1)) :=
    ⟨(continuous_memLp_top hb hφ.continuous).mono_exponent le_top,
      (continuous_memLp_top hb hD).mono_exponent le_top, hasWeakGradient_of_contDiff hφ⟩
  obtain ⟨z, hzv, hzg⟩ := exists_sobolev_of_memSobolev_fact hjet
  exact (sobolev_ofLp_grad_ae_eq (hw.trans hzv.symm)).trans hzg

private theorem ramp_bounds (κ ℓ : ℝ) (hℓ : 0 < ℓ) (s : ℝ) :
    0 ≤ ramp κ ℓ hℓ s ∧ ramp κ ℓ hℓ s ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg (le_max_right _ _) hℓ.le), min_le_left _ _⟩

private theorem ramp_lipschitz (κ ℓ : ℝ) (hℓ : 0 < ℓ) :
    LipschitzWith ⟨ℓ⁻¹, inv_nonneg.mpr hℓ.le⟩ (ramp κ ℓ hℓ) := by
  have h : LipschitzWith ⟨ℓ⁻¹, inv_nonneg.mpr hℓ.le⟩
      (fun s : ℝ => max (s - κ) 0 / ℓ) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, div_sub_div_same, abs_div, abs_of_pos hℓ, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        (lipschitzWith_shifted_posPart κ).dist_le_mul x y) (inv_nonneg.mpr hℓ.le)
  exact h.const_min 1

private theorem ramp_deriv_nonneg (κ ℓ : ℝ) (hℓ : 0 < ℓ) (s : ℝ) :
    0 ≤ deriv (ramp κ ℓ hℓ) s := by
  apply Monotone.deriv_nonneg
  intro a b hab
  exact min_le_min le_rfl (div_le_div_of_nonneg_right (max_le_max (sub_le_sub_right hab _)
      le_rfl) hℓ.le)

private theorem ramp_mem_test
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hp : 1 < p)
    (u : ↥(P.testSubmodule Ω p)) (κ ℓ : ℝ) (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) :
    ∃ r : ↥(P.testSubmodule Ω p),
      (r : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => ramp κ ℓ hℓ ((u : SobolevSpace Ω p).value x)) ∧
      (fun x => WithLp.ofLp ((r : SobolevSpace Ω p).grad x)) =ᵐ[
        volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => deriv (ramp κ ℓ hℓ) ((u : SobolevSpace Ω p).value x) •
          WithLp.ofLp ((u : SobolevSpace Ω p).grad x)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  let U : SobolevSpace Ω p := u
  have hmem : MemLp (fun x => ramp κ ℓ hℓ (U.value x)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    MemLp.of_bound ((ramp_lipschitz κ ℓ hℓ).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable _)) 1 (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (ramp_bounds κ ℓ hℓ _).1]
        exact (ramp_bounds κ ℓ hℓ _).2)
  obtain ⟨z, hzv, hzg⟩ := exists_sobolev_of_memSobolev_fact
    (lipschitz_comp_jet Fact.out (memSobolev_of_sobolevSpace U) (ramp_lipschitz κ ℓ hℓ) hmem)
  cases P with
  | neumann => exact ⟨⟨z, Submodule.mem_top⟩, hzv, hzg⟩
  | dirichlet =>
    let u₀ : zeroTraceSubspace Ω p := u
    obtain ⟨q, hqv, -⟩ := exists_cut_zeroTrace hp
      (LipschitzWith.const (α := Fin n → ℝ) κ) (fun _ => hκ) u₀ hℓ
    let r : zeroTraceSubspace Ω p := ℓ⁻¹ • q
    have hr : (r : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => ramp κ ℓ hℓ (U.value x)) := by
      change ⇑(ℓ⁻¹ • (q : SobolevSpace Ω p).value) =ᵐ[_] _
      filter_upwards [Lp.coeFn_smul ℓ⁻¹ (q : SobolevSpace Ω p).value, hqv] with x hx hqx
      rw [hx, Pi.smul_apply, smul_eq_mul, hqx, sub_zero, ramp, div_eq_mul_inv]
      change ℓ⁻¹ * (max (U.value x - κ) 0 - max (U.value x - κ - ℓ) 0) = _
      by_cases h : U.value x - κ ≤ ℓ
      · rw [max_eq_right (sub_nonpos.2 h), sub_zero, min_eq_right]
        · ring
        · rw [← div_eq_mul_inv, div_le_one hℓ]
          exact max_le h hℓ.le
      · have ht : 0 ≤ U.value x - κ - ℓ := sub_nonneg.2 (le_of_not_ge h)
        rw [max_eq_left ht, max_eq_left (by linarith), min_eq_left]
        · have e : U.value x - κ - (U.value x - κ - ℓ) = ℓ := by ring
          rw [e, inv_mul_cancel₀ hℓ.ne']
        · rw [← div_eq_mul_inv, le_div_iff₀ hℓ, one_mul]
          exact le_of_not_ge h
    exact ⟨r, hr, (sobolev_ofLp_grad_ae_eq (hr.trans hzv.symm)).trans hzg⟩

private theorem smooth_test_product
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {φ : (Fin n → ℝ) → ℝ} (hφ : P.IsSmoothTest Ω φ) (hφs : ContDiff ℝ ∞ φ)
    {u : (Fin n → ℝ) → ℝ} {D : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : MemSobolev Ω p Fact.out u D)
    (hub : MemLp u ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ∃ z : ↥(P.testSubmodule Ω p),
      (z : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => φ x * u x) ∧
      (fun x => WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) =ᵐ[
        volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => φ x • D x + u x • (fun i => fderiv ℝ φ x (Pi.single i 1))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hDb : MemLp (fun x => (fun i => fderiv ℝ φ x (Pi.single i 1) : Fin n → ℝ)) ⊤
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    continuous_memLp_top hb <|
      continuous_pi fun i => (hφs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφb := continuous_memLp_top hb hφs.continuous
  have hφjet : MemSobolev Ω p Fact.out φ (fun x i => fderiv ℝ φ x (Pi.single i 1)) :=
    ⟨hφb.mono_exponent le_top, hDb.mono_exponent le_top, hasWeakGradient_of_contDiff hφs⟩
  have h := (bounded_mul_jet Fact.out hφjet hu hφb hub).1
  obtain ⟨z, hzv, hzg⟩ := exists_sobolev_of_memSobolev_fact h
  have hz : z ∈ P.testSubmodule Ω p := by
    cases P with
    | neumann => exact Submodule.mem_top
    | dirichlet =>
      refine mem_zeroTraceSubspace_of_isCompact z hφ.2.1 hφ.2.2 ?_
      filter_upwards [hzv] with x hx hK
      rw [hx, image_eq_zero_of_notMem_tsupport hK, zero_mul]
  exact ⟨⟨z, hz⟩, hzv, hzg⟩

private theorem tested_cutoff_upper (P : Problem)
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (hp : 2 < p) (hpn : p < n)
    (u : ↥(P.testSubmodule Ω p)) (σ : SignedMeasure ↥(P.carrier Ω))
    (hσ : IsEnergyMeasure P Ω hb p σ)
    (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (hpair : IsEnergyPairing P Ω hb hL p σ L)
    (A : (Fin n → ℝ) → (Fin n → ℝ))
    (hA : ∀ w : ↥(P.testSubmodule Ω p),
      Integrable (fun x => dot (A x) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) =
        L w)
    (hpos : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      0 ≤ dot (A x) (WithLp.ofLp ((u : SobolevSpace Ω p).grad x)))
    (φ : (Fin n → ℝ) → ℝ) (hφ : P.IsSmoothTest Ω φ) (hφs : ContDiff ℝ ∞ φ)
    (C : ℝ) (hC : 0 ≤ C) (hφC : ∀ x ∈ (Ω : Set (Fin n → ℝ)), |φ x| ≤ C)
    (κ ℓ : ℝ) (hκ : 0 < κ) (hℓ : 0 < ℓ) :
    (∫ x in (Ω : Set (Fin n → ℝ)), evenCutoff κ ℓ hκ hℓ ((u : SobolevSpace Ω p).value x) *
        dot (A x) (fun i => fderiv ℝ φ x (Pi.single i 1))) ≤
      C * σ.totalVariation.real Set.univ := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  let U : SobolevSpace Ω p := u
  let DU := fun x => WithLp.ofLp (U.grad x)
  let R := ramp κ ℓ hℓ
  let r := fun x => R (U.value x) + R (-U.value x)
  let H := fun x => (deriv R (U.value x) - deriv R (-U.value x)) • DU x
  let Dφ := fun x i => fderiv ℝ φ x (Pi.single i 1)
  have hrbd (s : ℝ) : 0 ≤ R s ∧ 0 ≤ R (-s) ∧ R s + R (-s) ≤ 1 := by
    refine ⟨(ramp_bounds κ ℓ hℓ _).1, (ramp_bounds κ ℓ hℓ _).1, ?_⟩
    change ramp κ ℓ hℓ s + ramp κ ℓ hℓ (-s) ≤ 1
    by_cases hs : 0 ≤ s
    · rw [(ramp_spec κ ℓ hℓ).1 (-s) (by linarith), add_zero]
      exact (ramp_bounds κ ℓ hℓ _).2
    · rw [(ramp_spec κ ℓ hℓ).1 s (by linarith), zero_add]
      exact (ramp_bounds κ ℓ hℓ _).2
  obtain ⟨up, hp_v, hp_g⟩ := ramp_mem_test hb (by linarith : 1 < p) u κ ℓ hκ.le hℓ
  obtain ⟨um, hm_v, hm_g⟩ := ramp_mem_test hb (by linarith : 1 < p) (-u) κ ℓ hκ.le hℓ
  let Bp : SobolevSpace Ω p := up
  let Bm : SobolevSpace Ω p := um
  have hm_v' : Bm.value =ᵐ[μ] (fun x => R (-U.value x)) := by
    filter_upwards [hm_v, Lp.coeFn_neg U.value] with x hx hv
    change Bm.value x = R ((-U.value) x) at hx
    rw [hx, hv]
    rfl
  have hm_g' : (fun x => WithLp.ofLp (Bm.grad x)) =ᵐ[μ]
      (fun x => (-deriv R (-U.value x)) • DU x) := by
    filter_upwards [hm_g, Lp.coeFn_neg U.value, Lp.coeFn_neg U.grad] with x hx hv hg
    change WithLp.ofLp (Bm.grad x) = _
    change WithLp.ofLp (Bm.grad x) = deriv R ((-U.value) x) • WithLp.ofLp ((-U.grad) x) at hx
    rw [hx, hv, hg, Pi.neg_apply, Pi.neg_apply, WithLp.ofLp_neg, smul_neg, neg_smul]
  have hrv : (Bp + Bm).value =ᵐ[μ] r := by
    change ⇑(Bp.value + Bm.value) =ᵐ[μ] r
    filter_upwards [Lp.coeFn_add Bp.value Bm.value, hp_v, hm_v'] with x hx hpv hmv
    rw [hx, Pi.add_apply]
    exact congrArg₂ (· + ·) hpv hmv
  have hrg : (fun x => WithLp.ofLp ((Bp + Bm).grad x)) =ᵐ[μ] H := by
    change (fun x => WithLp.ofLp ((Bp.grad + Bm.grad) x)) =ᵐ[μ] H
    filter_upwards [Lp.coeFn_add Bp.grad Bm.grad, hp_g, hm_g'] with x hx hpg hmg
    change WithLp.ofLp ((Bp.grad + Bm.grad) x) = _
    rw [hx, Pi.add_apply, WithLp.ofLp_add, hpg, hmg]
    change deriv R (U.value x) • DU x + (-deriv R (-U.value x)) • DU x =
      (deriv R (U.value x) - deriv R (-U.value x)) • DU x
    rw [sub_smul, neg_smul, sub_eq_add_neg]
  have hrLp := memSobolev_of_sobolevSpace (Bp + Bm)
  have hrjet : MemSobolev Ω p Fact.out r H :=
    ⟨hrLp.1.ae_eq hrv, hrLp.2.1.ae_eq hrg,
      hasWeakGradient_congr_ae hrLp.2.2 hrv hrg⟩
  have hrt : MemLp r ⊤ μ :=
    memLp_top_of_bound hrjet.1.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      obtain ⟨hpos₁, hpos₂, hsum⟩ := hrbd (U.value x)
      rw [Real.norm_of_nonneg (add_nonneg hpos₁ hpos₂)]
      exact hsum)
  obtain ⟨z, hzv, hzg⟩ := smooth_test_product hb hφ hφs hrjet hrt
  obtain ⟨v, hv, -, -⟩ := hpair φ hφ
  let V : SobolevSpace Ω p := v
  let Z : SobolevSpace Ω p := z
  have hvg := smooth_test_gradient hb hφs hv
  let w := v - z + C • (up - um)
  have hwv : ∀ᵐ x ∂μ, |(w : SobolevSpace Ω p).value x| ≤ C := by
    change ∀ᵐ x ∂μ, |((V.value - Z.value) + C • (Bp.value - Bm.value)) x| ≤ C
    filter_upwards [Lp.coeFn_add (V.value - Z.value) (C • (Bp.value - Bm.value)),
      Lp.coeFn_sub V.value Z.value, Lp.coeFn_smul C (Bp.value - Bm.value),
      Lp.coeFn_sub Bp.value Bm.value, hv, hzv, hp_v, hm_v',
      ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 h3 h4 h5 h6 h7 h8 hx
    rw [h1, Pi.add_apply, h2, h3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h4, Pi.sub_apply,
      h5, h6, h7, h8]
    change |φ x - φ x * (R (U.value x) + R (-U.value x)) +
      C * (R (U.value x) - R (-U.value x))| ≤ C
    obtain ⟨h1, h2, h3⟩ := hrbd (U.value x)
    have hcφ := abs_le.1 (hφC x hx)
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ φ x + C by linarith)
        (show 0 ≤ 1 - (R (U.value x) + R (-U.value x)) by linarith), mul_nonneg hC h1]
    · nlinarith [mul_nonneg (show 0 ≤ C - φ x by linarith)
        (show 0 ≤ 1 - (R (U.value x) + R (-U.value x)) by linarith), mul_nonneg hC h2]
  have hwg : ∀ᵐ x ∂μ, dot (A x) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) =
      (1 - r x) * dot (A x) (Dφ x) +
        ((C - φ x) * deriv R (U.value x) + (C + φ x) * deriv R (-U.value x)) *
          dot (A x) (DU x) := by
    change ∀ᵐ x ∂μ, dot (A x) (WithLp.ofLp (((V.grad - Z.grad) + C • (Bp.grad - Bm.grad)) x)) = _
    filter_upwards [Lp.coeFn_add (V.grad - Z.grad) (C • (Bp.grad - Bm.grad)),
      Lp.coeFn_sub V.grad Z.grad, Lp.coeFn_smul C (Bp.grad - Bm.grad),
      Lp.coeFn_sub Bp.grad Bm.grad, hvg, hzg, hp_g, hm_g'] with x h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1, Pi.add_apply, h2, h3, Pi.sub_apply, Pi.smul_apply, h4, Pi.sub_apply]
    change WithLp.ofLp (V.grad x) = Dφ x at h5
    change WithLp.ofLp (Z.grad x) = φ x • H x + r x • Dφ x at h6
    change WithLp.ofLp (Bp.grad x) = deriv R (U.value x) • DU x at h7
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, h5, h6, h7, h8,
      dot_add_right, ← dot_sub_right, dot_smul, H]
    ring
  have hi : Integrable (fun x => dot (A x) (Dφ x)) μ :=
    (hA v).1.congr (hvg.mono fun x hx => congrArg (dot (A x)) hx)
  have hig : Integrable (fun x => (1 - r x) * dot (A x) (Dφ x)) μ := by
    apply hi.bdd_mul (c := 1) (f := fun x => 1 - r x)
    · exact (aestronglyMeasurable_const.sub hrjet.1.aestronglyMeasurable)
    · exact ae_of_all _ fun x => by
        obtain ⟨h1, h2, h3⟩ := hrbd (U.value x)
        rw [Real.norm_of_nonneg (sub_nonneg.2 h3)]
        linarith
  have hle : (∫ x, (1 - r x) * dot (A x) (Dφ x) ∂μ) ≤ L w := by
    rw [← (hA w).2]
    refine integral_mono_ae hig (hA w).1 ?_
    filter_upwards [hwg, hpos, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hAx hxΩ
    rw [hx]
    have hφx := abs_le.1 (hφC x hxΩ)
    have hcoef : 0 ≤ (C - φ x) * deriv R (U.value x) + (C + φ x) * deriv R (-U.value x) :=
      add_nonneg (mul_nonneg (by linarith) (ramp_deriv_nonneg κ ℓ hℓ _))
        (mul_nonneg (by linarith) (ramp_deriv_nonneg κ ℓ hℓ _))
    exact le_add_of_nonneg_right (mul_nonneg hcoef hAx)
  have hout := hle.trans ((le_abs_self _).trans (bounded_energy_pairing hb hc hL hp hpn σ hσ L
      hpair w hC hwv))
  simpa only [evenCutoff, r, R, U, Dφ, sub_sub] using hout

/-- `lem:zero-limits#step1`.
Each truncation obeys the energy and flux estimates with the common total variation bound. -/
theorem lem_zero_limits.step1 (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (as : ℕ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (has : ∀ j, IsCaratheodory Ω (as j))
    (hsg : ∀ j, SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ (as j))
    (hs0 : ∀ j, ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), as j x 0 = 0)
    (σs : ℕ → SignedMeasure ↥(P.carrier Ω))
    (hσs : ∀ j, IsEnergyMeasure P Ω hΩb p (σs j))
    (M₀ : NNReal) (hM₀ : ⨆ j, (σs j).totalVariation Set.univ = (M₀ : ENNReal))
    (Ws : ℕ → SobolevSpace Ω p)
    (hWs : ∀ j, Ws j ∈ P.testSubmodule Ω p ∧
      SatisfiesEnergyEquation P Ω hΩb hΩL p (as j) (σs j) 0 (Ws j)) :
    ∀ j (k : ℝ) (hk : 0 < k),
      ∃ w : ↥(P.testSubmodule Ω p), IsTruncationOf k hk (Ws j) w ∧
        Integrable (fun x => ‖(w : SobolevSpace Ω p).grad x‖ ^ p)
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ν * (∫ x in (Ω : Set (Fin n → ℝ)), ‖(w : SobolevSpace Ω p).grad x‖ ^ p) ≤ k * M₀ ∧
        ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
          Integrable (fun x => dot (as j x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
              (fun i => fderiv ℝ φ x (Pi.single i 1)))
            (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          |∫ x in (Ω : Set (Fin n → ℝ)), dot (as j x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
              (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
            (M₀ : ℝ) * (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|) := by
  intro j k hk
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let U := Ws j
  let u : ↥(P.testSubmodule Ω p) := ⟨U, (hWs j).1⟩
  let σ := σs j
  let a := as j
  let A := fun x => a x (WithLp.ofLp (U.grad x))
  have hσM : σ.totalVariation.real Set.univ ≤ (M₀ : ℝ) := by
    refine ENNReal.toReal_mono ENNReal.coe_ne_top ?_
    rw [← hM₀]
    exact le_iSup (fun i => (σs i).totalVariation Set.univ) j
  obtain ⟨L, hpair, heq⟩ := (hWs j).2
  have hA (w : ↥(P.testSubmodule Ω p)) :
      Integrable (fun x => dot (A x) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) μ ∧
      (∫ x, dot (A x) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) ∂μ) = L w := by
    simpa [A, U, a, μ] using heq w
  have hcons := eq_a0.calculus Ω p hp hpn ν Λ hν hνΛ a (has j) (hsg j) (hs0 j)
  have hpos : ∀ᵐ x ∂μ, 0 ≤ dot (A x) (WithLp.ofLp (U.grad x)) := by
    filter_upwards [hcons.1] with x hx
    exact (mul_nonneg hν.le (Real.rpow_nonneg (len_nonneg _) _)).trans (hx _)
  obtain ⟨z, hz, -⟩ := exists_truncation k hk U
  have hz0 : z ∈ P.testSubmodule Ω p := by
    cases P with
    | dirichlet => exact truncW_mem_zero k hk u.property hz
    | neumann => exact Submodule.mem_top
  let w : ↥(P.testSubmodule Ω p) := ⟨z, hz0⟩
  refine ⟨w, hz, integrable_norm_rpow z.grad, ?_, ?_⟩
  · have hbnd : ∀ᵐ x ∂μ, |z.value x| ≤ k := hz.1.mono fun x hx =>
      hx ▸ abs_trunc_le_height k hk (U.value x)
    have hLw := bounded_energy_pairing hΩb hΩc hΩL hp hpn σ (hσs j) L hpair w hk.le hbnd
    have hEn : ν * (∫ x, ‖z.grad x‖ ^ p ∂μ) ≤ L w := by
      rw [← (hA w).2, ← integral_const_mul]
      refine integral_mono_ae ((integrable_norm_rpow z.grad).const_mul ν) (hA w).1 ?_
      filter_upwards [hz.2, hcons.1] with x hx hxA
      change ν * ‖z.grad x‖ ^ p ≤ dot (A x) (WithLp.ofLp (z.grad x))
      rw [hx]
      split_ifs with h
      · rw [norm_ofLp_eq_len]
        exact hxA _
      · simp [dot, Real.zero_rpow (by linarith : p ≠ 0)]
    exact hEn.trans ((le_abs_self _).trans (hLw.trans (mul_le_mul_of_nonneg_left hσM hk.le)))
  · intro φ hφ
    have hφs : ContDiff ℝ ∞ φ := by
      cases P
      · exact hφ.1
      · exact hφ
    obtain ⟨v, hφv, -, -⟩ := hpair φ hφ
    let Dφ := fun x i => fderiv ℝ φ x (Pi.single i 1)
    have hi : Integrable (fun x => dot (A x) (Dφ x)) μ :=
      (hA v).1.congr ((smooth_test_gradient hΩb hφs hφv).mono fun x hx =>
        congrArg (dot (A x)) hx)
    let C : ℝ := ⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|
    have hK := (Metric.isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure, hΩb.closure⟩ :
      IsCompact (closure (Ω : Set (Fin n → ℝ))))
    have hCu : BddAbove (Set.range fun x : ↥(Ω : Set (Fin n → ℝ)) => |φ x|) :=
      (hK.image hφs.continuous.abs).bddAbove.mono (by
        rintro _ ⟨x, rfl⟩
        exact Set.mem_image_of_mem _ (subset_closure x.property))
    have hφC (x : Fin n → ℝ) (hx : x ∈ (Ω : Set (Fin n → ℝ))) : |φ x| ≤ C :=
      le_ciSup hCu ⟨x, hx⟩
    obtain ⟨x₀, hx₀⟩ := hΩc.nonempty
    have hC : 0 ≤ C := (abs_nonneg _).trans (hφC x₀ hx₀)
    let ε := fun i : ℕ => k / ((i : ℝ) + 2)
    have hε (i : ℕ) : 0 < ε i := by dsimp [ε]; positivity
    have hκε (i : ℕ) : 0 < k - ε i := by
      apply sub_pos.2
      exact (div_lt_iff₀ (by positivity)).2 (by nlinarith)
    let χ := fun i => evenCutoff (k - ε i) (ε i) (hκε i) (hε i)
    let F := fun i x => χ i (U.value x) * dot (A x) (Dφ x)
    have hχb (i : ℕ) (s : ℝ) : 0 ≤ χ i s ∧ χ i s ≤ 1 := by
      obtain ⟨hp0, hp1⟩ := ramp_bounds (k - ε i) (ε i) (hε i) s
      obtain ⟨hm0, hm1⟩ := ramp_bounds (k - ε i) (ε i) (hε i) (-s)
      by_cases hs : 0 ≤ s
      · have hz := (ramp_spec (k - ε i) (ε i) (hε i)).1 (-s) (by linarith [hκε i])
        dsimp only [χ, evenCutoff]
        rw [hz]
        constructor <;> linarith
      · have hz := (ramp_spec (k - ε i) (ε i) (hε i)).1 s (by linarith [hκε i])
        dsimp only [χ, evenCutoff]
        rw [hz]
        constructor <;> linarith
    have hFm (i : ℕ) : AEStronglyMeasurable (F i) μ := by
      refine AEStronglyMeasurable.mul (?_ : AEStronglyMeasurable (fun x => χ i (U.value x)) μ)
        hi.aestronglyMeasurable
      have hR := (ramp_lipschitz (k - ε i) (ε i) (hε i)).continuous
      exact ((continuous_const.sub hR).sub (hR.comp continuous_neg)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable U.value)
    have hFd (i : ℕ) : ∀ᵐ x ∂μ, ‖F i x‖ ≤ |dot (A x) (Dφ x)| := by
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, show F i x = χ i (U.value x) * dot (A x) (Dφ x) from rfl, abs_mul,
        abs_of_nonneg (hχb i _).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχb i _).2
    let B := fun x => dot (a x (WithLp.ofLp (z.grad x))) (Dφ x)
    have hB : B =ᵐ[μ] (fun x => (if |U.value x| < k then 1 else 0) * dot (A x) (Dφ x)) := by
      filter_upwards [hz.2, hs0 j] with x hx hxA
      dsimp only [B, A]
      rw [hx]
      change a x 0 = 0 at hxA
      split_ifs <;> simp [hxA, dot]
    have hFa : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) atTop (𝓝 (B x)) := by
      filter_upwards [hB] with x hx
      rw [hx]
      apply tendsto_const_nhds.congr'
      by_cases hxk : |U.value x| < k
      · filter_upwards [(tendsto_truncationWidth k).eventually (gt_mem_nhds (sub_pos.2 hxk))]
          with i hiε
        have hχ := (evenCutoff_spec (k - ε i) (ε i) (hκε i) (hε i)).2.1
          (U.value x) (by change ε i < _ at hiε; linarith)
        simp [F, χ, hχ, hxk]
      · refine Eventually.of_forall fun i => ?_
        have hχ := (evenCutoff_spec (k - ε i) (ε i) (hκε i) (hε i)).2.2.1
          (U.value x) (by linarith [not_lt.1 hxk])
        simp [F, χ, hχ, hxk]
    have hBi : Integrable B μ := by
      rw [integrable_congr hB]
      refine hi.abs.mono' ?_ (ae_of_all _ fun x => ?_)
      · have hvabs := continuous_abs.comp_aestronglyMeasurable (Lp.aestronglyMeasurable U.value)
        have hm : NullMeasurableSet {x | |U.value x| < k} μ :=
          nullMeasurableSet_lt hvabs.aemeasurable aemeasurable_const
        exact (hi.aestronglyMeasurable.indicator₀ hm).congr (ae_of_all _ fun x => by
          by_cases hx : |U.value x| < k <;> simp [Set.indicator, hx])
      · by_cases hx : |U.value x| < k <;> simp [hx, Real.norm_eq_abs]

    refine ⟨hBi, ?_⟩
    have hI := tendsto_integral_of_dominated_convergence
      (fun x => |dot (A x) (Dφ x)|) hFm hi.abs hFd hFa
    have hφneg : P.IsSmoothTest Ω (-φ) := by
      cases P
      · exact ⟨hφs.neg, hφ.2.1.neg, by simpa using hφ.2.2⟩
      · exact hφs.neg
    have hFbd (i : ℕ) : |∫ x, F i x ∂μ| ≤ C * σ.totalVariation.real Set.univ := by
      rw [abs_le]
      have hup := tested_cutoff_upper P hΩb hΩc hΩL hp hpn u σ (hσs j) L hpair A hA hpos
        φ hφ hφs C hC hφC (k - ε i) (ε i) (hκε i) (hε i)
      have hlo := tested_cutoff_upper P hΩb hΩc hΩL hp hpn u σ (hσs j) L hpair A hA hpos
        (-φ) hφneg hφs.neg C hC (fun x hx => by simpa using hφC x hx)
        (k - ε i) (ε i) (hκε i) (hε i)
      have e : (∫ x, χ i (U.value x) * dot (A x) (fun j => fderiv ℝ (-φ) x (Pi.single j 1)) ∂μ) =
          -(∫ x, F i x ∂μ) := by
        rw [← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp [F, Dφ, fderiv_neg, dot, mul_neg, Finset.sum_neg_distrib]
      exact ⟨neg_le.1 (e ▸ hlo), hup⟩
    exact (le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hI)
      (Eventually.of_forall hFbd)).trans (by
        rw [mul_comm (M₀ : ℝ) C]
        exact mul_le_mul_of_nonneg_left hσM hC)

end PLaplace.Paper

end
