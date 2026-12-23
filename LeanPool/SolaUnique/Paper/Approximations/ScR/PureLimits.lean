/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Approximations.ScR.PureData
public import LeanPool.SolaUnique.Paper.Approximations.ScR.CorrectedEquations
public import LeanPool.SolaUnique.Paper.Excess.ZeroLimits
import LeanPool.SolaUnique.Paper.Excess.TEq
import LeanPool.SolaUnique.Paper.Prelim.Energylem.Dirichlet
import LeanPool.SolaUnique.Paper.Prelim.Energylem.Neumann
import LeanPool.SolaUnique.Paper.Prelim.Energylem.Stability
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Subsequence
import LeanPool.SolaUnique.Library.Sobolev.DomainEmbedding.MeanPoincare
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import LeanPool.SolaUnique.Library.Classical.DualSeparation.SmoothLoads
import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels.ProductIdentity

/-! # Sc R: Pure Limits -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff CompactlySupported

namespace PLaplace.Paper

private theorem centered_growth {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν L : ℝ) (hν : 0 < ν) (hνL : ν < L + 1)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν L b) :
    SatisfiesGrowth Ω p hp hpn ν (L + 1) hν hνL b ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), b x 0 = 0 := by
  constructor
  · filter_upwards [hb.2.2.2.2] with x hx z z₁ z₂
    refine ⟨(hx z z₁ z₂).1.trans ?_, (hx z z₁ z₂).2⟩
    have hz : 0 ≤ len z ^ (p - 1) := Real.rpow_nonneg (len_nonneg _) _
    have hL : 0 ≤ L := zero_le_one.trans hb.2.2.2.1
    nlinarith
  · filter_upwards [hb.2.2.2.2] with x hx
    have h := (hx 0 0 0).1
    rw [len_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero] at h
    have he : ‖WithLp.toLp 2 (b x 0)‖ = 0 := (norm_toLp_eq_len _).trans (le_antisymm h
        (len_nonneg _))
    exact congrArg WithLp.ofLp (norm_eq_zero.mp he)

private theorem energy_flux_integrable {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < n) (ν L : ℝ) (hν : 0 < ν) (hνL : ν < L)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (hb : IsCaratheodory Ω b)
    (hg : SatisfiesGrowth Ω p hp hpn ν L hν hνL b) (W Φ : SobolevSpace Ω p) :
    Integrable (fun x => dot (b x (WithLp.ofLp (W.grad x))) (WithLp.ofLp (Φ.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hh : (p / (p - 1)).HolderConjugate p :=
    (Real.HolderConjugate.conjExponent (by linarith : 1 < p)).symm
  have : ENNReal.HolderConjugate (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) :=
      hh.ennrealOfReal
  have hf := memLp_flux (by linarith : 1 < p) hb.1 hb.2 (memLp_const (1 : ℝ))
    (hg.mono fun _ hx z => (hx z 0 0).1) (Lp.memLp W.grad)
  have hi := memLp_one_iff_integrable.mp
    ((innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).memLp_of_bilin
      1 hf (Lp.memLp Φ.grad))
  exact hi.congr (ae_of_all _ fun x => by
    change inner ℝ (WithLp.toLp 2 (b x (WithLp.ofLp (W.grad x)))) (Φ.grad x) =
      dot (b x (WithLp.ofLp (W.grad x))) (WithLp.ofLp (Φ.grad x))
    rw [PiLp.inner_apply, dot]
    exact Finset.sum_congr rfl fun i _ => Real.inner_apply _ _)

private theorem add_smooth_pairing {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (lam : SignedMeasure ↥(P.carrier Ω)) (L F : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (hL : IsEnergyPairing P Ω hΩb hΩL p lam L)
    (f : (Fin n → ℝ) → ℝ) (hf : Problem.dirichlet.IsSmoothTest Ω f)
    (hF : ∀ φ : P.testSubmodule Ω p,
      F φ = ∫ x in (Ω : Set (Fin n → ℝ)), f x * (φ : SobolevSpace Ω p).value x) :
    IsEnergyPairing P Ω hΩb hΩL p
      (lam + (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
        (fun x => f x)) (L + F) := by
  intro φ hφ
  obtain ⟨w, hw, hlamI, hLw⟩ := hL φ hφ
  let X := ↥(P.carrier Ω)
  let μ := volume.comap (Subtype.val : X → (Fin n → ℝ))
  let d : X → ℝ := fun x => f x
  let g : X → ℝ := fun x => φ x
  have hC : MeasurableSet (P.carrier Ω) := by
    cases P
    · exact Ω.isOpen.measurableSet
    · exact isClosed_closure.measurableSet
  have hsub : P.carrier Ω ⊆ closure (Ω : Set (Fin n → ℝ)) := by
    cases P
    · exact subset_closure
    · exact le_rfl
  have hsub' : (Ω : Set (Fin n → ℝ)) ⊆ P.carrier Ω := by
    cases P
    · exact le_rfl
    · exact subset_closure
  have hi : Integrable d μ := (integrableOn_iff_comap_subtypeVal hC).1
    (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1).integrableOn
  have hφc : Continuous φ := by
    cases P
    · exact hφ.1.continuous
    · exact (show ContDiff ℝ ∞ φ from hφ).continuous
  obtain ⟨C, hCφ⟩ := hΩb.isCompact_closure.bddAbove_image hφc.norm.continuousOn
  have hg : Measurable g := hφc.measurable.comp measurable_subtype_coe
  have hgC (x : X) : ‖g x‖ ≤ C := hCφ ⟨x, hsub x.property, rfl⟩
  have hp := isFiniteMeasure_withDensity_ofReal hi.2
  have hm := isFiniteMeasure_withDensity_ofReal hi.neg.2
  have hp' : (μ.withDensity (fun x => ENNReal.ofReal (d x))).toSignedMeasure.Integrable g := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hgC)
  have hm' : (μ.withDensity (fun x => ENNReal.ofReal (-d x))).toSignedMeasure.Integrable g := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hgC)
  have hdi : (μ.withDensityᵥ d).Integrable g := by
    rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hi]
    exact hp'.sub_vectorMeasure hm'
  have hde : ∫ᵛ x, g x ∂<•(μ.withDensityᵥ d) = ∫ x, d x * g x ∂μ := by
    rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hi,
      VectorMeasure.integral_sub_vectorMeasure hp' hm', VectorMeasure.integral_toSignedMeasure,
      VectorMeasure.integral_toSignedMeasure,
      integral_withDensity_eq_integral_toReal_smul₀
          hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀
        (f := fun x => ENNReal.ofReal (-d x))
            hi.neg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hiPos := hi.pos_part.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hgC)
    have hiNeg : Integrable (fun x => max (-d x) 0 * g x) μ := hi.neg_part.mul_bdd
        hg.aestronglyMeasurable (ae_of_all _ hgC)
    simp only [ENNReal.toReal_ofReal', smul_eq_mul]
    rw [← integral_sub hiPos hiNeg]
    congr 1
    funext x
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have hfw : F w = ∫ x, d x * g x ∂μ := by
    rw [hF, integral_subtype_comap hC (fun x => f x * φ x)]
    have hzero (x : Fin n → ℝ) (hx : x ∉ (Ω : Set (Fin n → ℝ))) : f x * φ x = 0 := by
      have hfzero : f x = 0 := Function.notMem_support.mp fun hx' =>
        hx (hf.2.2 (subset_tsupport _ hx'))
      rw [hfzero, zero_mul]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hzero x (fun hxΩ => hx
        (hsub' hxΩ))),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    exact integral_congr_ae (hw.mono fun x hx => congrArg (f x * ·) hx)
  refine ⟨w, hw, hlamI.add_vectorMeasure hdi, ?_⟩
  rw [add_apply, VectorMeasure.integral_add_vectorMeasure hlamI hdi, hLw, hfw, hde]

private theorem solution_for_added_load {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (ν L : ℝ)
    (hν : 0 < ν) (hνL : ν < L) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : IsCaratheodory Ω b) (hg : SatisfiesGrowth Ω p hp hpn ν L hν hνL b)
    (σ : SignedMeasure ↥(P.carrier Ω))
    (F : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (hF : IsEnergyPairing P Ω hΩb hΩL p σ F)
    (hbal : P = .neumann → σ Set.univ = 0) :
    ∃ W : SobolevSpace Ω p, W ∈ P.testSubmodule Ω p ∧
      (∀ φ : P.testSubmodule Ω p,
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (b x (WithLp.ofLp (W.grad x)))
          (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) = F φ) ∧
      (P = .neumann → ∫ x in (Ω : Set (Fin n → ℝ)), W.value x = 0) := by
  cases P with
  | dirichlet =>
    obtain ⟨W, ⟨htr, heq⟩, _⟩ :=
      (energylem.dirichlet Ω p hΩb hΩc hΩL hp hpn ν L hν hνL b hb hg F 0).2
    exact ⟨W, (Submodule.Quotient.mk_eq_zero (zeroTraceSubspace Ω p)).mp htr, fun φ => (heq φ).2,
      fun h => Problem.noConfusion h⟩
  | neumann =>
    let one : ↥(Problem.neumann.testSubmodule Ω p) := ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩
    have h1 : ⇑(one : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun _ => (1 : ℝ) := by
      have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
        isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
      exact (memLp_const (1 : ℝ)).coeFn_toLp
    obtain ⟨t, ht, _, hFt⟩ := hF (fun _ => 1) (show ContDiff ℝ ∞ (fun _ : Fin n → ℝ => (1 : ℝ))
        from contDiff_const)
    have heq : t = one := Subtype.ext (DMOP.DL1_ext_of_value hΩb (ht.trans h1.symm))
    have hFone : F one = 0 := by
      have : IsFiniteMeasure σ.variation := by
        rw [← SignedMeasure.totalVariation_eq_variation]
        infer_instance
      rw [← heq, hFt, VectorMeasure.integral_const]
      change σ Set.univ * 1 = 0
      rw [mul_one]
      exact hbal rfl
    let toTop : SobolevSpace Ω p →L[ℝ] ↥(Problem.neumann.testSubmodule Ω p) :=
      { toFun := fun w => ⟨w, Submodule.mem_top⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := continuous_id.subtype_mk _ }
    obtain ⟨W, ⟨hmean, heqW⟩, _⟩ :=
      ((energylem.neumann Ω p hΩb hΩc hΩL hp hpn ν L hν hνL b hb hg (F.comp toTop)).1 hFone).1
    exact ⟨W, Submodule.mem_top, fun φ => heqW (φ : SobolevSpace Ω p), fun _ => hmean⟩

private theorem compare_solutions {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (ν : ℝ) (hν : 0 < ν) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (P : Problem) (L : ℝ) (hνL : ν < L)
        (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
        IsCaratheodory Ω b → SatisfiesGrowth Ω p hp hpn ν L hν hνL b →
        ∀ (F₁ F₂ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (W v : SobolevSpace Ω p),
          W ∈ P.testSubmodule Ω p → v ∈ P.testSubmodule Ω p →
          (P = .neumann → (∫ x in (Ω : Set (Fin n → ℝ)), W.value x) = 0 ∧
            (∫ x in (Ω : Set (Fin n → ℝ)), v.value x) = 0) →
          (∀ φ : P.testSubmodule Ω p,
            ∫ x in (Ω : Set (Fin n → ℝ)), dot (b x (WithLp.ofLp (W.grad x)))
              (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) = F₁ φ) →
          (∀ φ : P.testSubmodule Ω p,
            ∫ x in (Ω : Set (Fin n → ℝ)), dot (b x (WithLp.ofLp (v.grad x)))
              (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) = F₂ φ) →
          ‖W - v‖ ^ (p - 1) ≤ c * ‖F₁ - F₂‖ := by
  obtain ⟨c, hc, hcmp⟩ := energylem.stability Ω hΩb hΩc hΩL p hp hpn ν hν
  refine ⟨c, hc, ?_⟩
  intro P L hνL b hb hg F₁ F₂ W v hW hv hmean heW hev
  cases P with
  | dirichlet =>
    apply (hcmp L hνL b hb hg).1 F₁ F₂ W v heW hev
    exact ((Submodule.Quotient.mk_eq_zero (zeroTraceSubspace Ω p)).mpr hW).trans
        ((Submodule.Quotient.mk_eq_zero (zeroTraceSubspace Ω p)).mpr hv).symm
  | neumann =>
    exact (hcmp L hνL b hb hg).2 F₁ F₂ W v heW hev (hmean rfl).1 (hmean rfl).2

private theorem weak_norm_rpow_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (r : ℝ) (hr : 0 ≤ r) (z : ℕ → V) (d : V) (B : ℕ → ℝ) (B₀ : ℝ)
    (hweak : ∀ ℓ : StrongDual ℝ V, Tendsto (fun j => ℓ (z j)) atTop (𝓝 (ℓ d)))
    (hB : ∀ δ > 0, ∀ᶠ j in atTop, B j ≤ B₀ + δ)
    (hb : ∀ j, ‖z j‖ ^ r ≤ B j) : ‖d‖ ^ r ≤ B₀ := by
  obtain ⟨ℓ, hℓ, hℓd⟩ := exists_dual_vector'' ℝ d
  have hℓlim : Tendsto (fun i => ℓ (z i)) atTop (𝓝 ‖d‖) := by
    simpa only [hℓd, RCLike.ofReal_real_eq_id, id_eq] using hweak ℓ
  have ht := (Real.continuous_rpow_const hr).continuousAt.tendsto.comp hℓlim.abs
  rw [abs_of_nonneg (norm_nonneg d)] at ht
  refine le_of_forall_pos_le_add fun δ hδ => le_of_tendsto ht ((hB δ hδ).mono fun i hi => ?_)
  have hle : |ℓ (z i)| ≤ ‖z i‖ := by
    rw [← Real.norm_eq_abs]
    simpa only [one_mul] using ℓ.le_of_opNorm_le hℓ (z i)
  exact (Real.rpow_le_rpow (abs_nonneg _) hle hr).trans ((hb i).trans hi)

private theorem limit_of_bounded_differences {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p)
    (z : ℕ → ↥(P.testSubmodule Ω p)) (v : (Fin n → ℝ) → ℝ)
    (hv : Integrable v (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hval : Tendsto (fun j => eLpNorm (fun x => (z j : SobolevSpace Ω p).value x - v x) 1
      (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0))
    (B : ℕ → ℝ) (B₀ : ℝ) (hB : ∀ δ > 0, ∀ᶠ j in atTop, B j ≤ B₀ + δ)
    (hb : ∀ j, ‖z j‖ ^ (p - 1) ≤ B j) :
    ∃ d : ↥(P.testSubmodule Ω p),
      (d : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v ∧
      ‖d‖ ^ (p - 1) ≤ B₀ := by
  let V := ↥(P.testSubmodule Ω p)
  let iV : NormedAddCommGroup V := Submodule.normedAddCommGroup (P.testSubmodule Ω p)
  let iS : NormedSpace ℝ V := Submodule.normedSpace (P.testSubmodule Ω p)
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have : CompleteSpace V := by
    cases P
    · exact completeSpace_w1pZero Ω p
    · exact isClosed_univ.isComplete.completeSpace_coe
  have hR : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V) := by
    cases P
    · exact reflexive_w1pZero Ω p (by linarith)
    · exact reflexive_of_isClosed_submodule (reflexive_w1p Ω p (by linarith)) ⊤ (by simp)
  have hp₁ : 0 < p - 1 := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hB 1 zero_lt_one)
  have bnorm (j : ℕ) : ‖z (j + N)‖ ≤ (B₀ + 1) ^ (p - 1)⁻¹ := by
    have hbound := (hb (j + N)).trans (hN (j + N) (Nat.le_add_left N j))
    have he := Real.rpow_le_rpow (by positivity : 0 ≤ ‖z (j + N)‖ ^ (p - 1))
      hbound (inv_nonneg.mpr hp₁.le)
    rwa [← Real.rpow_mul (norm_nonneg (z (j + N))), mul_inv_cancel₀ hp₁.ne', Real.rpow_one] at he
  obtain ⟨d, τ, hτ, hweak⟩ := @exists_weakly_convergent_subseq V iV iS inferInstance hR (fun j
      => z (j + N))
    ⟨(B₀ + 1) ^ (p - 1)⁻¹, bnorm⟩
  have hindices : Tendsto (fun j => τ j + N) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right (τ j) N) hτ.tendsto_atTop
  have hpow := @weak_norm_rpow_le V iV iS (p - 1) hp₁.le
    (fun j => z (τ j + N)) d (fun j => B (τ j + N)) B₀ hweak
    (fun δ hδ => hindices.eventually (hB δ hδ)) (fun j => hb (τ j + N))
  refine ⟨d, ?_, hpow⟩
  have hdi := (Lp.memLp (d : SobolevSpace Ω p).value).integrable
    (ENNReal.one_le_ofReal.mpr (Fact.out : 1 ≤ p))
  have hdv := hdi.sub hv
  have hloc : LocallyIntegrableOn (fun x => (d : SobolevSpace Ω p).value x - v x)
      (Ω : Set (Fin n → ℝ)) volume := IntegrableOn.locallyIntegrableOn hdv
  have ha := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (fun f hf hfc hfs => ?_)
  · have hae : (fun x => (d : SobolevSpace Ω p).value x - v x) =ᵐ[μ] 0 := by
      rw [EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
      exact ha
    filter_upwards [hae] with x hx
    exact sub_eq_zero.mp hx
  · let htest : Problem.dirichlet.IsSmoothTest Ω f := ⟨hf, hfc, hfs⟩
    obtain ⟨F, hF⟩ := H3_exists_load (P.testSubmodule Ω p) htest
    obtain ⟨C, hC⟩ := hf.continuous.bounded_above_of_compact_support hfc
    have hz (j : ℕ) := (Lp.memLp (z (τ j + N) : SobolevSpace Ω p).value).integrable
      (ENNReal.one_le_ofReal.mpr (Fact.out : 1 ≤ p))
    have hs := DC3_tendsto_integral_mul hz hv
      ((hval.comp hindices).congr fun j =>
        congrArg (fun g => eLpNorm g 1 μ) (funext fun x => (Pi.sub_apply _ _ x).symm))
      hf.continuous.aestronglyMeasurable hC
    have hw := (hweak F).congr (fun j => (hF (z (τ j + N))).trans
      (integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)))
    have he := tendsto_nhds_unique hw hs
    have hfun (x : Fin n → ℝ) (hx : x ∉ (Ω : Set (Fin n → ℝ))) :
        f x • ((d : SobolevSpace Ω p).value x - v x) = 0 := by
      rw [Function.notMem_support.mp (fun h => hx (hfs (subset_tsupport _ h))), zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hfun]
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub (hdi.bdd_mul hf.continuous.aestronglyMeasurable (ae_of_all _ hC))
      (hv.bdd_mul hf.continuous.aestronglyMeasurable (ae_of_all _ hC)), ← hF d, he]
    exact sub_eq_zero.mpr (integral_congr_ae (ae_of_all _ fun x => mul_comm _ _))

/-- `eq:sc-R#pure-limits`. The fixed-load limit and its truncation
equations, including strict convergence of the measures after subtracting the density. -/
@[expose] def IsFixedLoadPureLimit {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (lam : SignedMeasure ↥(P.carrier Ω)) (f : (Fin n → ℝ) → ℝ)
    (W : ℕ → SobolevSpace Ω p) : Prop :=
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let density := (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ (fun x
      => f x)
  ∃ τ : ℕ → ℕ, StrictMono τ ∧
    ∃ (w : (Fin n → ℝ) → ℝ) (Dw : (Fin n → ℝ) → (Fin n → ℝ)),
      (∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
        MemSobolev Ω s hs w Dw ∧
        Tendsto (fun j => eLpNorm (fun x => (W (τ j)).value x - w x) (ENNReal.ofReal s) μ)
          atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fun x => WithLp.ofLp ((W (τ j)).grad x) - Dw x)
          (ENNReal.ofReal s) μ) atTop (𝓝 0)) ∧
      ∃ m : ℝ → SignedMeasure ↥(P.carrier Ω),
        (∀ (k : ℝ) (hk : 0 < k),
          IsEnergyMeasure P Ω hΩb p (m k) ∧
          (P = .neumann → m k Set.univ = 0) ∧
          (∃ T : SobolevSpace Ω p, T.value =ᵐ[μ] fun x => trunc k hk (w x)) ∧
          ∀ T : SobolevSpace Ω p, (T.value =ᵐ[μ] fun x => trunc k hk (w x)) →
            T ∈ P.testSubmodule Ω p ∧ SatisfiesEnergyEquation P Ω hΩb hΩL p b (m k) 0 T) ∧
        ∀ ks : ℕ → ℝ, (∀ j, 0 < ks j) → Tendsto ks atTop atTop →
          IsStrictlyConvergent P Ω hΩb (fun j => m (ks j) - density) lam

private theorem same_load_cancels {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L F G : V →L[ℝ] ℝ) : (L + F) - (L + G) = F - G :=
  add_sub_add_left_eq_sub _ _ _

private theorem solve_fixed_loads {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (ν : ℝ) (hν : 0 < ν) :
    ∃ c : ℝ, 0 < c ∧
    ∀ (P : Problem) (Λ : ℝ) (hνΛ : ν < Λ)
      (bs : ℕ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
      (∀ j, IsCaratheodory Ω (bs j)) → (∀ j, SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ (bs j)) →
    ∀ (lams : ℕ → SignedMeasure ↥(P.carrier Ω)) (v : ℕ → SobolevSpace Ω p)
      (ℒs : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ),
      (∀ j, v j ∈ P.testSubmodule Ω p ∧
        SatisfiesEnergyEquation P Ω hΩb hΩL p (bs j) (lams j) (ℒs j) (v j)) →
      (P = .neumann → ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (v j).value x = 0) →
    ∀ (fs : ℕ → (Fin n → ℝ) → ℝ) (Fs : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ),
      (∀ j, Problem.dirichlet.IsSmoothTest Ω (fs j)) →
      (∀ j (φ : P.testSubmodule Ω p),
        Fs j φ = ∫ x in (Ω : Set (Fin n → ℝ)), fs j x * (φ : SobolevSpace Ω p).value x) →
      let σs := fun j => lams j + (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n →
          ℝ))).withDensityᵥ
        (fun x => fs j x)
      (P = .neumann → ∀ j, σs j Set.univ = 0) →
      ∃ W : ℕ → SobolevSpace Ω p,
        (∀ j, W j ∈ P.testSubmodule Ω p ∧
          SatisfiesEnergyEquation P Ω hΩb hΩL p (bs j) (σs j) 0 (W j)) ∧
        (P = .neumann → ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (W j).value x = 0) ∧
        ∀ j, ‖W j - v j‖ ^ (p - 1) ≤ c * ‖Fs j - ℒs j‖ := by
  obtain ⟨c, hc, hcmp⟩ := compare_solutions Ω hΩb hΩc hΩL p hp hpn ν hν
  refine ⟨c, hc, ?_⟩
  intro P Λ hνΛ bs hbs hgs lams v ℒs hv hvmean fs Fs hfs hFs σs hσbal
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have hw (j : ℕ) : ∃ W : SobolevSpace Ω p,
      W ∈ P.testSubmodule Ω p ∧
      SatisfiesEnergyEquation P Ω hΩb hΩL p (bs j) (σs j) 0 W ∧
      (P = .neumann → ∫ x, W.value x ∂μ = 0) ∧
      ‖W - v j‖ ^ (p - 1) ≤ c * ‖Fs j - ℒs j‖ := by
    obtain ⟨L, hL, hvEq⟩ := (hv j).2
    have hsum := add_smooth_pairing P Ω hΩb hΩL p (lams j) L (Fs j) hL (fs j) (hfs j) (hFs j)
    obtain ⟨W, hWV, hWeq, hWmean⟩ := solution_for_added_load P Ω hΩb hΩc hΩL p hp hpn
      ν Λ hν hνΛ (bs j) (hbs j) (hgs j) (σs j) (L + Fs j) hsum (fun h => hσbal h j)
    refine ⟨W, hWV, ⟨L + Fs j, hsum, fun φ => ⟨energy_flux_integrable Ω hΩb p hp hpn
      ν Λ hν hνΛ (bs j) (hbs j) (hgs j) W φ, ?_⟩⟩, hWmean, ?_⟩
    · simpa only [zero_apply, add_zero] using hWeq φ
    · have hcmpj := hcmp P Λ hνΛ (bs j) (hbs j) (hgs j)
        (L + Fs j) (L + ℒs j) W (v j) hWV (hv j).1
        (fun h => ⟨hWmean h, hvmean h j⟩) hWeq (fun φ => (hvEq φ).2)
      have hcancel := @same_load_cancels ↥(P.testSubmodule Ω p)
        (Submodule.normedAddCommGroup (P.testSubmodule Ω p)) (Submodule.normedSpace
            (P.testSubmodule Ω p))
        L (Fs j) (ℒs j)
      rwa [hcancel] at hcmpj
  choose W hWV hWeq hWmean hWclose using hw
  exact ⟨W, fun j => ⟨hWV j, hWeq j⟩, fun h j => hWmean j h, hWclose⟩

private theorem extract_fixed_limit {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (bs : ℕ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hbs : ∀ j, IsCaratheodory Ω (bs j)) (hgs : ∀ j, SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ (bs j))
    (hb0s : ∀ j, ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), bs j x 0 = 0)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : IsCaratheodory Ω b) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ b)
    (hb0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), b x 0 = 0)
    (hpoint : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      ∀ (zs : ℕ → Fin n → ℝ) (z : Fin n → ℝ), Tendsto zs atTop (𝓝 z) →
        Tendsto (fun j => bs j x (zs j)) atTop (𝓝 (b x z)))
    (lam : SignedMeasure ↥(P.carrier Ω)) (f : (Fin n → ℝ) → ℝ)
    (hf : Problem.dirichlet.IsSmoothTest Ω f)
    (σs : ℕ → SignedMeasure ↥(P.carrier Ω))
    (hσe : ∀ j, IsEnergyMeasure P Ω hΩb p (σs j))
    (hσtv : (⨆ j, (σs j).totalVariation Set.univ) < ⊤) :
    let fdx (d : (Fin n → ℝ) → ℝ) : SignedMeasure ↥(P.carrier Ω) :=
      (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ (fun x => d x)
    let σ := lam + fdx f
    CarrierMeasureConverges P Ω σs σ →
    (P = .neumann → ∀ j, σs j Set.univ = 0) →
    ∀ W : ℕ → SobolevSpace Ω p,
      (∀ j, W j ∈ P.testSubmodule Ω p ∧
        SatisfiesEnergyEquation P Ω hΩb hΩL p (bs j) (σs j) 0 (W j)) →
      (P = .neumann → ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (W j).value x = 0) →
      IsFixedLoadPureLimit P Ω hΩb hΩL p hp hpn b lam f W := by
  intro fdx σ hσconv hσbal W hWeq hWmean
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have hM : (⨆ j, (σs j).totalVariation Set.univ) ≠ ⊤ := hσtv.ne
  let M₀ := (⨆ j, (σs j).totalVariation Set.univ).toNNReal
  have hM₀ : ⨆ j, (σs j).totalVariation Set.univ = (M₀ : ENNReal) :=
    (ENNReal.coe_toNNReal hM).symm
  have hμbal : match P, σs with | .dirichlet, _ => True | .neumann, σs => ∀ j, σs j Set.univ = 0
      := by
    cases P
    · trivial
    · exact hσbal rfl
  have hμmean : match P with | .dirichlet => True | .neumann => ∀ j, ∫ x, (W j).value x ∂μ = 0 := by
    cases P
    · trivial
    · exact fun j => hWmean rfl j
  obtain ⟨τ, hτ, w, Dw, hwin, ⟨hT, hbound, _⟩, hzl3⟩ :=
    lem_zero_limits P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ bs hbs hgs hb0s
      b hb hg hb0 hpoint σ σs hσe M₀ hM₀ (by cases P <;> exact hσconv)
      (by cases P <;> exact hμbal) W
      hWeq (by cases P <;> exact hμmean)
  obtain ⟨⟨m, hm⟩, hmprop, _⟩ := eq_T_eq P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ
    b hb hg hb0 w hT.1 M₀ hbound
  refine ⟨τ, hτ, w, Dw, hwin.1, m, ?_, ?_⟩
  · intro k hk
    obtain ⟨_, hmE, hmEq, hmass, _, _⟩ := hmprop m hm k hk
    obtain ⟨T, hTval, _⟩ := hbound k hk
    exact ⟨hmE, hmass, ⟨T, hTval⟩, hmEq⟩
  · have hfi : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (hf.1.continuous.integrable_of_hasCompactSupport (μ := volume) hf.2.1).restrict
    intro ks hks hksTop
    have h := (hzl3 m (fun k hk T hTval φ hφ => (hm k hk φ hφ).2 T hTval)).2.1
      f hfi ks hks hksTop
    simpa only [σ, fdx, add_sub_cancel_right] using h

private theorem compare_each_limit {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p)
    (W v : ℕ → SobolevSpace Ω p) (v₀ : (Fin n → ℝ) → ℝ)
    (hWV : ∀ j, W j ∈ P.testSubmodule Ω p) (hv : ∀ j, v j ∈ P.testSubmodule Ω p)
    (hv₀ : Integrable v₀ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hvconv : Tendsto (fun j => eLpNorm (fun x => (v j).value x - v₀ x) 1
      (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0))
    (B : ℕ → ℝ) (B₀ : ℝ) (hε : ∀ δ > 0, ∀ᶠ j in atTop, B j ≤ B₀ + δ)
    (hWclose : ∀ j, ‖W j - v j‖ ^ (p - 1) ≤ B j) :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    ∀ τ : ℕ → ℕ, StrictMono τ → ∀ w : (Fin n → ℝ) → ℝ, Integrable w μ →
      Tendsto (fun j => eLpNorm (fun x => (W (τ j)).value x - w x) 1 μ) atTop (𝓝 0) →
      ∃ d : ↥(P.testSubmodule Ω p), (d : SobolevSpace Ω p).value =ᵐ[μ] (fun x => w x - v₀ x) ∧
        ‖d‖ ^ (p - 1) ≤ B₀ := by
  intro μ τ hτ w hw hwconv
  let z : ℕ → ↥(P.testSubmodule Ω p) := fun j =>
    ⟨W (τ j) - v (τ j), (P.testSubmodule Ω p).sub_mem (hWV _) (hv _)⟩
  have hzlim : Tendsto (fun j => eLpNorm (fun x => (z j : SobolevSpace Ω p).value x - (w x - v₀
      x)) 1 μ)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hwconv.add (hvconv.comp hτ.tendsto_atTop))
      (fun _ => zero_le) fun j => ?_
    calc
      _ = eLpNorm ((fun x => (W (τ j)).value x - w x) -
          (fun x => (v (τ j)).value x - v₀ x)) 1 μ := by
        apply eLpNorm_congr_ae
        have hg : (z j : SobolevSpace Ω p).value = (W (τ j)).value - (v (τ j)).value := rfl
        filter_upwards [Lp.coeFn_sub (W (τ j)).value (v (τ j)).value] with x hx
        simp only [hg, hx, Pi.sub_apply]
        abel
      _ ≤ _ := by simpa only [Function.comp_apply, sub_eq_add_neg, eLpNorm_neg] using
        (eLpNorm_add_le (f := fun x => (W (τ j)).value x - w x)
          (g := -(fun x => (v (τ j)).value x - v₀ x)) (μ := μ) le_rfl)
  exact limit_of_bounded_differences P Ω hΩb p hp z _ (hw.sub hv₀) hzlim _ _
    (fun δ hδ => hτ.tendsto_atTop.eventually (hε δ hδ)) (fun j => hWclose (τ j))

/-- `eq:sc-R#pure-limits`. With the density index fixed, take a pure
energy limit and recover strictly convergent height measures after subtracting that density.
The comparison with the trace-removed cluster point holds for every subsequential limit. -/
theorem eq_sc_R.pure_limits {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (ν₁ : ℝ) (hν₁ : 0 < ν₁) :
    ∃ c : ℝ, 0 < c ∧
    ∀ (P : Problem) (Λ₁ : ℝ)
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
      (bs : ℕ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
      SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ b →
      (∀ j, SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ (bs j)) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
        ∀ (zs : ℕ → Fin n → ℝ) (z : Fin n → ℝ), Tendsto zs atTop (𝓝 z) →
          Tendsto (fun j => bs j x (zs j)) atTop (𝓝 (b x z))) →
    ∀ (lam : SignedMeasure ↥(P.carrier Ω)) (lams : ℕ → SignedMeasure ↥(P.carrier Ω)),
      (∀ j, IsEnergyMeasure P Ω hΩb p (lams j)) →
      (⨆ j, (lams j).totalVariation Set.univ) < ⊤ →
      CarrierMeasureConverges P Ω lams lam →
    ∀ (v : ℕ → SobolevSpace Ω p) (v₀ : (Fin n → ℝ) → ℝ)
      (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (ℒs : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ),
      (∀ j, v j ∈ P.testSubmodule Ω p ∧
        SatisfiesEnergyEquation P Ω hΩb hΩL p (bs j) (lams j) (ℒs j) (v j)) →
      (P = .neumann → ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (v j).value x = 0) →
      let μ := volume.restrict (Ω : Set (Fin n → ℝ))
      Integrable v₀ μ →
      Tendsto (fun j => eLpNorm (fun x => (v j).value x - v₀ x) 1 μ) atTop (𝓝 0) →
    ∀ (f : (Fin n → ℝ) → ℝ) (fs : ℕ → (Fin n → ℝ) → ℝ)
      (F : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (Fs : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ),
      Problem.dirichlet.IsSmoothTest Ω f →
      (∀ j, Problem.dirichlet.IsSmoothTest Ω (fs j)) →
      (∀ φ : P.testSubmodule Ω p, F φ = ∫ x, f x * (φ : SobolevSpace Ω p).value x ∂μ) →
      (∀ j (φ : P.testSubmodule Ω p), Fs j φ = ∫ x, fs j x * (φ : SobolevSpace Ω p).value x ∂μ) →
      TendstoUniformly fs f atTop →
      (P = .neumann → ∀ j, ∫ x, fs j x ∂μ = -lams j Set.univ) →
      (∀ δ > 0, ∀ᶠ j in atTop, ‖Fs j - ℒs j‖ ≤ ‖F - ℒ‖ + δ) →
      let fdx (d : (Fin n → ℝ) → ℝ) :=
        (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ (fun x => d x)
      ∃ W : ℕ → SobolevSpace Ω p,
        (∀ j, W j ∈ P.testSubmodule Ω p ∧
          SatisfiesEnergyEquation P Ω hΩb hΩL p (bs j) (lams j + fdx (fs j)) 0 (W j)) ∧
        (P = .neumann → ∀ j, ∫ x, (W j).value x ∂μ = 0) ∧
        (∀ j, ‖W j - v j‖ ^ (p - 1) ≤ c * ‖Fs j - ℒs j‖) ∧
        IsFixedLoadPureLimit P Ω hΩb hΩL p hp hpn b lam f W ∧
        ∀ τ : ℕ → ℕ, StrictMono τ → ∀ w : (Fin n → ℝ) → ℝ, Integrable w μ →
          Tendsto (fun j => eLpNorm (fun x => (W (τ j)).value x - w x) 1 μ) atTop (𝓝 0) →
          ∃ d : ↥(P.testSubmodule Ω p), (d : SobolevSpace Ω p).value =ᵐ[μ] (fun x => w x - v₀ x) ∧
            ‖d‖ ^ (p - 1) ≤ c * ‖F - ℒ‖ := by
  let solvability := solve_fixed_loads Ω hΩb hΩc hΩL p hp hpn ν₁ hν₁
  let c := Classical.choose solvability
  have hc := (Classical.choose_spec solvability).1
  have hsolve := (Classical.choose_spec solvability).2
  refine ⟨c, hc, ?_⟩
  intro P Λ₁ b bs hb hbs hpoint lam lams hlamE hlamTV hlamConv v v₀ ℒ ℒs hv hvmean
    μ hv₀ hvconv f fs F Fs hf hfs _ hFs hft hbal hε
  let σs := fun j => lams j +
    (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ (fun x => fs j x)
  have hσ := eq_sc_R.pure_data P Ω hΩb p lam lams hlamE hlamTV hlamConv f fs hf hfs hft hbal
  have hνΛ : ν₁ < Λ₁ + 1 := by linarith [hb.2.2.1, hb.2.2.2.1]
  have hg := centered_growth Ω p hp hpn ν₁ Λ₁ hν₁ hνΛ b hb
  have hgs (j : ℕ) := centered_growth Ω p hp hpn ν₁ Λ₁ hν₁ hνΛ (bs j) (hbs j)
  have hmzero : P = .neumann → ∀ j, (σs j) Set.univ = 0 := fun h => (hσ.2.2.2 h).1
  let solved := hsolve P (Λ₁ + 1) hνΛ bs
    (fun j => (hbs j).1) (fun j => (hgs j).1) lams v ℒs hv hvmean fs Fs hfs hFs hmzero
  let W := Classical.choose solved
  have hW := (Classical.choose_spec solved).1
  have hWmean := (Classical.choose_spec solved).2.1
  have hclose := (Classical.choose_spec solved).2.2
  have hlim := extract_fixed_limit P Ω hΩb hΩc hΩL p hp hpn ν₁ (Λ₁ + 1) hν₁ hνΛ bs
    (fun j => (hbs j).1) (fun j => (hgs j).1) (fun j => (hgs j).2) b hb.1 hg.1 hg.2 hpoint
    lam f hf σs hσ.1 hσ.2.1 hσ.2.2.1 hmzero W hW hWmean
  have hεc (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ j in atTop, c * ‖Fs j - ℒs j‖ ≤ c * ‖F - ℒ‖ + δ := by
    filter_upwards [hε (δ / c) (div_pos hδ hc)] with j hj
    calc
      _ ≤ c * (‖F - ℒ‖ + δ / c) := mul_le_mul_of_nonneg_left hj hc.le
      _ = _ := by rw [mul_add, mul_comm c (δ / c), div_mul_cancel₀ _ hc.ne']
  have hcloseEach := compare_each_limit P Ω hΩb p hp W v v₀ (fun j => (hW j).1) (fun j => (hv j).1)
    hv₀ hvconv (fun j => c * ‖Fs j - ℒs j‖) (c * ‖F - ℒ‖) hεc hclose
  exact ⟨W, hW, hWmean, hclose, hlim, hcloseEach⟩

end PLaplace.Paper

end
