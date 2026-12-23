/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Existence.Neumann.Step1
public import LeanPool.SolaUnique.Paper.Loads.Loads
public import LeanPool.SolaUnique.Paper.Loads.SliceMeasure
import LeanPool.SolaUnique.Paper.Loads.Slices.Energy
import LeanPool.SolaUnique.Paper.Prelim.Energylem
import LeanPool.SolaUnique.Paper.Prelim.EnergylemMeasure
import LeanPool.SolaUnique.Paper.Prelim.Qc.ClosureRepresentative
import LeanPool.SolaUnique.Paper.Prelim.Qc.Identities
import LeanPool.SolaUnique.Paper.Prelim.Strict.LowerSemicontinuity
import LeanPool.SolaUnique.Frozen.WellDefined.ExistsUniqueCapacitaryDecomposition
import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.QE
import LeanPool.SolaUnique.Library.Classical.DualSeparation.SmoothLoads
import LeanPool.SolaUnique.Library.Classical.SmoothMeasureApprox.Bounded
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.WeakGradient
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Topology.Order.LiminfLimsup

/-! # Neumann: Load Transfer -/

public section

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace PLaplace.Paper

private theorem slice_mass_on_closure {n : ℕ} [NeZero n]
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (T : Set ℝ)
    {γ : SignedMeasure ↥(Problem.neumann.carrier Ω)}
    (hγ : γ ∈ Submodule.span ℝ {m : SignedMeasure ↥(Problem.neumann.carrier Ω) | ∃ t ∈ T,
      ∃ (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
        (hfΩ : tsupport f ⊆ (Ω : Set (Fin n → ℝ))), m = sliceMeasure .neumann Ω t f hf hfc hfΩ}) :
    γ Set.univ = γ {x | (x : Fin n → ℝ) ∈ (Ω : Set (Fin n → ℝ))} := by
  let I : Set ↥(Problem.neumann.carrier Ω) := Subtype.val ⁻¹' (Ω : Set (Fin n → ℝ))
  have hI : MeasurableSet I := measurable_subtype_coe Ω.isOpen.measurableSet
  have hzero : γ Iᶜ = 0 := by
    induction hγ using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨t, _, f, hf, hfc, hfΩ, rfl⟩ := hm
      let ν := ((Measure.hausdorffMeasure ((n : ℝ) - 1) : Measure (Fin n → ℝ)).restrict
        ((Ω : Set (Fin n → ℝ)) ∩ {x | x 0 = t})).comap
          (Subtype.val : ↥(Problem.neumann.carrier Ω) → Fin n → ℝ)
      have hν : ν Iᶜ = 0 := by
        have hC : MeasurableSet (Problem.neumann.carrier Ω) := isClosed_closure.measurableSet
        let e := MeasurableEmbedding.subtype_coe hC
        dsimp only [ν]
        rw [e.comap_apply, Measure.restrict_apply (e.measurableSet_image.mpr hI.compl)]
        have hd : Subtype.val '' Iᶜ ∩ ((Ω : Set (Fin n → ℝ)) ∩ {x | x 0 = t}) = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.2
          rintro _ ⟨⟨x, hx, rfl⟩, hxΩ, _⟩
          exact hx hxΩ
        rw [hd, measure_empty]
      exact (ν.withDensityᵥ_absolutelyContinuous (fun x => f x))
        (by rwa [Measure.toENNRealVectorMeasure_apply_measurable hI.compl])
    | zero => exact zero_apply _
    | add m₁ m₂ _ _ hm₁ hm₂ => rw [add_apply, hm₁, hm₂, add_zero]
    | smul a m _ hm => rw [smul_apply, hm, smul_zero]
  change γ univ = γ I
  calc
    γ univ = (γ.restrict I + γ.restrict Iᶜ) univ :=
      congrArg (fun m : SignedMeasure ↥(Problem.neumann.carrier Ω) => m univ)
        (VectorMeasure.restrict_add_restrict_compl (v := γ) hI).symm
    _ = γ I := by rw [add_apply, VectorMeasure.restrict_apply_univ,
      VectorMeasure.restrict_apply_univ, hzero, add_zero]

private theorem variation_add_of_singular {X : Type*} [MeasurableSpace X]
    (μ γ : SignedMeasure X) (h : γ.totalVariation ⟂ₘ μ.totalVariation) :
    (μ + γ).totalVariation univ = μ.totalVariation univ + γ.totalVariation univ := by
  obtain ⟨S, hS, hγS, hμSc⟩ := h
  have restrict_zero (m : SignedMeasure X) {E : Set X} (hE : MeasurableSet E)
      (hm : m.totalVariation E = 0) : m.restrict E = 0 := by
    refine VectorMeasure.ext fun A hA => ?_
    rw [VectorMeasure.restrict_apply _ hE hA, zero_apply]
    exact m.null_of_totalVariation_zero (measure_mono_null inter_subset_right hm)
  have hγr := restrict_zero γ hS hγS
  have hμr := restrict_zero μ hS.compl hμSc
  have h₁ : (μ + γ).restrict S = μ := by
    rw [VectorMeasure.restrict_add, hγr, add_zero]
    simpa only [hμr, add_zero] using VectorMeasure.restrict_add_restrict_compl (v := μ) hS
  have h₂ : (μ + γ).restrict Sᶜ = γ := by
    rw [VectorMeasure.restrict_add, hμr, zero_add]
    simpa only [hγr, zero_add] using VectorMeasure.restrict_add_restrict_compl (v := γ) hS
  rw [← congrArg (fun m : SignedMeasure X => m.totalVariation univ) h₁,
    ← congrArg (fun m : SignedMeasure X => m.totalVariation univ) h₂]
  simp only [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_restrict hS,
    VectorMeasure.variation_restrict hS.compl, Measure.restrict_apply_univ]
  exact (measure_add_measure_compl hS).symm

private theorem continuous_signed_integrable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    (μ : SignedMeasure X) {f : X → ℝ} (hf : Continuous f) : μ.Integrable f := by
  have : IsFiniteMeasure μ.variation := by rw [← μ.totalVariation_eq_variation]; infer_instance
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integral_smooth_density {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    (m : Measure X) [IsFiniteMeasure m] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ᵛ x, g x ∂<•(m.withDensityᵥ f)) = ∫ x, f x * g x ∂m := by
  have hfi := hf.integrable_of_hasCompactSupport (μ := m) (HasCompactSupport.of_compactSpace _)
  let mPos := m.withDensity (fun x => ENNReal.ofReal (f x))
  let mNeg := m.withDensity (fun x => ENNReal.ofReal (-f x))
  let : IsFiniteMeasure mPos := isFiniteMeasure_withDensity_ofReal hfi.2
  let : IsFiniteMeasure mNeg := isFiniteMeasure_withDensity_ofReal hfi.neg.2
  have hsplit : m.withDensityᵥ f = mPos.toSignedMeasure - mNeg.toSignedMeasure :=
    withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hfi
  have hPos : Integrable (fun x => (ENNReal.ofReal (f x)).toReal * g x) m := by
    rw [show (fun x => (ENNReal.ofReal (f x)).toReal * g x) =
        fun x => max (f x) 0 * g x by simp only [ENNReal.toReal_ofReal']]
    exact ((hf.max continuous_const).mul hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hNeg : Integrable (fun x => (ENNReal.ofReal (-f x)).toReal * g x) m := by
    rw [show (fun x => (ENNReal.ofReal (-f x)).toReal * g x) =
        fun x => max (-f x) 0 * g x by simp only [ENNReal.toReal_ofReal']]
    exact ((hf.neg.max continuous_const).mul hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hsplit, VectorMeasure.integral_sub_vectorMeasure
    (continuous_signed_integrable mPos.toSignedMeasure hg)
    (continuous_signed_integrable mNeg.toSignedMeasure hg), VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure]
  change (∫ x, g x ∂m.withDensity (fun x => ENNReal.ofReal (f x))) -
      (∫ x, g x ∂m.withDensity (fun x => ENNReal.ofReal (-f x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hf.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul
      (f := fun x => ENNReal.ofReal (-f x)) hf.neg.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul]
  rw [← integral_sub hPos hNeg]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  rw [← sub_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  congr 1
  by_cases hx : 0 ≤ f x
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · rw [max_eq_right (le_of_not_ge hx), max_eq_left (neg_nonneg.mpr (le_of_not_ge hx)),
      zero_sub, neg_neg]

private theorem pairing_mass {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    {γ : SignedMeasure ↥(Problem.neumann.carrier Ω)}
    {L : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ}
    (hγ : IsEnergyPairing .neumann Ω hΩb hΩL p γ L) :
    L ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩ = γ univ := by
  have hconst : Problem.neumann.IsSmoothTest Ω (fun _ => (1 : ℝ)) := by
    change ContDiff ℝ ∞ (fun _ : Fin n → ℝ => (1 : ℝ))
    exact contDiff_const
  obtain ⟨w, hw, _, hL⟩ := hγ _ hconst
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hOne : (oneSobolev Ω hΩb p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun _ => (1 : ℝ)) := (memLp_const (1 : ℝ)).coeFn_toLp
  have heq : w = ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩ :=
    Subtype.ext (Y1_eq_of_value_eq (Lp.ext (hw.trans hOne.symm)))
  have : IsFiniteMeasure γ.variation := by rw [← γ.totalVariation_eq_variation]; infer_instance
  rw [heq, VectorMeasure.integral_const] at hL
  simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
    mul_one] using hL

private theorem energy_of_pairing {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)]
    {μ : SignedMeasure ↥(Problem.neumann.carrier Ω)}
    {L : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ}
    (hL : IsEnergyPairing .neumann Ω hΩb hΩL p μ L) :
    IsEnergyMeasure .neumann Ω hΩb p μ := by
  refine ⟨‖L‖, fun φ hφ => ?_⟩
  obtain ⟨w, hw, hi, he⟩ := hL φ hφ
  refine ⟨w, hw, hi, ?_⟩
  rw [← he, ← Real.norm_eq_abs]
  let V := Problem.neumann.testSubmodule Ω p
  exact @ContinuousLinearMap.le_opNorm ℝ ℝ ↥V ℝ _ _ _ _
    (Submodule.normedSpace V) _ (RingHom.id ℝ) _ L w

private theorem add_pairing {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)]
    {μ γ : SignedMeasure ↥(Problem.neumann.carrier Ω)}
    {D L : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ}
    (hD : IsEnergyPairing .neumann Ω hΩb hΩL p μ D)
    (hL : IsEnergyPairing .neumann Ω hΩb hΩL p γ L) :
    IsEnergyPairing .neumann Ω hΩb hΩL p (μ + γ) (D + L) := by
  intro ψ hψ
  obtain ⟨w, hw, hwi, hwe⟩ := hD ψ hψ
  obtain ⟨v, hv, hvi, hve⟩ := hL ψ hψ
  have hvw : v = w := Subtype.ext (Y1_eq_of_value_eq (Lp.ext (hv.trans hw.symm)))
  refine ⟨w, hw, hwi.add_vectorMeasure hvi, ?_⟩
  rw [VectorMeasure.integral_add_vectorMeasure hwi hvi, ← hwe, ← hve, hvw,
    _root_.add_apply]

private theorem smooth_pairing {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (hs : ∀ ψ, Problem.neumann.IsSmoothTest Ω ψ →
      ∃ w : ↥(Problem.neumann.testSubmodule Ω p),
        (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] ψ)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfΩ : tsupport f ⊆ (Ω : Set (Fin n → ℝ))) :
    let m := volume.comap (Subtype.val : ↥(Problem.neumann.carrier Ω) → Fin n → ℝ)
    let μ : SignedMeasure ↥(Problem.neumann.carrier Ω) := m.withDensityᵥ (fun x => f x)
    (∃ D : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ,
      IsEnergyPairing .neumann Ω hΩb hΩL p μ D) ∧
    μ univ = ∫ x in (Ω : Set (Fin n → ℝ)), f x := by
  intro m μ
  have hC : MeasurableSet (Problem.neumann.carrier Ω) := isClosed_closure.measurableSet
  let : CompactSpace ↥(Problem.neumann.carrier Ω) := isCompact_iff_compactSpace.1
      hΩb.isCompact_closure
  have : IsFiniteMeasure m := by
    constructor
    rw [(MeasurableEmbedding.subtype_coe hC).comap_apply, Subtype.coe_image_univ]
    exact hΩb.closure.measure_lt_top
  obtain ⟨D, hD⟩ := H3_exists_load (Problem.neumann.testSubmodule Ω p)
    (show Problem.dirichlet.IsSmoothTest Ω f from ⟨hf, hfc, hfΩ⟩)
  have hInt (ψ : (Fin n → ℝ) → ℝ) :
      (∫ x : ↥(Problem.neumann.carrier Ω), f x * ψ x ∂m) =
        ∫ x in (Ω : Set (Fin n → ℝ)), f x * ψ x := by
    rw [integral_subtype_comap hC (fun x => f x * ψ x)]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hC subset_closure ?_
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hx.2 (hfΩ hm)), zero_mul]
  constructor
  · refine ⟨D, fun ψ hψ => ?_⟩
    have hψc : Continuous ψ := (show ContDiff ℝ ∞ ψ from hψ).continuous
    have hg : Continuous (fun x : ↥(Problem.neumann.carrier Ω) => ψ (x : Fin n → ℝ)) :=
      hψc.comp continuous_subtype_val
    have hfc' : Continuous (fun x : ↥(Problem.neumann.carrier Ω) => f (x : Fin n → ℝ)) :=
      hf.continuous.comp continuous_subtype_val
    obtain ⟨w, hw⟩ := hs ψ hψ
    refine ⟨w, hw, continuous_signed_integrable μ hg, ?_⟩
    rw [show μ = m.withDensityᵥ (fun x => f x) from rfl,
      integral_smooth_density m hfc' hg, hInt ψ, hD]
    exact integral_congr_ae (hw.mono fun x hx => congrArg (fun t => f x * t) hx)
  · have hfc' : Continuous (fun x : ↥(Problem.neumann.carrier Ω) => f (x : Fin n → ℝ)) :=
      hf.continuous.comp continuous_subtype_val
    have hfi := hfc'.integrable_of_hasCompactSupport (μ := m) (HasCompactSupport.of_compactSpace _)
    rw [show μ = m.withDensityᵥ (fun x => f x) from rfl, withDensityᵥ_apply hfi MeasurableSet.univ,
      Measure.restrict_univ]
    simpa only [mul_one] using hInt (fun _ => 1)

private theorem strict_add_slice {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (μs : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
    (μ γ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (h : IsStrictlyConvergent .neumann Ω hΩb μs μ)
    (hγ : γ.totalVariation ⟂ₘ μ.totalVariation) :
    IsStrictlyConvergent .neumann Ω hΩb (fun j => μs j + γ) (μ + γ) := by
  let : CompactSpace ↥(Problem.neumann.carrier Ω) := isCompact_iff_compactSpace.1
      hΩb.isCompact_closure
  have hWeak (φ : C(↥(Problem.neumann.carrier Ω), ℝ)) :
      Tendsto (fun j => ∫ᵛ x, φ x ∂<•(μs j + γ)) atTop (𝓝 (∫ᵛ x, φ x ∂<•(μ + γ))) := by
    have hi (m : SignedMeasure ↥(Problem.neumann.carrier Ω)) := continuous_signed_integrable m
        φ.continuous
    rw [VectorMeasure.integral_add_vectorMeasure (hi μ) (hi γ)]
    exact ((h.1 φ).add_const _).congr fun j =>
      (VectorMeasure.integral_add_vectorMeasure (hi (μs j)) (hi γ)).symm
  refine ⟨hWeak, tendsto_of_le_liminf_of_limsup_le
    (lem_strict.lower_semicontinuity .neumann Ω hΩb (fun j => μs j + γ) (μ + γ) hWeak) ?_⟩
  rw [variation_add_of_singular μ γ hγ]
  calc
    atTop.limsup (fun j => (μs j + γ).totalVariation univ) ≤
        atTop.limsup (fun j => (μs j).totalVariation univ + γ.totalVariation univ) := by
      refine Filter.limsup_le_limsup (Eventually.of_forall fun j => ?_)
      rw [SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation,
        SignedMeasure.totalVariation_eq_variation, ← add_apply]
      exact VectorMeasure.variation_add_le univ
    _ = μ.totalVariation univ + γ.totalVariation univ := ((h.2).add_const _).limsup_eq

private theorem eventuallyEq_of_selects {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < n) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {U : ℕ → SobolevSpace Ω p} {v u : (Fin n → ℝ) → ℝ}
    (hv : Selects Ω hΩb p hp hpn b U v) (hu : Selects Ω hΩb p hp hpn b U u) :
    v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u := by
  obtain ⟨_, hvSobolev, _⟩ := hv
  obtain ⟨_, huSobolev, _⟩ := hu
  have hn : (0 : ℝ) < n := by linarith only [hp, hpn]
  have hs : (1 : ℝ) < n * (p - 1) / ((n : ℝ) - 1) := by
    apply (lt_div_iff₀ (by linarith only [hp, hpn])).2
    calc
      1 * ((n : ℝ) - 1) < (n : ℝ) * 1 := by rw [one_mul, mul_one]; linarith
      _ ≤ n * (p - 1) := mul_le_mul_of_nonneg_left (by linarith only [hp]) hn.le
  have hne : ENNReal.ofReal (1 : ℝ) ≠ 0 := ENNReal.ofReal_pos.mpr one_pos |>.ne'
  exact tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_eLpNorm hne (hvSobolev 1 le_rfl hs).2.1)
    (tendstoInMeasure_of_tendsto_eLpNorm hne (huSobolev 1 le_rfl hs).2.1)

private theorem selects_congr {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < n) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {U : ℕ → SobolevSpace Ω p} {v u : (Fin n → ℝ) → ℝ}
    (hv : Selects Ω hΩb p hp hpn b U v)
    (hvu : v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u) :
    Selects Ω hΩb p hp hpn b U u := by
  obtain ⟨G, hs, hq⟩ := hv
  refine ⟨G, fun s hs₁ hs₂ => ?_, hq⟩
  obtain ⟨⟨hV, hG, hGrad⟩, hval, hgrad⟩ := hs s hs₁ hs₂
  refine ⟨⟨hV.ae_eq hvu, hG, hasWeakGradient_congr_ae hGrad hvu EventuallyEq.rfl⟩, ?_, hgrad⟩
  exact hval.congr fun j =>
    eLpNorm_congr_ae (hvu.mono fun x hx => congrArg ((U j).value x - ·) hx)

private theorem exists_trunc_preserving_comp {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    ∃ (k : ℝ) (hk : 0 < k), ∀ t, f (trunc k hk t) = f t := by
  obtain ⟨R, hR⟩ := hf.bddAbove_image continuous_abs.continuousOn
  let k := max R 0 + 1
  have hk : 0 < k := by dsimp [k]; positivity
  have hRk : R < k := (le_max_left R 0).trans_lt (lt_add_one _)
  have hz (t : ℝ) (ht : k ≤ |t|) : f t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => (hRk.trans_le ht).not_ge (hR (mem_image_of_mem _
        hm)))
  refine ⟨k, hk, fun t => ?_⟩
  by_cases ht : |t| ≤ k
  · rw [Y1_trunc_eq_self k hk ht]
  · have ht' := (lt_abs.mp (lt_of_not_ge ht))
    rcases ht' with hpos | hneg
    · rw [hz t (le_of_not_ge ht), trunc, min_eq_right hpos.le, max_eq_right (neg_le_self hk.le)]
      exact hz k (by rw [abs_of_pos hk])
    · have htk : t < -k := by linarith
      rw [hz t (le_of_not_ge ht), trunc, min_eq_left (htk.le.trans (neg_le_self hk.le)),
        max_eq_left htk.le]
      exact hz (-k) (by rw [abs_neg, abs_of_pos hk])

private theorem diffuse_ae_of_qe {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) (γ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (hdiff : ∀ E : Set ↥(Problem.neumann.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → γ.totalVariation E = 0)
    {P₀ : (Fin n → ℝ) → Prop} (hq : QuasiEverywhereOn p (Problem.neumann.carrier Ω) P₀) :
    ∀ᵐ x : ↥(Problem.neumann.carrier Ω) ∂γ.variation, P₀ (x : Fin n → ℝ) := by
  rw [← γ.totalVariation_eq_variation]
  refine Capacity.ae_of_qe_of_diffuse hp (Problem.neumann.carrier Ω)
    isClosed_closure.measurableSet hdiff ?_
  exact isPolar_mono (fun _ ⟨x, hx, hxy⟩ => hxy ▸ ⟨x.property, hx⟩) hq

private theorem absolute_transfer {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ γ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (L : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (hγ : IsEnergyMeasure .neumann Ω hΩb p γ)
    (hγL : IsEnergyPairing .neumann Ω hΩb hΩL p γ L)
    (u : (Fin n → ℝ) → ℝ)
    (hu : IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b (μ + γ) 0 u) :
    IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ L u := by
  obtain ⟨hmeas, G, ut, md, mp, mm, hdec, hSob, htrunc, hqc, htest, hpos, hneg⟩ := hu
  obtain ⟨⟨μd, μp, μm⟩, hμdec, _⟩ :=
    existsUnique_capacitaryDecomposition .neumann Ω hΩb hΩc hΩL p hp hpn μ
  obtain ⟨hdiff, _, hAction⟩ := (energylem_measure Ω hΩb hΩc hΩL p hp hpn).1 .neumann γ hγ
  have hsum : IsCapacitaryDecomposition p .neumann Ω hΩb (μ + γ) (μd + γ) μp μm := by
    refine ⟨?_, ?_, hμdec.2.2⟩
    · nth_rw 1 [hμdec.1]
      abel
    · intro E hE hEp
      refine le_antisymm ?_ bot_le
      calc
        (μd + γ).totalVariation E ≤ μd.totalVariation E + γ.totalVariation E := by
          simp only [SignedMeasure.totalVariation_eq_variation, ← add_apply]
          exact VectorMeasure.variation_add_le E
        _ = 0 := by rw [hμdec.2.1 E hE hEp, hdiff E hE hEp, add_zero]
  obtain ⟨_, _, hUnique⟩ :=
    existsUnique_capacitaryDecomposition .neumann Ω hΩb hΩc hΩL p hp hpn (μ + γ)
  have hEq : (md, mp, mm) = (μd + γ, μp, μm) := (hUnique _ hdec).trans (hUnique _ hsum).symm
  have hdEq := congrArg Prod.fst hEq
  have hpEq := congrArg (fun d => d.2.1) hEq
  have hmEq := congrArg (fun d => d.2.2) hEq
  dsimp only at hdEq hpEq hmEq
  subst md mp mm
  refine ⟨hmeas, G, ut, μd, μp, μm, hμdec, hSob, htrunc, hqc, ?_, hpos, hneg⟩
  intro f hf hfc η hη v hv ηt hηt
  obtain ⟨hi, hsumInt, heq⟩ := htest f hf hfc η hη v hv ηt hηt
  obtain ⟨K, hLip⟩ := hf
  obtain ⟨k, hk, hftr⟩ := exists_trunc_preserving_comp hfc
  obtain ⟨w, hw⟩ := htrunc k hk
  have hwt := hqc k hk w hw
  have hrep := ((lem_qc.closure_representative p hp hpn).1 Ω hΩb hΩc hΩL).1
  obtain ⟨⟨Fw, hFw⟩, hFqc⟩ :=
    ((lem_qc.identities p hp hpn).1 Ω hΩb hΩc hΩL w η _ ηt hwt hηt).2.1 K f hLip
  obtain ⟨Fwt, hFwt, _⟩ := hrep Fw
  have hFqe := hFqc Fw hFw Fwt hFwt
  have hFwu : Fw.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => f (u x)) := by
    filter_upwards [hFw, hw] with x hx hwx
    rw [hx, hwx, hftr]
  obtain ⟨C, hC⟩ := hLip.continuous.bounded_above_of_compact_support hfc
  have hFtop : MemLp Fw.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) C (hFwu.mono fun x hx => by rw [hx]; exact hC _)
  have hvProd : (v : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => Fw.value x * η.value x) := by
    filter_upwards [hv, hFwu] with x hx hfx
    rw [hx, hfx]
  obtain ⟨vt, hvt, _⟩ := hrep (v : SobolevSpace Ω p)
  have hvqe :=
    (((lem_qc.identities p hp hpn).1 Ω hΩb hΩc hΩL Fw η Fwt ηt hFwt hηt).2.2.1
      hFtop hη).2 (v : SobolevSpace Ω p) hvProd vt hvt
  have hvtop : MemLp (v : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (hFtop.mul hη).ae_eq hvProd.symm
  obtain ⟨hγint, hγeq⟩ := hAction L hγL v hvtop vt hvt
  have hAe : (fun x : ↥(Problem.neumann.carrier Ω) => vt x) =ᵐ[γ.variation]
      (fun x => f (ut (x : Fin n → ℝ)) * ηt (x : Fin n → ℝ)) := by
    filter_upwards [diffuse_ae_of_qe Ω p (one_lt_two.trans hp) γ hdiff hvqe,
      diffuse_ae_of_qe Ω p (one_lt_two.trans hp) γ hdiff hFqe] with x hx hfx
    rw [hx, hfx, hftr]
  have hγF := hγint.congr hAe
  refine ⟨hi, ?_, ?_⟩
  · simpa only [add_sub_cancel_right] using hsumInt.sub_vectorMeasure hγF
  · rw [VectorMeasure.integral_add_vectorMeasure (by
      simpa only [add_sub_cancel_right] using hsumInt.sub_vectorMeasure hγF) hγF,
      ← VectorMeasure.integral_congr_ae hAe, ← hγeq, zero_apply, add_zero] at heq
    exact heq

/-- `prop:neumann#load-transfer`. A corrected slice acting as a load
preserves balance. The pure selection for the sum is an absolute renormalized solution
for the mixed datum and agrees with its load selection. -/
theorem prop_neumann.load_transfer {n : ℕ} [NeZero n]
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ) (hbal : IsNeumannBalanced Ω hΩb p μ ℒ)
    (T : Set ℝ) (hTd : Dense T) (hT : ∀ t ∈ T, μ.totalVariation {x | (x : Fin n → ℝ) 0 = t} = 0)
    (γ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (hγ : γ ∈ Submodule.span ℝ {m : SignedMeasure ↥(Problem.neumann.carrier Ω) | ∃ t ∈ T,
      ∃ (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
        (hfΩ : tsupport f ⊆ (Ω : Set (Fin n → ℝ))), m = sliceMeasure .neumann Ω t f hf hfc hfΩ})
    (hγmass : γ {x | (x : Fin n → ℝ) ∈ (Ω : Set (Fin n → ℝ))} =
      ℒ ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩)
    (L : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (hγL : IsEnergyPairing .neumann Ω hΩb hΩL p γ L) :
    let Mixed (u : (Fin n → ℝ) → ℝ) :=
      ∀ (μs : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
        (ℒs : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ) (U : ℕ → SobolevSpace Ω p),
        IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b μ L μs ℒs U →
          Selects Ω hΩb p hp hpn b U u
    (μ + γ) univ = 0 ∧ IsNeumannBalanced Ω hΩb p μ L ∧
    ∀ v : (Fin n → ℝ) → ℝ,
      (∀ (μs : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω)) (U : ℕ → SobolevSpace Ω p),
        IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b (μ + γ) 0 μs 0 U →
          Selects Ω hΩb p hp hpn b U v) →
      IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ L v ∧
      Mixed v ∧ ∀ u, Mixed u → v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u := by
  classical
  intro Mixed
  have hMass := (slice_mass_on_closure Ω T hγ).trans hγmass
  have hPureBal : (μ + γ) univ = 0 := by
    rw [add_apply, hMass]
    exact hbal
  have hMixedBal : IsNeumannBalanced Ω hΩb p μ L := by
    unfold IsNeumannBalanced
    rw [pairing_mass Ω hΩb hΩL p hγL, hMass]
    exact hbal
  have hPureBal' : IsNeumannBalanced Ω hΩb p (μ + γ) 0 := by
    simpa only [IsNeumannBalanced, zero_apply, add_zero] using hPureBal
  have ⟨ν, Λ, hν, hνΛ, hbstruct, _⟩ := hb
  obtain ⟨hEnergy, hSing⟩ := lem_slices.energy .neumann Ω hΩb hΩc hΩL p hp hpn μ.totalVariation
      T hTd hT
  have hγenergy := hEnergy .neumann γ hγ
  have hγsing := hSing γ hγ
  obtain ⟨_, _, hLoads⟩ := prop_loads Ω hΩb hΩc hΩL p hp hpn ν
  have hPureLoads := (hLoads .neumann b hb Λ hbstruct (μ + γ) PUnit.unit).1 0 hPureBal'
  have hMixedLoads := (hLoads .neumann b hb Λ hbstruct μ PUnit.unit).1 L hMixedBal
  obtain ⟨u₀, ⟨hu₀, _⟩, _⟩ := hPureLoads
  obtain ⟨u₁, ⟨hu₁, _⟩, hu₁approx⟩ := hMixedLoads
  have hpure := (prop_neumann.step1 Ω hΩb hΩc hΩL p hp hpn b hb (μ + γ) hPureBal u₀ hu₀).1
  refine ⟨hPureBal, hMixedBal, fun v hv => ⟨?_, ?_⟩⟩
  · exact absolute_transfer Ω hΩb hΩc hΩL p hp hpn b μ γ L hγenergy hγL v (hpure v hv).2
  let h : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hh (j : ℕ) : 0 < h j := by dsimp [h]; positivity
  have hlim : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let J (j : ℕ) := (smoothMeasureDiscretization Ω hΩb (h j) (hh j)).1 .neumann μ
  let μs (j : ℕ) : SignedMeasure ↥(Problem.neumann.carrier Ω) :=
    (volume.comap Subtype.val).withDensityᵥ (fun x => J j x)
  have hJh := lem_Jh Ω hΩb hΩc hΩL .neumann μ
  have hGrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ b := by
    filter_upwards [hbstruct.2.2.2.2] with x hx
    intro z z₁ z₂
    obtain ⟨hbound, hmono⟩ := hx z z₁ z₂
    exact ⟨hbound.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (zero_le_one.trans hbstruct.2.2.2.1)), hmono⟩
  obtain ⟨_, _, hΛ⟩ := energylem Ω hΩb hΩc hΩL p hp hpn ν hν
  obtain ⟨_, _, hField⟩ := hΛ Λ hνΛ
  have hExist (j : ℕ) : ∃ U : SobolevSpace Ω p,
      SatisfiesEnergyEquation .neumann Ω hΩb hΩL p b (μs j) L U ∧
      SatisfiesEnergyEquation .neumann Ω hΩb hΩL p b (μs j + γ) 0 U ∧
      IsEnergyMeasure .neumann Ω hΩb p (μs j + γ) ∧
      IsNeumannBalanced Ω hΩb p (μs j + γ) 0 ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), U.value x = 0 := by
    obtain ⟨⟨hc, hcs, hi⟩, _, hJmass, _⟩ := hJh.1 (h j) (hh j)
    obtain ⟨⟨D, hD⟩, hMassJ⟩ := smooth_pairing Ω hΩb hΩL p
      (fun ψ hψ => let ⟨w, hw, _⟩ := hγL ψ hψ; ⟨w, hw⟩) hc hcs hi
    have hMassJ' : μs j univ = μ univ := hMassJ.trans hJmass
    have hbalD : (D + L) ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩ = 0 := by
      rw [_root_.add_apply, pairing_mass Ω hΩb hΩL p hD, hMassJ']
      exact hMixedBal
    obtain ⟨U, ⟨hMean, hEq⟩, _⟩ :=
      (((hField b hbstruct.1 hGrowth).2.1 (D + L)).1 hbalD).1
    have hDL := add_pairing hD hγL
    refine ⟨U, ⟨D, hD, fun ψ => hEq ψ⟩, ⟨D + L, hDL, fun ψ => ?_⟩,
      energy_of_pairing hDL, ?_, hMean⟩
    · simpa only [zero_apply, add_zero] using hEq ψ
    · rw [IsNeumannBalanced, zero_apply, add_zero, add_apply, hMassJ']
      exact hPureBal
  choose U hU hUP hUE hUB hUM using hExist
  have hConvergence := strict_add_slice Ω hΩb μs μ γ (hJh.2 h hh hlim).2.2 hγsing
  have hPureApprox : IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b (μ + γ) 0
      (fun j => μs j + γ) 0 U := ⟨hUE, hUP, hConvergence, tendsto_const_nhds, hUB, hUM⟩
  have hSelectPure := hv _ U hPureApprox
  have hSelectMixed := hu₁approx h hh hlim U (fun j => ⟨hU j, hUM j⟩)
  have huv := eventuallyEq_of_selects Ω hΩb p hp hpn (b := b) hSelectMixed hSelectPure
  refine ⟨fun μs' ℒs U' hA => selects_congr Ω hΩb p hp hpn (hu₁ μs' ℒs U' hA) huv, ?_⟩
  intro u hu
  have hSelect := prop_loads.discrete_selection Ω hΩb hΩc hΩL p hp hpn .neumann b hb μ
    PUnit.unit L hMixedBal u hu h hh hlim U (fun j => ⟨hU j, hUM j⟩)
  exact eventuallyEq_of_selects Ω hΩb p hp hpn hSelectPure hSelect

end PLaplace.Paper

end
