/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Loads.SliceMeasure
public import LeanPool.SolaUnique.Paper.Pure.PureEq
public import LeanPool.SolaUnique.Frozen.Solution.Selects
public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationDirichlet
public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationNeumann
public import Mathlib.Topology.Order.Basic

import LeanPool.SolaUnique.Paper.Loads.Slices.Energy
import LeanPool.SolaUnique.Paper.Pure.Pureprop
import LeanPool.SolaUnique.Paper.Intro.EnergySol.WellPosedness
import LeanPool.SolaUnique.Paper.Prelim.Strict.LowerSemicontinuity
import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels.RampTests
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Topology.Order.LiminfLimsup

/-! # Loads: Step2 -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff CompactlySupported ENNReal

namespace PLaplace.Paper

private theorem slice_span_mass {n : ℕ} [NeZero n] (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (T : Set ℝ)
    {γ : SignedMeasure ↥(P.carrier Ω)}
    (hγ : γ ∈ Submodule.span ℝ {σ : SignedMeasure ↥(P.carrier Ω) | ∃ t ∈ T,
      ∃ (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
        (hΩφ : tsupport φ ⊆ (Ω : Set (Fin n → ℝ))), σ = sliceMeasure P Ω t φ hφ hc hΩφ}) :
    γ Set.univ = γ {x | (x : Fin n → ℝ) ∈ (Ω : Set (Fin n → ℝ))} := by
  let A : Set ↥(P.carrier Ω) := {x | (x : Fin n → ℝ) ∈ (Ω : Set (Fin n → ℝ))}
  have hA : MeasurableSet A := measurable_subtype_coe Ω.isOpen.measurableSet
  have hz : γ Aᶜ = 0 := by
    induction hγ using Submodule.span_induction with
    | mem σ hσ =>
      obtain ⟨t, _, φ, hφ, hc, hΩφ, rfl⟩ := hσ
      let μ := ((Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict
        ((Ω : Set (Fin n → ℝ)) ∩ {x : Fin n → ℝ | x 0 = t})).comap
          (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))
      apply (μ.withDensityᵥ_absolutelyContinuous (fun x : ↥(P.carrier Ω) => φ x))
        (s := Aᶜ)
      rw [Measure.toENNRealVectorMeasure_apply_measurable hA.compl]
      have hC : MeasurableSet (P.carrier Ω) := by
        cases P
        · exact Ω.isOpen.measurableSet
        · exact isClosed_closure.measurableSet
      let e := MeasurableEmbedding.subtype_coe hC
      change ((Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict
        ((Ω : Set (Fin n → ℝ)) ∩ {x : Fin n → ℝ | x 0 = t})).comap Subtype.val Aᶜ = 0
      rw [e.comap_apply, Measure.restrict_apply
        (e.measurableSet_image.mpr hA.compl)]
      have hempty : Subtype.val '' Aᶜ ∩ ((Ω : Set (Fin n → ℝ)) ∩ {x | x 0 = t}) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        rintro _ ⟨⟨x, hx, rfl⟩, hxΩ, _⟩
        exact hx hxΩ
      rw [hempty, measure_empty]
    | zero => exact zero_apply _
    | add a b _ _ ha hb => rw [add_apply, ha, hb, add_zero]
    | smul a σ _ hσ => rw [smul_apply, hσ, smul_zero]
  change γ Set.univ = γ A
  have h := congrArg (fun σ : SignedMeasure ↥(P.carrier Ω) => σ Set.univ)
    (VectorMeasure.restrict_add_restrict_compl (v := γ) hA)
  simpa only [add_apply, VectorMeasure.restrict_apply_univ, hz, add_zero] using h.symm

private theorem energy_add_smul {n : ℕ} {P : Problem} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)]
    {μ η : SignedMeasure ↥(P.carrier Ω)} (hμ : IsEnergyMeasure P Ω hΩb p μ)
    (hη : IsEnergyMeasure P Ω hΩb p η) (a : ℝ) :
    IsEnergyMeasure P Ω hΩb p (μ + a • η) := by
  obtain ⟨C, hC⟩ := hμ
  obtain ⟨D, hD⟩ := hη
  refine ⟨C + |a| * D, fun φ hφ => ?_⟩
  obtain ⟨v, hv, hμi, hμb⟩ := hC φ hφ
  obtain ⟨w, hw, hηi, hηb⟩ := hD φ hφ
  have heq : w = v := DMOP.DL1_ext_of_value hΩb (hw.trans hv.symm)
  subst w
  have hai := hηi.smul_vectorMeasure a
  refine ⟨v, hv, hμi.add_vectorMeasure hai, ?_⟩
  rw [VectorMeasure.integral_add_vectorMeasure hμi hai, VectorMeasure.integral_smul_vectorMeasure,
    smul_eq_mul, add_mul, mul_assoc]
  exact (abs_add_le _ _).trans
    (add_le_add hμb (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hηb (abs_nonneg _)))

private theorem bounded_integrable {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (hf : Measurable f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) (μ : SignedMeasure X) :
    μ.Integrable f := by
  have : IsFiniteMeasure μ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

private theorem test_add_correction {X : Type*} [MeasurableSpace X]
    (μs : ℕ → SignedMeasure X) (μ γ γ₀ : SignedMeasure X) (a : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 0)) {f : X → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ x, ‖f x‖ ≤ C)
    (hm : Tendsto (fun j => ∫ᵛ x, f x ∂<•μs j) atTop (𝓝 (∫ᵛ x, f x ∂<•μ))) :
    Tendsto (fun j => ∫ᵛ x, f x ∂<•(μs j + (γ + a j • γ₀))) atTop
      (𝓝 (∫ᵛ x, f x ∂<•(μ + γ))) := by
  have hi := bounded_integrable hf C hC
  have hc : Tendsto (fun _ : ℕ => ∫ᵛ x, f x ∂<•γ) atTop (𝓝 (∫ᵛ x, f x ∂<•γ)) :=
    tendsto_const_nhds
  have ht := hm.add (hc.add (ha.mul_const (∫ᵛ x, f x ∂<•γ₀)))
  rw [zero_mul, add_zero, ← VectorMeasure.integral_add_vectorMeasure (hi μ) (hi γ)] at ht
  apply ht.congr
  intro j
  have hia := (hi γ₀).smul_vectorMeasure (a j)
  rw [VectorMeasure.integral_add_vectorMeasure (hi (μs j)) ((hi γ).add_vectorMeasure hia),
    VectorMeasure.integral_add_vectorMeasure (hi γ) hia, VectorMeasure.integral_smul_vectorMeasure,
    smul_eq_mul]

private theorem variation_smul_tendsto_zero {X : Type*} [MeasurableSpace X]
    (γ₀ : SignedMeasure X) (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun j => (a j • γ₀).totalVariation Set.univ) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun j => ‖a j‖ₑ) atTop (𝓝 0) := by
    simpa only [eNorm_zero] using ha.eNorm
  have ht := ENNReal.Tendsto.mul_const hnorm
    (Or.inr (measure_ne_top γ₀.totalVariation Set.univ))
  rw [zero_mul] at ht
  apply ht.congr
  intro j
  simp only [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_smul,
    smul_apply]
  rfl

private theorem totalVariation_add_le {X : Type*} [MeasurableSpace X] (σ η : SignedMeasure X) :
    (σ + η).totalVariation Set.univ ≤ σ.totalVariation Set.univ + η.totalVariation Set.univ := by
  simp only [SignedMeasure.totalVariation_eq_variation]
  exact VectorMeasure.variation_add_le Set.univ

private theorem variation_add_correction {X : Type*} [MeasurableSpace X]
    (μs : ℕ → SignedMeasure X) (μ γ γ₀ : SignedMeasure X) (a : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 0))
    (hm : Tendsto (fun j => (μs j).totalVariation Set.univ) atTop
      (𝓝 (μ.totalVariation Set.univ)))
    (hsum : (μ + γ).totalVariation Set.univ =
      μ.totalVariation Set.univ + γ.totalVariation Set.univ) :
    atTop.limsup (fun j => (μs j + (γ + a j • γ₀)).totalVariation Set.univ) ≤
      (μ + γ).totalVariation Set.univ := by
  have hγ : Tendsto (fun _ : ℕ => γ.totalVariation Set.univ) atTop
      (𝓝 (γ.totalVariation Set.univ)) := tendsto_const_nhds
  have hlimit := (hm.add hγ).add (variation_smul_tendsto_zero γ₀ a ha)
  rw [add_zero, ← hsum] at hlimit
  have hle (j : ℕ) : (μs j + (γ + a j • γ₀)).totalVariation Set.univ ≤
      (μs j).totalVariation Set.univ + γ.totalVariation Set.univ +
        (a j • γ₀).totalVariation Set.univ := by
    calc
      _ = ((μs j + γ) + a j • γ₀).totalVariation Set.univ := by rw [add_assoc]
      _ ≤ (μs j + γ).totalVariation Set.univ + (a j • γ₀).totalVariation Set.univ :=
        totalVariation_add_le (μs j + γ) (a j • γ₀)
      _ ≤ _ := add_le_add_left (totalVariation_add_le (μs j) γ) ((a j • γ₀).totalVariation Set.univ)
  calc
    _ ≤ atTop.limsup (fun j => (μs j).totalVariation Set.univ + γ.totalVariation Set.univ +
        (a j • γ₀).totalVariation Set.univ) := limsup_le_limsup (Eventually.of_forall hle)
    _ = _ := hlimit.limsup_eq

private theorem strict_add_correction {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (μs : ℕ → SignedMeasure ↥(P.carrier Ω)) (μ γ γ₀ : SignedMeasure ↥(P.carrier Ω))
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0))
    (hm : IsStrictlyConvergent P Ω hΩb μs μ)
    (hsum : (μ + γ).totalVariation Set.univ =
      μ.totalVariation Set.univ + γ.totalVariation Set.univ) :
    IsStrictlyConvergent P Ω hΩb (fun j => μs j + (γ + a j • γ₀)) (μ + γ) := by
  have htest := lem_strict.lower_semicontinuity P Ω hΩb (fun j => μs j + (γ + a j • γ₀)) (μ + γ)
  cases P with
  | dirichlet =>
    obtain ⟨hv, htv⟩ := hm
    have hc (φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ)) :
        Tendsto (fun j => ∫ᵛ x, φ x ∂<•(μs j + (γ + a j • γ₀))) atTop
          (𝓝 (∫ᵛ x, φ x ∂<•(μ + γ))) := by
      obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
      exact test_add_correction μs μ γ γ₀ a ha φ.continuous.measurable C hC (hv φ)
    exact ⟨hc, tendsto_of_le_liminf_of_limsup_le (htest hc)
      (variation_add_correction μs μ γ γ₀ a ha htv hsum)⟩
  | neumann =>
    obtain ⟨hv, htv⟩ := hm
    have : CompactSpace ↥(Problem.neumann.carrier Ω) :=
      isCompact_iff_compactSpace.mp hΩb.isCompact_closure
    have hc (φ : C(↥(Problem.neumann.carrier Ω), ℝ)) :
        Tendsto (fun j => ∫ᵛ x, φ x ∂<•(μs j + (γ + a j • γ₀))) atTop
          (𝓝 (∫ᵛ x, φ x ∂<•(μ + γ))) := by
      obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image φ.continuous.norm.continuousOn
      exact test_add_correction μs μ γ γ₀ a ha φ.continuous.measurable C
        (fun x => hC (Set.mem_image_of_mem _ (Set.mem_univ x))) (hv φ)
    exact ⟨hc, tendsto_of_le_liminf_of_limsup_le (htest hc)
      (variation_add_correction μs μ γ γ₀ a ha htv hsum)⟩

private theorem auxiliary_energy_solution {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (P : Problem)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (σ : SignedMeasure ↥(P.carrier Ω)) (hσ : IsEnergyMeasure P Ω hΩb p σ)
    (hmass : P = .neumann → σ Set.univ = 0) (g : PrescribedTrace P Ω hΩb hΩL p) :
    ∃ W : SobolevSpace Ω p, SatisfiesEnergyEquation P Ω hΩb hΩL p b σ 0 W ∧
      match P, g with
      | .dirichlet, g => Submodule.Quotient.mk W = g
      | .neumann, _ => ∫ x in (Ω : Set (Fin n → ℝ)), W.value x = 0 := by
  obtain ⟨ν, Λ, hν, hνΛ, hbstruct, _⟩ := hb
  have hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ b := by
    filter_upwards [hbstruct.2.2.2.2] with x hx z z₁ z₂
    exact ⟨(hx z z₁ z₂).1.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans hbstruct.2.2.2.1)), (hx z z₁ z₂).2⟩
  obtain ⟨hDir, hNeu⟩ := energy_sol.well_posedness Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ b
    hbstruct.1 hgrowth
  cases P with
  | dirichlet => exact (hDir σ hσ 0 g).exists
  | neumann =>
    have hbal : IsNeumannBalanced Ω hΩb p σ 0 := by
      simp only [IsNeumannBalanced, hmass rfl, zero_apply, add_zero]
    obtain ⟨W, hW, _⟩ := ((hNeu σ hσ 0).2 hbal).1
    exact ⟨W, hW.2, hW.1⟩

/-- `prop:loads#step2`. For fixed `l`, the auxiliary data
`λ_j + γ_{l,j}` converge strictly to `λ + γ_l`. Their pure energy solutions with the
original boundary prescription converge to the pure selection for `λ + γ_l` and `g`. -/
theorem prop_loads.step2 {n : ℕ} [NeZero n] (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (P : Problem)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (lam : SignedMeasure ↥(P.carrier Ω)) (g : PrescribedTrace P Ω hΩb hΩL p)
    (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (T : Set ℝ) (hTd : Dense T) (hT : ∀ t ∈ T, lam.totalVariation {x | (x : Fin n → ℝ) 0 = t} = 0)
    (γ₀ : SignedMeasure ↥(P.carrier Ω)) (γ : ℕ → SignedMeasure ↥(P.carrier Ω)) :
    let S := Submodule.span ℝ {σ : SignedMeasure ↥(P.carrier Ω) | ∃ t ∈ T,
      ∃ (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
        (hΩφ : tsupport φ ⊆ (Ω : Set (Fin n → ℝ))), σ = sliceMeasure P Ω t φ hφ hc hΩφ}
    let A : Set ↥(P.carrier Ω) := {x | (x : Fin n → ℝ) ∈ (Ω : Set (Fin n → ℝ))}
    let Balanced : Prop := match P, lam, ℒ with
      | .dirichlet, _, _ => True
      | .neumann, lam, ℒ => IsNeumannBalanced Ω hΩb p lam ℒ
    let MassIsLoad : SignedMeasure ↥(P.carrier Ω) → Prop := match P, ℒ with
      | .dirichlet, _ => fun _ => True
      | .neumann, ℒ => fun η => η {x | (x : Fin n → ℝ) ∈ (Ω : Set (Fin n → ℝ))} =
          ℒ ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩
    let IsApprox (μs : ℕ → SignedMeasure ↥(P.carrier Ω))
        (Ls : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (U : ℕ → SobolevSpace Ω p) : Prop :=
      match P, lam, g, ℒ, μs, Ls with
      | .dirichlet, lam, g, ℒ, μs, Ls => ∃ gs : ℕ → TraceSpace Ω hΩb hΩL p,
          IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p b lam ℒ g μs Ls gs U
      | .neumann, lam, _, ℒ, μs, Ls =>
          IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b lam ℒ μs Ls U
    let SamePrescription (U W : SobolevSpace Ω p) : Prop := match P with
      | .dirichlet => (Submodule.Quotient.mk W : TraceSpace Ω hΩb hΩL p) = Submodule.Quotient.mk U
      | .neumann => ∫ x in (Ω : Set (Fin n → ℝ)), W.value x = 0
    letI : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
    let Normalized : ((Fin n → ℝ) → ℝ) → Prop := match P, g with
      | .dirichlet, g => fun u => ∀ G : SobolevSpace Ω p, Submodule.Quotient.mk G = g →
          ∃ w : ↥(zeroTraceSubspace Ω 1),
            (w : SobolevSpace Ω 1).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
              fun x => u x - G.value x
      | .neumann, _ => fun u => ∫ x in (Ω : Set (Fin n → ℝ)), u x = 0
    γ₀ ∈ S → γ₀ A = 1 → (∀ l, γ l ∈ S) → (∀ l, MassIsLoad (γ l)) →
    (∀ l, (lam + γ l).totalVariation Set.univ =
      lam.totalVariation Set.univ + (γ l).totalVariation Set.univ) →
    Balanced →
    ∀ l, ∃ w : (Fin n → ℝ) → ℝ,
      Normalized w ∧ ∀ (μs : ℕ → SignedMeasure ↥(P.carrier Ω))
        (Ls : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (U : ℕ → SobolevSpace Ω p),
        IsApprox μs Ls U →
        let a (j : ℕ) : ℝ := match P, ℒ, Ls with
          | .dirichlet, _, _ => 0
          | .neumann, ℒ, Ls => (Ls j - ℒ) ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩
        let γs (j : ℕ) := γ l + a j • γ₀
        let σs (j : ℕ) := μs j + γs j
        (∀ j, IsEnergyMeasure P Ω hΩb p (σs j)) ∧
        (P = .neumann → (lam + γ l) Set.univ = 0 ∧ ∀ j, σs j Set.univ = 0) ∧
        Tendsto (fun j => (γs j - γ l).totalVariation Set.univ) atTop (𝓝 0) ∧
        IsStrictlyConvergent P Ω hΩb σs (lam + γ l) ∧
        ∃ W : ℕ → SobolevSpace Ω p,
          (∀ j, SatisfiesEnergyEquation P Ω hΩb hΩL p b (σs j) 0 (W j) ∧
            SamePrescription (U j) (W j)) ∧ Selects Ω hΩb p hp hpn b W w := by
  intro S A Balanced MassIsLoad IsApprox SamePrescription Normalized hγ₀ hγ₀mass hγ hγmass hsum
      hbal l
  obtain ⟨hspanEnergy, _⟩ := lem_slices.energy P Ω hΩb hΩc hΩL p hp hpn lam.totalVariation T hTd hT
  have henergy₀ : IsEnergyMeasure P Ω hΩb p γ₀ := hspanEnergy P _ hγ₀
  have henergy : IsEnergyMeasure P Ω hΩb p (γ l) := hspanEnergy P _ (hγ l)
  have hmass₀ : γ₀ Set.univ = 1 := (slice_span_mass P Ω T hγ₀).trans hγ₀mass
  have hpurebal : P = .neumann → (lam + γ l) Set.univ = 0 := by
    intro hP
    cases P with
    | dirichlet => cases hP
    | neumann =>
      change IsNeumannBalanced Ω hΩb p lam ℒ at hbal
      rw [add_apply, slice_span_mass _ _ T (hγ l)]
      exact (congrArg (lam Set.univ + ·) (hγmass l)).trans hbal
  obtain ⟨w, hw, _, hwnorm, _⟩ := pureprop P Ω hΩb hΩc hΩL p hp hpn b hb (lam + γ l) hpurebal g
  refine ⟨w, ?_, ?_⟩
  · cases P <;> exact hwnorm
  intro μs Ls U ha a γs σs
  have hinput : (∀ j, IsEnergyMeasure P Ω hΩb p (μs j)) ∧
      IsStrictlyConvergent P Ω hΩb μs lam ∧ Tendsto Ls atTop (𝓝 ℒ) := by
    cases P with
    | dirichlet =>
      obtain ⟨gs, he, _, hs, ht, _⟩ := ha
      exact ⟨he, hs, ht⟩
    | neumann =>
      obtain ⟨he, _, hs, ht, _⟩ := ha
      exact ⟨he, hs, ht⟩
  have halim : Tendsto a atTop (𝓝 0) := by
    cases P with
    | dirichlet => exact tendsto_const_nhds
    | neumann =>
      let e : ↥(Problem.neumann.testSubmodule Ω p) :=
        ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩
      have hev : Continuous (fun F : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ => F e) :=
        continuous_eval_const e
      have h := (hev.tendsto ℒ).comp hinput.2.2
      change Tendsto (fun j => (Ls j - ℒ) e) atTop (𝓝 0)
      simpa only [sub_apply, sub_self, Function.comp_apply] using h.sub_const (ℒ e)
  have hσenergy (j : ℕ) : IsEnergyMeasure P Ω hΩb p (σs j) := by
    change IsEnergyMeasure P Ω hΩb p (μs j + (γ l + a j • γ₀))
    simpa only [one_smul] using energy_add_smul (hinput.1 j) (energy_add_smul henergy henergy₀
        (a j)) 1
  have hσstrict : IsStrictlyConvergent P Ω hΩb σs (lam + γ l) :=
    strict_add_correction P Ω hΩb μs lam (γ l) γ₀ a halim hinput.2.1 (hsum l)
  have hTV : Tendsto (fun j => (γs j - γ l).totalVariation Set.univ) atTop (𝓝 0) := by
    simpa only [γs, add_comm (γ l), add_sub_cancel_right] using variation_smul_tendsto_zero γ₀ a
        halim
  have hσmass (hP : P = .neumann) (j : ℕ) : σs j Set.univ = 0 := by
    cases P with
    | dirichlet => cases hP
    | neumann =>
      have hbalj : IsNeumannBalanced Ω hΩb p (μs j) (Ls j) := ha.2.2.2.2.1 j
      change μs j Set.univ + Ls j ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩ = 0 at hbalj
      have hm : (γ l) Set.univ = ℒ ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩ :=
        (slice_span_mass _ _ T (hγ l)).trans (hγmass l)
      change (μs j + (γ l + a j • γ₀)) Set.univ = 0
      rw [add_apply, add_apply, smul_apply, hmass₀, smul_eq_mul, mul_one, hm]
      change μs j Set.univ + (ℒ _ + ((Ls j - ℒ) _)) = 0
      rw [sub_apply, add_comm (ℒ _), sub_add_cancel]
      exact hbalj
  refine ⟨hσenergy, fun hP => ⟨hpurebal hP, hσmass hP⟩, hTV, hσstrict, ?_⟩
  have hex (j : ℕ) (g' : PrescribedTrace P Ω hΩb hΩL p) :=
    auxiliary_energy_solution Ω hΩb hΩc hΩL p hp hpn P b hb (σs j) (hσenergy j)
      (fun hP => hσmass hP j) g'
  clear henergy henergy₀ hspanEnergy hγ₀mass hmass₀ hγmass hsum hγ hγ₀ hTd hinput hTV halim
  cases P with
  | dirichlet =>
    obtain ⟨gs, _, hU, _, _, hgs⟩ := ha
    choose W hW using fun j => hex j (gs j)
    have hs : IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p b (lam + γ l) 0 g σs 0 gs W :=
      ⟨hσenergy, hW, hσstrict, tendsto_const_nhds, hgs⟩
    exact ⟨W, fun j => ⟨(hW j).1, (hW j).2.trans (hU j).2.symm⟩, hw σs W ⟨gs, hs⟩⟩
  | neumann =>
    have hbal' (j : ℕ) : IsNeumannBalanced Ω hΩb p (σs j) 0 := by
      simp only [IsNeumannBalanced, hσmass rfl, zero_apply, add_zero]
    choose W hW using fun j => hex j PUnit.unit
    have hs : IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b (lam + γ l) 0 σs 0 W :=
      ⟨hσenergy, fun j => (hW j).1, hσstrict, tendsto_const_nhds, hbal', fun j => (hW j).2⟩
    exact ⟨W, hW, hw σs W hs⟩

end PLaplace.Paper

end
