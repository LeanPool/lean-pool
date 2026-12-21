/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledBrownianMelonSubwindowGibbs
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Finite exterior-measurable stopping partitions for the rescaled melon. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.DL

/-- Restriction of the rescaled melon Gibbs law to an exterior event.
Source: `rescaledBrownianMelon_subwindow_block_gibbs`, Corwin–Hammond Lemma 2.5. -/
theorem rescaledBrownianMelon_subwindow_block_gibbs_restrict (N : ℕ)
    (I : Finset (Fin (N + 1))) {A B L R : ℝ}
    (hAL : A ≤ L) (hLR : L < R) (hRB : R ≤ B)
    (hA : 0 < rescaledMelonTime ⟨N + 1, by omega⟩ A)
    (D : Set (RescaledMelonSubwindowObservation I A B L R)) (hD : MeasurableSet D) :
    let P : Measure (Fin (N + 1) → C(Set.Icc A B, ℝ)) :=
      (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).toMeasure.map
        (rescaledMelonNormalizedWindow A B)
    let O := rescaledMelonSubwindowObserve I A B L R
    let U := rescaledMelonSubwindowSegment I hAL hRB
    let G := fun o : RescaledMelonSubwindowObservation I A B L R => Measure.pi fun i =>
      (brownianBridgeLaw hLR (o.1 i ⟨L, Or.inl le_rfl, hAL, hLR.le.trans hRB⟩)
        (o.1 i ⟨R, Or.inr le_rfl, hAL.trans hLR.le, hRB⟩) standardWienerPathLaw :
        Measure C(Set.Icc L R, ℝ))
    let E := fun o => {z | rescaledMelonSubwindowBoundaryOrder hAL hRB o z}
    ∃ K : Kernel (RescaledMelonSubwindowObservation I A B L R)
        ({i // i ∈ I} → C(Set.Icc L R, ℝ)),
      IsMarkovKernel K ∧
      (∀ᵐ o ∂(P.map O).restrict D, 0 < G o (E o) ∧
        K o = (G o (E o))⁻¹ • (G o).restrict (E o)) ∧
      (P.restrict (O ⁻¹' D)).map (fun X => (O X, U X)) =
        ((P.map O).restrict D) ⊗ₘ K := by
  classical
  intro P O U G E
  obtain ⟨K, hK, hmass, hjoint, _⟩ :=
    rescaledBrownianMelon_subwindow_block_gibbs N I hAL hLR hRB hA
  let : IsMarkovKernel K := hK
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    (measurable_rescaledMelonNormalizedWindow A B).aemeasurable).2
      (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).prop
  have hO : Measurable O := measurable_rescaledMelonSubwindowObserve I A B L R
  have hU : Measurable U := measurable_rescaledMelonSubwindowSegment I hAL hRB
  let : IsProbabilityMeasure (P.map O) :=
    (Measure.isProbabilityMeasure_map_iff hO.aemeasurable).2 inferInstance
  refine ⟨K, hK, ae_restrict_of_ae hmass, ?_⟩
  -- Restrict the joint law on its exterior coordinate.
  have hmap : (P.restrict (O ⁻¹' D)).map (fun X => (O X, U X)) =
      (P.map (fun X => (O X, U X))).restrict (Prod.fst ⁻¹' D) := by
    rw [Measure.restrict_map (hO.prodMk hU) (hD.preimage measurable_fst)]
    rfl
  rw [hmap, hjoint]
  -- Move the restriction through the composition product.
  have hr := congrArg (fun k : Kernel Unit (RescaledMelonSubwindowObservation I A B L R ×
      ({i // i ∈ I} → C(Set.Icc L R, ℝ))) => k ())
    (Kernel.compProd_restrict_left (κ := Kernel.const Unit (P.map O))
      (η := Kernel.prodMkLeft Unit K) hD)
  have hc : (Kernel.const Unit (P.map O)).restrict hD =
      Kernel.const Unit ((P.map O).restrict D) := by
    ext u s hs
    simp [Kernel.restrict_apply, hs]
  change ((P.map O) ⊗ₘ K).restrict (Prod.fst ⁻¹' D) = ((P.map O).restrict D) ⊗ₘ K
  simpa [Measure.compProd, hc, Kernel.restrict_apply, Set.prod_univ] using hr.symm

/-- Finite exterior-measurable selection atoms inherit the rescaled melon
Gibbs kernels and their nonnegative test identities sum over the atoms.
Source: `rescaledBrownianMelon_subwindow_block_gibbs_restrict`,
Corwin–Hammond Lemma 2.5 and Section 6. The premise `hchoice` says each
selection fiber is measurable through its deterministic exterior observation.
For inward dyadic rounding, the remaining obligation is to derive this fiber
property from a two-sided stopping-domain exterior sigma-field condition. -/
theorem rescaledBrownianMelon_finite_stopping_gibbs {ι : Type*} [Fintype ι]
    (N : ℕ) (I : Finset (Fin (N + 1))) {A B : ℝ}
    (L R : ι → ℝ) (hAL : ∀ i, A ≤ L i) (hLR : ∀ i, L i < R i)
    (hRB : ∀ i, R i ≤ B)
    (hA : 0 < rescaledMelonTime ⟨N + 1, by omega⟩ A)
    (choice : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → ι)
    (D : ∀ i, Set (RescaledMelonSubwindowObservation I A B (L i) (R i)))
    (hD : ∀ i, MeasurableSet (D i))
    (hchoice : ∀ i, {X | choice X = i} =
      rescaledMelonSubwindowObserve I A B (L i) (R i) ⁻¹' D i) :
    let P : Measure (Fin (N + 1) → C(Set.Icc A B, ℝ)) :=
      (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).toMeasure.map
        (rescaledMelonNormalizedWindow A B)
    ∃ K : ∀ i, Kernel (RescaledMelonSubwindowObservation I A B (L i) (R i))
        ({j // j ∈ I} → C(Set.Icc (L i) (R i), ℝ)),
      (∀ i, IsMarkovKernel (K i)) ∧
      (∀ i, ∀ᵐ o ∂(P.map (rescaledMelonSubwindowObserve I A B (L i) (R i))).restrict (D i),
        let G := Measure.pi fun j =>
          (brownianBridgeLaw (hLR i)
            (o.1 j ⟨L i, Or.inl le_rfl, hAL i, (hLR i).le.trans (hRB i)⟩)
            (o.1 j ⟨R i, Or.inr le_rfl, (hAL i).trans (hLR i).le, hRB i⟩)
            standardWienerPathLaw : Measure C(Set.Icc (L i) (R i), ℝ))
        let E := {z | rescaledMelonSubwindowBoundaryOrder (hAL i) (hRB i) o z}
        0 < G E ∧ K i o = (G E)⁻¹ • G.restrict E) ∧
      (∀ i, (P.restrict {X | choice X = i}).map
        (fun X => (rescaledMelonSubwindowObserve I A B (L i) (R i) X,
          rescaledMelonSubwindowSegment I (hAL i) (hRB i) X)) =
        ((P.map (rescaledMelonSubwindowObserve I A B (L i) (R i))).restrict (D i)) ⊗ₘ K i) ∧
      (∀ (f : ∀ i, RescaledMelonSubwindowObservation I A B (L i) (R i) ×
          ({j // j ∈ I} → C(Set.Icc (L i) (R i), ℝ)) → ℝ≥0∞),
        (∀ i, Measurable (f i)) →
        ∑ i, ∫⁻ X in {X | choice X = i},
          f i (rescaledMelonSubwindowObserve I A B (L i) (R i) X,
            rescaledMelonSubwindowSegment I (hAL i) (hRB i) X) ∂P =
        ∑ i, ∫⁻ o, ∫⁻ z, f i (o, z) ∂K i o
          ∂(P.map (rescaledMelonSubwindowObserve I A B (L i) (R i))).restrict (D i)) := by
  classical
  intro P
  -- Apply the deterministic law on each exterior-measurable selection event.
  have hex i := rescaledBrownianMelon_subwindow_block_gibbs_restrict N I
    (hAL i) (hLR i) (hRB i) hA (D i) (hD i)
  choose K hK hmass hjoint using hex
  refine ⟨K, hK, hmass, ?_, ?_⟩
  · intro i
    rw [hchoice i]
    exact hjoint i
  · intro f hf
    apply Finset.sum_congr rfl
    intro i _
    let : IsMarkovKernel (K i) := hK i
    let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
      (measurable_rescaledMelonNormalizedWindow A B).aemeasurable).2
        (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).prop
    let : IsProbabilityMeasure (P.map (rescaledMelonSubwindowObserve I A B (L i) (R i))) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_rescaledMelonSubwindowObserve I A B (L i) (R i)).aemeasurable).2 inferInstance
    have hobs := (measurable_rescaledMelonSubwindowObserve I A B (L i) (R i)).prodMk
      (measurable_rescaledMelonSubwindowSegment I (hAL i) (hRB i))
    -- Change variables to the restricted joint law and disintegrate it.
    rw [← lintegral_map (hf i) hobs, hchoice i, hjoint i,
      Measure.lintegral_compProd (hf i)]

/-- The finite resampling decomposition also holds for bounded real-valued
exterior–interior tests, with the integrability needed for the iterated
expectations recorded explicitly. Source: Corwin–Hammond, Section 6, (57),
using `rescaledBrownianMelon_finite_stopping_gibbs`. -/
theorem rescaledBrownianMelon_finite_stopping_gibbs_integral
    {ι : Type*} [Fintype ι] (N : ℕ) (I : Finset (Fin (N + 1)))
    {A B : ℝ} (L R : ι → ℝ) (hAL : ∀ i, A ≤ L i)
    (hLR : ∀ i, L i < R i) (hRB : ∀ i, R i ≤ B)
    (hA : 0 < rescaledMelonTime ⟨N + 1, by omega⟩ A)
    (choice : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → ι)
    (D : ∀ i, Set (RescaledMelonSubwindowObservation I A B (L i) (R i)))
    (hD : ∀ i, MeasurableSet (D i))
    (hchoice : ∀ i, {X | choice X = i} =
      rescaledMelonSubwindowObserve I A B (L i) (R i) ⁻¹' D i) :
    let P : Measure (Fin (N + 1) → C(Set.Icc A B, ℝ)) :=
      (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).toMeasure.map
        (rescaledMelonNormalizedWindow A B)
    ∃ K : ∀ i, Kernel (RescaledMelonSubwindowObservation I A B (L i) (R i))
        ({j // j ∈ I} → C(Set.Icc (L i) (R i), ℝ)),
      (∀ i, IsMarkovKernel (K i)) ∧
      (∀ i, ∀ᵐ o ∂(P.map (rescaledMelonSubwindowObserve I A B (L i) (R i))).restrict (D i),
        let G := Measure.pi fun j =>
          (brownianBridgeLaw (hLR i)
            (o.1 j ⟨L i, Or.inl le_rfl, hAL i, (hLR i).le.trans (hRB i)⟩)
            (o.1 j ⟨R i, Or.inr le_rfl, (hAL i).trans (hLR i).le, hRB i⟩)
            standardWienerPathLaw : Measure C(Set.Icc (L i) (R i), ℝ))
        let E := {z | rescaledMelonSubwindowBoundaryOrder (hAL i) (hRB i) o z}
        0 < G E ∧ K i o = (G E)⁻¹ • G.restrict E) ∧
      (∀ i, (P.restrict {X | choice X = i}).map
        (fun X => (rescaledMelonSubwindowObserve I A B (L i) (R i) X,
          rescaledMelonSubwindowSegment I (hAL i) (hRB i) X)) =
        ((P.map (rescaledMelonSubwindowObserve I A B (L i) (R i))).restrict (D i)) ⊗ₘ K i) ∧
      (∀ (f : ∀ i, RescaledMelonSubwindowObservation I A B (L i) (R i) ×
          ({j // j ∈ I} → C(Set.Icc (L i) (R i), ℝ)) → ℝ),
        (∀ i, Measurable (f i)) →
        (C : ℝ) → 0 ≤ C → (∀ i p, ‖f i p‖ ≤ C) →
        (∀ i, Integrable (fun X => f i
          (rescaledMelonSubwindowObserve I A B (L i) (R i) X,
           rescaledMelonSubwindowSegment I (hAL i) (hRB i) X))
          (P.restrict {X | choice X = i})) ∧
        (∀ i, Integrable (fun p => f i p)
          (((P.map (rescaledMelonSubwindowObserve I A B (L i) (R i))).restrict (D i)) ⊗ₘ K i)) ∧
        (∀ i, ∀ᵐ o ∂(P.map (rescaledMelonSubwindowObserve I A B (L i) (R i))).restrict (D i),
          Integrable (fun z => f i (o, z)) (K i o)) ∧
        (∀ i, Integrable (fun o => ∫ z, f i (o, z) ∂K i o)
          ((P.map (rescaledMelonSubwindowObserve I A B (L i) (R i))).restrict (D i))) ∧
        ∑ i, ∫ X, f i (rescaledMelonSubwindowObserve I A B (L i) (R i) X,
          rescaledMelonSubwindowSegment I (hAL i) (hRB i) X) ∂(P.restrict {X | choice X = i}) =
        ∑ i, ∫ o, ∫ z, f i (o, z) ∂K i o
          ∂(P.map (rescaledMelonSubwindowObserve I A B (L i) (R i))).restrict (D i)) := by
  classical
  intro P
  obtain ⟨K, hK, hmass, hjoint, _⟩ := rescaledBrownianMelon_finite_stopping_gibbs
    N I L R hAL hLR hRB hA choice D hD hchoice
  refine ⟨K, hK, hmass, hjoint, ?_⟩
  intro f hf C hC hb
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    (measurable_rescaledMelonNormalizedWindow A B).aemeasurable).2
      (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).prop
  have hleft i : Integrable (fun X => f i
      (rescaledMelonSubwindowObserve I A B (L i) (R i) X,
       rescaledMelonSubwindowSegment I (hAL i) (hRB i) X))
      (P.restrict {X | choice X = i}) := by
    -- Boundedness by C and measurability give integrability on the restricted probability law.
    apply (integrable_const C).mono'
    · exact (hf i).aestronglyMeasurable.comp_aemeasurable
        ((measurable_rescaledMelonSubwindowObserve I A B (L i) (R i)).prodMk
          (measurable_rescaledMelonSubwindowSegment I (hAL i) (hRB i))).aemeasurable
    · exact ae_of_all _ (fun X => by
        simpa [Real.norm_eq_abs, abs_of_nonneg hC] using
          hb i (rescaledMelonSubwindowObserve I A B (L i) (R i) X,
            rescaledMelonSubwindowSegment I (hAL i) (hRB i) X))
  have hright i : Integrable (fun p => f i p)
      (((P.map (rescaledMelonSubwindowObserve I A B (L i) (R i))).restrict (D i)) ⊗ₘ K i) := by
    -- The restricted joint law is finite because it equals the image of the finite selection law.
    let : IsMarkovKernel (K i) := hK i
    have hfin : IsFiniteMeasure
        (((P.map (rescaledMelonSubwindowObserve I A B (L i) (R i))).restrict (D i)) ⊗ₘ K i) := by
      rw [← hjoint i]
      infer_instance
    let : IsFiniteMeasure
        (((P.map (rescaledMelonSubwindowObserve I A B (L i) (R i))).restrict (D i)) ⊗ₘ K i) := hfin
    apply (integrable_const C).mono'
    · exact (hf i).aestronglyMeasurable
    · exact ae_of_all _ (fun p => by
        simpa [Real.norm_eq_abs, abs_of_nonneg hC] using hb i p)
  have hsections i : ∀ᵐ o ∂(P.map (rescaledMelonSubwindowObserve I A B (L i) (R i))).restrict (D i),
      Integrable (fun z => f i (o, z)) (K i o) := by
    -- The compProd characterization extracts integrability of almost every section.
    exact ((integrable_compProd_iff (hright i).aestronglyMeasurable).mp (hright i)).1
  have houter i : Integrable (fun o => ∫ z, f i (o, z) ∂K i o)
      ((P.map (rescaledMelonSubwindowObserve I A B (L i) (R i))).restrict (D i)) := by
    -- Fubini's integrability conclusion applies to the kernel expectation itself.
    exact (hright i).integral_compProd
  refine ⟨hleft, hright, hsections, houter, ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  let : IsMarkovKernel (K i) := hK i
  let O := rescaledMelonSubwindowObserve I A B (L i) (R i)
  let U := rescaledMelonSubwindowSegment I (hAL i) (hRB i)
  have hobs : Measurable (fun X => (O X, U X)) :=
    (measurable_rescaledMelonSubwindowObserve I A B (L i) (R i)).prodMk
      (measurable_rescaledMelonSubwindowSegment I (hAL i) (hRB i))
  -- Identify the integral on the selection atom with its restricted joint law.
  rw [← integral_map hobs.aemeasurable (hf i).aestronglyMeasurable, hjoint i]
  -- Integrate the composition product in exterior-then-interior order.
  exact Measure.integral_compProd (hright i)

end PathLaws.DL
