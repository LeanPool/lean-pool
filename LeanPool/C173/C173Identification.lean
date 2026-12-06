/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173PalomarModel
public import LeanPool.C173.C173PhysicalObservation
public import LeanPool.C173.C173ObservationToGibbs
public import LeanPool.C173.C173SharedStrength
public import LeanPool.C173.C173JointWords
public import LeanPool.C173.C173WordRelabel

/-! Identification of the literal quartic diffusion from its unweighted scalar observation. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set C173CollectiveCommutator

namespace C173

open ObservedWords SharedCalibration SmallBall

/-- The fixed finite operator-word expectations are the same in both printed physical
models when their scalar observation laws agree on a positive interval. -/
theorem wordExpectations_of_sameQuarticObservationLaws {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {n m : ℕ}
    {g h : Fin n → ℝ} {g' h' : Fin m → ℝ} {K : Fin n → Fin n → ℝ} {K' : Fin m → Fin m → ℝ}
    {T T' H : ℝ} (hg : ∀ i, 0 < g i) (hg' : ∀ i, 0 < g' i)
    (hT : 0 < T) (hT' : 0 < T') (hH : 0 < H)
    (P : GibbsQuarticPath μ K g h T) (Q : GibbsQuarticPath ν K' g' h' T')
    (hLaw : SameFiniteLawsOn μ ν (fun t w ↦ scalarReadout (P.state t w))
      (fun t w ↦ scalarReadout (Q.state t w)) (Icc 0 H)) :
    ∀ w, gibbsWordExpectation g h K T w = gibbsWordExpectation g' h' K' T' w := by
  apply ObservationToGibbs.gibbsWordExpectation_eq_of_sameFiniteLaws g h K g' h' K' hg hg'
    hT hT' hH P.state_initial Q.state_initial hLaw
  · intro powers
    exact ⟨1, zero_lt_one, P.hasWeightedGenerator hg hT powers 1⟩
  · intro powers
    exact ⟨1, zero_lt_one, Q.hasWeightedGenerator hg' hT' powers 1⟩

/-- Theorem 1, forward direction. The printed Gibbs-started quartic diffusion has
no ambiguity in dimension or temperature, and only one common coordinate
relabeling of the quartic strengths, total quadratic matrix, and field. -/
theorem identify_quarticDiffusion_of_sameScalarLaws {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    {g h : Fin n → ℝ} {g' h' : Fin m → ℝ} {K : Fin n → Fin n → ℝ} {K' : Fin m → Fin m → ℝ}
    {T T' H : ℝ} (hg : ∀ i, 0 < g i) (hg' : ∀ i, 0 < g' i)
    (hK : ∀ i j, K i j = K j i) (hK' : ∀ i j, K' i j = K' j i)
    (hT : 0 < T) (hT' : 0 < T') (hH : 0 < H)
    (P : GibbsQuarticPath μ K g h T) (Q : GibbsQuarticPath ν K' g' h' T')
    (hLaw : SameFiniteLawsOn μ ν (fun t w ↦ scalarReadout (P.state t w))
      (fun t w ↦ scalarReadout (Q.state t w)) (Icc 0 H)) :
    n = m ∧ T = T' ∧ ∃ e : Fin n ≃ Fin m,
      (∀ i, g' (e i) = g i) ∧ (∀ i j, K' (e i) (e j) = K i j) ∧ (∀ i, h' (e i) = h i) := by
  have hWords := wordExpectations_of_sameQuarticObservationLaws hg hg' hT hT' hH P Q hLaw
  obtain ⟨hdim, htemp, _, _⟩ := calibration_of_sharedWordExpectations hn hm g h g' h' K K'
    hg hg' hK hK' hT hT' hWords
  subst m
  subst T'
  obtain ⟨σ, hs⟩ :=
    strengthAlignment_of_sharedWordExpectations g h g' h' K K' hK hK' hg hg' hT hWords
  let K₂ (i j : Fin n) := K' (σ i) (σ j)
  let h₂ (i : Fin n) := h' (σ i)
  have hg₂ : g' ∘ σ = g := funext hs
  have hK₂ (i j : Fin n) : K₂ i j = K₂ j i := hK' (σ i) (σ j)
  have hWord₂ (w : C173OperatorWords.ObservablePolynomial) :
      gibbsWordExpectation g h K T w = gibbsWordExpectation g h₂ K₂ T w := by
    have he := Relabel.gibbsWordExpectation_relabel σ g' h' K' T w
    rw [hg₂] at he
    exact (hWords w).trans he.symm
  have hShift : extractedShift g K T = extractedShift g K₂ T :=
    (calibration_of_sharedWordExpectations hn hn g h g h₂ K K₂ hg hg hK hK₂ hT hT hWord₂).2.2.1
  obtain ⟨_, τ, hτg, hτK, hτh⟩ :=
    JointWords.jointPermutation_of_sharedWordExpectations g h h₂ K K₂ hg hT hK hK₂ hShift hWord₂
  refine ⟨rfl, rfl, τ.symm.trans σ, ?_, ?_, ?_⟩
  · intro i
    change g' (σ (τ.symm i)) = g i
    rw [hs]
    simpa only [Equiv.apply_symm_apply] using (hτg (τ.symm i)).symm
  · intro i j
    change K₂ (τ.symm i) (τ.symm j) = K i j
    simpa only [Equiv.apply_symm_apply] using hτK (τ.symm i) (τ.symm j)
  · intro i
    change h₂ (τ.symm i) = h i
    simpa only [Equiv.apply_symm_apply] using hτh (τ.symm i)

/-- Stationarity makes every positive observed interval equivalent to one starting at zero. -/
theorem stationary_sameLaws_translate {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {Y : ℝ → Ω → ℝ} {Y' : ℝ → Ω' → ℝ}
    (hY : StationaryObservation μ Y) (hY' : StationaryObservation ν Y')
    {a b : ℝ} (ha : 0 ≤ a)
    (hLaw : SameFiniteLawsOn μ ν Y Y' (Icc a b)) :
    SameFiniteLawsOn μ ν Y Y' (Icc 0 (b-a)) := by
  intro n ts hts
  have hpos (i : Fin n) : ts i ∈ Ici (0 : ℝ) := (hts i).1
  have hshift (i : Fin n) : ts i + a ∈ Icc a b := by
    refine ⟨le_add_of_nonneg_left (hts i).1, ?_⟩
    linarith [(hts i).2]
  obtain ⟨ℓ, hμ, hν⟩ := hLaw n (fun i ↦ ts i + a) hshift
  obtain ⟨ℓ₁, hμ₁, hμ₀⟩ := hY a ha n ts hpos
  obtain ⟨ℓ₂, hν₂, hν₀⟩ := hY' a ha n ts hpos
  have he₁ : ℓ₁ = ℓ := hμ₁.map_eq.symm.trans hμ.map_eq
  have he₂ : ℓ₂ = ℓ := hν₂.map_eq.symm.trans hν.map_eq
  exact ⟨ℓ, he₁ ▸ hμ₀, he₂ ▸ hν₀⟩

/-- Theorem 1, forward direction on any interval of positive length of the stationary readout. -/
theorem identify_quarticDiffusion_of_sameStationaryIntervalLaws {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    {g h : Fin n → ℝ} {g' h' : Fin m → ℝ} {K : Fin n → Fin n → ℝ} {K' : Fin m → Fin m → ℝ}
    {T T' a b : ℝ} (hg : ∀ i, 0 < g i) (hg' : ∀ i, 0 < g' i)
    (hK : ∀ i j, K i j = K j i) (hK' : ∀ i j, K' i j = K' j i)
    (hT : 0 < T) (hT' : 0 < T') (ha : 0 ≤ a) (hab : a < b)
    (P : GibbsQuarticPath μ K g h T) (Q : GibbsQuarticPath ν K' g' h' T')
    (hP : StationaryObservation μ (fun t w ↦ scalarReadout (P.state t w)))
    (hQ : StationaryObservation ν (fun t w ↦ scalarReadout (Q.state t w)))
    (hLaw : SameFiniteLawsOn μ ν (fun t w ↦ scalarReadout (P.state t w))
      (fun t w ↦ scalarReadout (Q.state t w)) (Icc a b)) :
    n = m ∧ T = T' ∧ ∃ e : Fin n ≃ Fin m,
      (∀ i, g' (e i) = g i) ∧ (∀ i j, K' (e i) (e j) = K i j) ∧ (∀ i, h' (e i) = h i) :=
  identify_quarticDiffusion_of_sameScalarLaws hn hm hg hg' hK hK' hT hT'
    (sub_pos.mpr hab) P Q (stationary_sameLaws_translate hP hQ ha hLaw)

end C173
