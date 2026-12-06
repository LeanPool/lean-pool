/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173Identification
public import LeanPool.C173.C173Converse

/-! Complete-law identification for the Gibbs-started quartic thermal network. -/

@[expose] public section

open MeasureTheory Set

namespace C173

open ObservedWords

/-- Theorem 1 for two equilibrium realizations with the usual independent initial
Gibbs draw and Brownian driver. A single coordinate equivalence aligns all the
parameters exactly when the observed laws agree on the positive interval. -/
theorem complete_law_identification {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    {g h : Fin n → ℝ} {g' h' : Fin m → ℝ} {K : Fin n → Fin n → ℝ} {K' : Fin m → Fin m → ℝ}
    {T T' a b : ℝ} (hg : ∀ i, 0 < g i) (hg' : ∀ i, 0 < g' i)
    (hK : ∀ i j, K i j = K j i) (hK' : ∀ i j, K' i j = K' j i)
    (hT : 0 < T) (hT' : 0 < T') (ha : 0 ≤ a) (hab : a < b)
    (P : GibbsQuarticPath μ K g h T) (Q : GibbsQuarticPath ν K' g' h' T')
    (hPInitial : P.InitialNoiseIndependent) (hQInitial : Q.InitialNoiseIndependent)
    (hP : StationaryObservation μ (fun t w ↦ scalarReadout (P.state t w)))
    (hQ : StationaryObservation ν (fun t w ↦ scalarReadout (Q.state t w))) :
    SameFiniteLawsOn μ ν (fun t w ↦ scalarReadout (P.state t w))
        (fun t w ↦ scalarReadout (Q.state t w)) (Icc a b) ↔
      n = m ∧ T = T' ∧ ∃ e : Fin n ≃ Fin m,
        (∀ i, g' (e i) = g i) ∧ (∀ i j, K' (e i) (e j) = K i j) ∧ (∀ i, h' (e i) = h i) := by
  constructor
  · exact identify_quarticDiffusion_of_sameStationaryIntervalLaws hn hm hg hg' hK hK'
      hT hT' ha hab P Q hP hQ
  · rintro ⟨_, hTemp, e, hge, hKe, hhe⟩
    subst T'
    have hgEq : g' = g ∘ e.symm := by
      funext i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hge (e.symm i)
    have hKEq : K' = fun i j ↦ K (e.symm i) (e.symm j) := by
      funext i j
      simpa only [Equiv.apply_symm_apply] using hKe (e.symm i) (e.symm j)
    have hhEq : h' = h ∘ e.symm := by
      funext i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hhe (e.symm i)
    subst g'
    subst K'
    subst h'
    have hb : 0 < b := ha.trans_lt hab
    have he := P.sameScalarLaws_of_common_reindex e.symm Q (fun i ↦ (hg i).le) hT hb
      hPInitial hQInitial
    intro k times ht
    exact he k times (fun i ↦ ⟨ha.trans (ht i).1, (ht i).2⟩)

end C173
