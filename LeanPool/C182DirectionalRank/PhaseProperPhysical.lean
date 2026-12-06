/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.PhaseTraceReadback
import LeanPool.C182DirectionalRank.PhaseNativeComparison

/-! Equality of proper-mask holes on the physical laws of two unit phases. -/

@[expose] public section
noncomputable section

open MeasureTheory C182TriadOp U22V
open C182Joint (Config)
open scoped ENNReal

namespace C182FiniteTag

/-- At any positive radius the two phase settings admit physical laws on the
same marked configuration space. The same masks give identical proper holes. -/
theorem actual_proper_phase_masks_at_positive_radius
    {d : ℕ} (hd : 0 < d) (z z' : ℂ) (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1)
    (Ω : Fin 3 → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (ab : Bornology.IsBounded A)
    (R : ℝ) (hR : 0 < R) :
    let S : Finset (Fin 3) := Finset.univ
    ∃ P Q : Measure (Config (ProbePoint d S)),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      (∀ U ⊆ S, 0 < commonMaskedHole P U ∧ commonMaskedHole P U =
        ∑' n, (-1 : ℝ)^n * modeCoefficient (unitPhaseTag z) U Ω A R n) ∧
      (∀ U ⊆ S, 0 < commonMaskedHole Q U ∧ commonMaskedHole Q U =
        ∑' n, (-1 : ℝ)^n * modeCoefficient (unitPhaseTag z') U Ω A R n) ∧
      (∀ U : Finset (Fin 3), U ≠ S → commonMaskedHole P U = commonMaskedHole Q U) := by
  classical
  intro S
  obtain ⟨J, e, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H2 (probeMeasure S Ω))
  obtain ⟨P, hP, hMasksP, _⟩ :=
    actual_common_masked_logDefect_trace hd (unitPhaseTag z) (native_unitPhaseTag_norm z hz)
      S Ω A meas bound sep hA ma ab R hR e
  obtain ⟨Q, hQ, hMasksQ, _⟩ :=
    actual_common_masked_logDefect_trace hd (unitPhaseTag z') (native_unitPhaseTag_norm z' hz')
      S Ω A meas bound sep hA ma ab R hR e
  exact ⟨P, Q, hP, hQ, hMasksP, hMasksQ,
    fun U hU => actual_proper_unitPhase_mask_eq z z' hz hz' Ω A R P Q hMasksP hMasksQ U hU⟩

end C182FiniteTag
