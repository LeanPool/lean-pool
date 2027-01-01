/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Landau.NativeBand

/-! # Uniform receiver comparisons on the fixed critical medium

Unlike the prepared resolved family, these theorems use exactly one occupied
critical background. The full-axis negative witness is shared by all receiver
speeds above a chosen positive floor. The theorems do not infer radiation,
drag, or stability from this spectral sign. -/

@[expose] public section
namespace C19Landau

open C19Bogoliubov C19Jeans LeanDirac C19Core.CoarseGraining Filter Set
open scoped Topology
noncomputable section

/-- Exact critical-medium moving phase rate for a native axis mode. -/
def criticalReceiverRate (v : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  measuredFrequency (periodicSymbol n) s - v*pitch n

/-- Its dependence on receiver speed is exact and linear on every grid. -/
theorem critical_receiver_rate_difference (v₁ v₂ : ℝ) (n : ℕ) (s : ℝ) :
    criticalReceiverRate v₂ n s - criticalReceiverRate v₁ n s =
      -(v₂-v₁)*pitch n := by
  unfold criticalReceiverRate
  ring

/-- For the same mode, a faster receiver measures a strictly lower signed
phase rate. No second medium or mode is selected. -/
theorem critical_receiver_strictAnti (n : ℕ) (s : ℝ) :
    StrictAnti (fun v => criticalReceiverRate v n s) := by
  intro v₁ v₂ hv
  have hp := pitch_pos n
  have he := critical_receiver_rate_difference v₁ v₂ n s
  nlinarith

/-- A strict negative signal on the fixed medium persists for every faster
receiver using the identical native two-field mode. -/
theorem critical_negative_persists {v₁ v₂ : ℝ} (hv : v₁ ≤ v₂)
    (n : ℕ) (s : ℝ)
    (hneg : criticalReceiverRate v₁ n s < 0) :
    criticalReceiverRate v₂ n s < 0 := by
  rcases hv.eq_or_lt with heq | hlt
  · simpa [heq] using hneg
  · exact lt_trans (critical_receiver_strictAnti n s hlt) hneg

/-- A strict positive signal persists for every slower receiver. -/
theorem critical_positive_persists {v₁ v₂ : ℝ} (hv : v₁ ≤ v₂)
    (n : ℕ) (s : ℝ)
    (hpos : 0 < criticalReceiverRate v₂ n s) :
    0 < criticalReceiverRate v₁ n s := by
  rcases hv.eq_or_lt with heq | hlt
  · simpa [heq] using hpos
  · exact lt_trans hpos (critical_receiver_strictAnti n s hlt)

/-- For any positive speed floor, sufficiently large boxes contain a
single exact live mode whose phase rate is negative for *every* receiver at
or above that floor. The universal speed quantifier is inside the mode
witness; it does not pick a different mode for each receiver. -/
theorem critical_one_mode_all_faster {v₀ : ℝ} (hv₀ : 0 < v₀) :
    ∀ᶠ n in atTop, ∃ s u,
      0 < s ∧
      LiveSound (periodicC19Geometry (n+3)) (axisRipple (n+3) 1) 0
        (criticalDensity 0) (periodicSymbol n) s u ∧
      ∀ v : ℝ, v₀ ≤ v → criticalReceiverRate v n s < 0 := by
  filter_upwards [critical_live_modes_arbitrarily_slow_speed hv₀] with n hn
  obtain ⟨s,u,hs,hu,hslow⟩ := hn
  refine ⟨s,u,hs,hu,?_⟩
  intro v hv
  have hneg : criticalReceiverRate v₀ n s < 0 := by
    unfold criticalReceiverRate
    exact sub_neg.mpr ((div_lt_iff₀ (pitch_pos n)).mp hslow)
  exact critical_negative_persists hv n s hneg

/-- The same finite-box witness works uniformly for every receiver speed
inside a closed interval whose lower endpoint is positive. -/
theorem critical_one_mode_closed_receiver_band {v₀ v₁ : ℝ}
    (hv₀ : 0 < v₀) :
    ∀ᶠ n in atTop, ∃ s u,
      0 < s ∧
      LiveSound (periodicC19Geometry (n+3)) (axisRipple (n+3) 1) 0
        (criticalDensity 0) (periodicSymbol n) s u ∧
      ∀ v ∈ Set.Icc v₀ v₁, criticalReceiverRate v n s < 0 := by
  filter_upwards [critical_one_mode_all_faster hv₀] with n hn
  obtain ⟨s,u,hs,hu,hall⟩ := hn
  refine ⟨s,u,hs,hu,?_⟩
  intro v hv
  exact hall v hv.1

/-- The fixed critical medium has no strictly positive spectral speed
threshold: for every proposed positive threshold there are exact modes
below it on all sufficiently large boxes. -/
theorem critical_no_positive_lower_threshold {v : ℝ} (hv : 0 < v) :
    ¬ (∀ᶠ n in atTop, ∀ s u,
      0 < s →
      LiveSound (periodicC19Geometry (n+3)) (axisRipple (n+3) 1) 0
        (criticalDensity 0) (periodicSymbol n) s u →
      v ≤ measuredFrequency (periodicSymbol n) s / pitch n) := by
  intro hbound
  have hw := critical_live_modes_arbitrarily_slow_speed hv
  have hboth := hbound.and hw
  obtain ⟨n,hn⟩ := hboth.exists
  obtain ⟨s,u,hs,hu,hslow⟩ := hn.2
  exact (not_lt_of_ge (hn.1 s u hs hu)) hslow

/-- No positive receiver speed can be a uniform nonnegative moving-rate
certificate on the one fixed critical medium. -/
theorem critical_no_positive_receiver_certificate {v : ℝ} (hv : 0 < v) :
    ¬ (∀ᶠ n in atTop, ∀ s u,
      LiveSound (periodicC19Geometry (n+3)) (axisRipple (n+3) 1) 0
        (criticalDensity 0) (periodicSymbol n) s u →
      0 ≤ criticalReceiverRate v n s) := by
  intro hbound
  have hw := critical_any_positive_receiver_negative hv
  have hboth := hbound.and hw
  obtain ⟨n,hn⟩ := hboth.exists
  obtain ⟨s,u,hu,hneg⟩ := hn.2
  have hpos := hn.1 s u hu
  unfold criticalReceiverRate at hpos
  linarith

end
end C19Landau
