/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Landau.CriticalReceiverBand

/-! # Inverting the occupied receiver crossing

The wavelength crossing and receiver speed determine each other on the
positive resolved branch. This sharpens the existential Landau sign statement:
there is one connected negative-rate band and one connected positive-rate
band, and native modes reproduce either sign under refinement. -/

@[expose] public section
namespace C19Landau

open C19Bogoliubov C19Jeans Filter Set
open scoped Topology
noncomputable section

/-- At any positive resolved pitch, a receiver traveling at precisely the
phase speed sees zero phase rate. -/
theorem receiver_zero_at_resolved_speed {ξ : ℝ} (hξ : 0 < ξ) :
    receiverFrequency (resolvedSpeed ξ) ξ = 0 := by
  rw [receiver_frequency_factor hξ, sub_self, mul_zero]

/-- The pitch is recovered exactly from its action-derived phase speed. -/
theorem crossing_resolved_speed {ξ : ℝ} (hξ : 0 < ξ) :
    receiverCrossing (resolvedSpeed ξ) = ξ := by
  exact (receiver_zero_unique (resolved_speed_strict hξ) hξ
    (receiver_zero_at_resolved_speed hξ)).symm

/-- Higher receiver speeds move the zero-rate crossing to strictly higher
positive resolved pitch. -/
theorem receiver_crossing_strictMono_on :
    StrictMonoOn receiverCrossing (Ioi criticalSpeed) := by
  intro v₁ hv₁ v₂ hv₂ h12
  have h1 : criticalSpeed < v₁ := hv₁
  have h2 : criticalSpeed < v₂ := hv₂
  have hp1 := receiver_crossing_positive h1
  have hp2 := receiver_crossing_positive h2
  by_contra hnot
  have hle : receiverCrossing v₂ ≤ receiverCrossing v₁ := le_of_not_gt hnot
  rcases hle.eq_or_lt with heq | hlt
  · have hs1 := resolved_speed_at_crossing h1
    have hs2 := resolved_speed_at_crossing h2
    rw [heq] at hs2
    linarith
  · have hs := resolved_speed_strictMono_on hp2 hp1 hlt
    rw [resolved_speed_at_crossing h1, resolved_speed_at_crossing h2] at hs
    linarith

/-- The crossing is injective on supercritical receiver speeds. -/
theorem receiver_crossing_injective_on :
    Set.InjOn receiverCrossing (Ioi criticalSpeed) :=
  receiver_crossing_strictMono_on.injOn

/-- A resolved pitch lies below the crossing exactly when its own phase
speed lies below the receiver speed. This identifies the entire negative
rate band without searching over wavelengths. -/
theorem below_crossing_iff_speed_below {v ξ : ℝ}
    (hv : criticalSpeed < v) (hξ : 0 < ξ) :
    ξ < receiverCrossing v ↔ resolvedSpeed ξ < v := by
  constructor
  · intro hband
    rw [← resolved_speed_at_crossing hv]
    exact resolved_speed_strictMono_on hξ (receiver_crossing_positive hv) hband
  · intro hs
    by_contra hnot
    have hle : receiverCrossing v ≤ ξ := le_of_not_gt hnot
    rcases hle.eq_or_lt with heq | hlt
    · rw [← heq, resolved_speed_at_crossing hv] at hs
      exact (lt_irrefl _) hs
    · have hmore := resolved_speed_strictMono_on
        (receiver_crossing_positive hv) hξ hlt
      rw [resolved_speed_at_crossing hv] at hmore
      linarith

/-- Similarly, pitches above the crossing are precisely those faster than
the receiver in the action-derived phase-speed readout. -/
theorem above_crossing_iff_speed_above {v ξ : ℝ}
    (hv : criticalSpeed < v) (hξ : 0 < ξ) :
    receiverCrossing v < ξ ↔ v < resolvedSpeed ξ := by
  constructor
  · intro hband
    rw [← resolved_speed_at_crossing hv]
    exact resolved_speed_strictMono_on (receiver_crossing_positive hv) hξ hband
  · intro hs
    by_contra hnot
    have hle : ξ ≤ receiverCrossing v := le_of_not_gt hnot
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq, resolved_speed_at_crossing hv] at hs
      exact (lt_irrefl _) hs
    · have hless := resolved_speed_strictMono_on hξ
        (receiver_crossing_positive hv) hlt
      rw [resolved_speed_at_crossing hv] at hless
      linarith

/-- For a fixed supercritical receiver, a positive resolved pitch has
negative phase rate exactly when it lies below the unique crossing. -/
theorem negative_receiver_iff_below_crossing {v ξ : ℝ}
    (hv : criticalSpeed < v) (hξ : 0 < ξ) :
    receiverFrequency v ξ < 0 ↔ ξ < receiverCrossing v := by
  rw [receiver_frequency_factor hξ]
  constructor
  · intro hn
    have hs : resolvedSpeed ξ < v := by
      have : resolvedSpeed ξ-v < 0 := by nlinarith [hn]
      linarith
    exact (below_crossing_iff_speed_below hv hξ).2 hs
  · intro hb
    have hs := (below_crossing_iff_speed_below hv hξ).1 hb
    exact mul_neg_of_pos_of_neg hξ (sub_neg.mpr hs)

/-- Positive moving rate likewise characterizes the upper connected band. -/
theorem positive_receiver_iff_above_crossing {v ξ : ℝ}
    (hv : criticalSpeed < v) (hξ : 0 < ξ) :
    0 < receiverFrequency v ξ ↔ receiverCrossing v < ξ := by
  rw [receiver_frequency_factor hξ]
  constructor
  · intro hp
    have hs : v < resolvedSpeed ξ := by
      have : 0 < resolvedSpeed ξ-v := (mul_pos_iff_of_pos_left hξ).mp hp
      linarith
    exact (above_crossing_iff_speed_above hv hξ).2 hs
  · intro hb
    have hs := (above_crossing_iff_speed_above hv hξ).1 hb
    exact mul_pos hξ (sub_pos.mpr hs)

/-- The exact resolved phase-speed map and crossing map are mutual inverses
on positive pitches and supercritical receiver speeds. -/
theorem positive_branch_inverse_certificate :
    (∀ ξ : ℝ, 0 < ξ →
      receiverCrossing (resolvedSpeed ξ) = ξ) ∧
    (∀ v : ℝ, criticalSpeed < v →
      resolvedSpeed (receiverCrossing v) = v) := by
  exact ⟨fun ξ hξ => crossing_resolved_speed hξ,
    fun v hv => resolved_speed_at_crossing hv⟩

/-- The complete positive-pitch negative-rate set is exactly the open
interval from zero to the unique crossing. This is stronger than existence
of one negative-rate witness. -/
theorem negative_receiver_band_eq {v : ℝ} (hv : criticalSpeed < v) :
    {ξ : ℝ | 0 < ξ ∧ receiverFrequency v ξ < 0} =
      Set.Ioo 0 (receiverCrossing v) := by
  ext ξ
  constructor
  · intro h
    exact ⟨h.1, (negative_receiver_iff_below_crossing hv h.1).1 h.2⟩
  · intro h
    exact ⟨h.1, (negative_receiver_iff_below_crossing hv h.1).2 h.2⟩

/-- The positive-rate part of the positive-pitch spectrum is the complementary
open ray above the crossing; the zero-rate point itself belongs to neither
strict-sign band. -/
theorem positive_receiver_band_eq {v : ℝ} (hv : criticalSpeed < v) :
    {ξ : ℝ | 0 < ξ ∧ 0 < receiverFrequency v ξ} =
      Set.Ioi (receiverCrossing v) := by
  ext ξ
  constructor
  · intro h
    exact (positive_receiver_iff_above_crossing hv h.1).1 h.2
  · intro h
    have hξ : 0 < ξ := lt_trans (receiver_crossing_positive hv) h
    exact ⟨hξ, (positive_receiver_iff_above_crossing hv hξ).2 h⟩

/-- Every positive pitch has exactly one of the three receiver signs, with
the middle case confined to the unique crossing. -/
theorem receiver_band_trichotomy {v ξ : ℝ}
    (hv : criticalSpeed < v) (hξ : 0 < ξ) :
    (receiverFrequency v ξ < 0 ∧ ξ < receiverCrossing v) ∨
    (receiverFrequency v ξ = 0 ∧ ξ = receiverCrossing v) ∨
    (0 < receiverFrequency v ξ ∧ receiverCrossing v < ξ) := by
  rcases lt_trichotomy ξ (receiverCrossing v) with hlo | heq | hhi
  · exact Or.inl ⟨(negative_receiver_iff_below_crossing hv hξ).2 hlo, hlo⟩
  · subst ξ
    exact Or.inr (Or.inl ⟨receiver_zero_at_crossing hv, rfl⟩)
  · exact Or.inr (Or.inr
      ⟨(positive_receiver_iff_above_crossing hv hξ).2 hhi, hhi⟩)

end
end C19Landau
