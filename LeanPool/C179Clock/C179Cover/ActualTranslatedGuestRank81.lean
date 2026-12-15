/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.CalibratedWordRank81
public import LeanPool.C179Clock.C179Cover.NativeGuestWordSpan

/-! Appendix E: Actual Translated Guest Rank81. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane Set Module A62U5.Deck C179Cover.CalibratedAcquisition
open scoped MatrixGroups UpperHalfPlane

theorem actual_translated_guest_rank81
    (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    (u v u' v₀ : ℍ) {D : ℝ} (hD : DiamLe Λ D) (h0 : 0 ≤ D) (t : Λ)
    (hPatch : ∀ g ∈ wordBall (alphabet Λ v₀ D) 85,
      ∃ a : Γ, dist u' ((g * t) • v₀) = dist u (a • v)) :
    FiniteDimensional (actualHostField Γ) (nativeGuestWordSpan Γ Λ v₀ D 81) ∧
      finrank (actualHostField Γ) (nativeGuestWordSpan Γ Λ v₀ D 81) ≤ 81 := by
  obtain ⟨h,k,hh,hk,_,_,hr,hc⟩ :=
    original_guest_depth_two_word_bases_with_center Λ hD h0 u' v₀ (t • v₀)
  exact calibrated_original_guest_word_rank81 Γ Λ u v u' v₀ (alphabet Λ v₀ D) t hPatch h k
    hh hk hr hc

end C179Cover
