/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call32FourGraphs

/-! Exhaustive compressed certificate for the native Rook/Shrikhande graph pair. -/

@[expose] public section
namespace C173.Call32

open C173.Call05 (rookAdj shrikhandeAdj spectral_inputs)

private theorem fast_contrast_000 : ∀ (d e f : Bool),
    homFourFast rookAdj (false, false, false, d, e, f) =
      homFourFast shrikhandeAdj (false, false, false, d, e, f) +
      (if (false, false, false, d, e, f) = fullMask then 192 else 0) := by
  decide +kernel

private theorem fast_contrast_001 : ∀ (d e f : Bool),
    homFourFast rookAdj (false, false, true, d, e, f) =
      homFourFast shrikhandeAdj (false, false, true, d, e, f) +
      (if (false, false, true, d, e, f) = fullMask then 192 else 0) := by
  decide +kernel

private theorem fast_contrast_010 : ∀ (d e f : Bool),
    homFourFast rookAdj (false, true, false, d, e, f) =
      homFourFast shrikhandeAdj (false, true, false, d, e, f) +
      (if (false, true, false, d, e, f) = fullMask then 192 else 0) := by
  decide +kernel

private theorem fast_contrast_011 : ∀ (d e f : Bool),
    homFourFast rookAdj (false, true, true, d, e, f) =
      homFourFast shrikhandeAdj (false, true, true, d, e, f) +
      (if (false, true, true, d, e, f) = fullMask then 192 else 0) := by
  decide +kernel

private theorem fast_contrast_100 : ∀ (d e f : Bool),
    homFourFast rookAdj (true, false, false, d, e, f) =
      homFourFast shrikhandeAdj (true, false, false, d, e, f) +
      (if (true, false, false, d, e, f) = fullMask then 192 else 0) := by
  decide +kernel

private theorem fast_contrast_101 : ∀ (d e f : Bool),
    homFourFast rookAdj (true, false, true, d, e, f) =
      homFourFast shrikhandeAdj (true, false, true, d, e, f) +
      (if (true, false, true, d, e, f) = fullMask then 192 else 0) := by
  decide +kernel

private theorem fast_contrast_110 : ∀ (d e f : Bool),
    homFourFast rookAdj (true, true, false, d, e, f) =
      homFourFast shrikhandeAdj (true, true, false, d, e, f) +
      (if (true, true, false, d, e, f) = fullMask then 192 else 0) := by
  decide +kernel

private theorem fast_contrast_111 : ∀ (d e f : Bool),
    homFourFast rookAdj (true, true, true, d, e, f) =
      homFourFast shrikhandeAdj (true, true, true, d, e, f) +
      (if (true, true, true, d, e, f) = fullMask then 192 else 0) := by
  decide +kernel

private theorem fast_contrast (mask : Mask) :
    homFourFast rookAdj mask = homFourFast shrikhandeAdj mask +
      (if mask = fullMask then 192 else 0) := by
  obtain ⟨a, b, c, d, e, f⟩ := mask
  cases a <;> cases b <;> cases c
  · exact fast_contrast_000 d e f
  · exact fast_contrast_001 d e f
  · exact fast_contrast_010 d e f
  · exact fast_contrast_011 d e f
  · exact fast_contrast_100 d e f
  · exact fast_contrast_101 d e f
  · exact fast_contrast_110 d e f
  · exact fast_contrast_111 d e f

/-- Exact exhaustive native graph selection: all non-complete four-slot
patterns cancel and the complete one has ordered-count contrast 192. -/
theorem hom_four_native_contrast (mask : Mask) :
    homFour rookAdj mask = homFour shrikhandeAdj mask +
      (if mask = fullMask then 192 else 0) := by
  rw [← homFourFast_exact rookAdj spectral_inputs.1, ← homFourFast_exact shrikhandeAdj spectral_inputs.2]
  exact fast_contrast mask

end C173.Call32
