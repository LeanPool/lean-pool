/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSelectedHaarRisk
public import LeanPool.NoisyCubicShell.U1.CubicSelectedDetectorLower

/-! # Cubic Selected Haar Detector Lower -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Translation by the restriction of a full character preserves native finite
Haar mass. The same restricted character changes the physical center and
each observed coordinate by its original value. -/
theorem cubicSelectedHaarReadings_risk_min_lower {Z W : Type*} [Fintype Z] [Fintype W]
    [DecidableEq W] (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (Q : Z → Site) (z : Z)
    (a : W → Z) (hz : Q z = 0) (M : ℕ) (hfar : ∀ w, ¬cubicShort (3 * M) (Q z - Q (a w)))
    (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) (O : Finset Site) (hO : ∀ w, Q (a w) ∈ O)
    (ℓ : RF →ₗ[F₂] F₂) (hℓ : ℓ 1 = 1) :
    let q := Q ∘ a
    let P :=
      spinDataProduct (selectedThermalAtom u hu hs Q)
        (spinDataProduct (cubicHaarMass O) (physicalDetectorMass δ))
    let obs (p : (Z → Bit) × (CubicGroundDual O × (W → Bool))) :=
      selectedCharacterReadings q (cubicHaarExtend O) (p.1 ∘ a) p.2
    let reference (d : (W → Bit) → Bit) :=
      bitRisk P (d ∘ obs) (fun p => cubicHaarExtend O p.2.1 1)
    let physical (d : (W → Bit) → Bit) :=
      bitRisk P (d ∘ obs) (fun p => cubicHaarExtend O p.2.1 1 + p.1 z)
    let m := selectedMagnetization u hu hs
    let L := (1 - δ ^ 2) ^ (univ.filter fun w => ℓ (siteM (q w)) ≠ 0).card / 4
    ∃ rp rc : ℝ,
      IsLeast (Set.range physical) rp ∧
        IsLeast (Set.range reference) rc ∧
          L ≤ rc ∧ m * L - (629856 * u) ^ M / (1 - 629856 * u) ≤ rp - (1 - m) / 2 :=
  by
  let V := labSpan (fun p : ↥O => siteM p.val) 1
  let restricted : CubicGroundDual O := ℓ.comp V.subtype
  have hc : cubicHaarExtend O restricted 1 = 1 :=
    by
    rw [cubicHaarExtend_center]
    exact hℓ
  have ho (w : W) : cubicHaarExtend O restricted (siteM (Q (a w))) = ℓ (siteM (Q (a w))) :=
    cubicHaarExtend_subtype O restricted (labelV _ _ ⟨Q (a w), hO w⟩)
  have hshift (c : CubicGroundDual O) :
    cubicHaarExtend O (Equiv.addRight restricted c) =
      cubicHaarExtend O c + cubicHaarExtend O restricted :=
    by
    ext x
    rfl
  have h :=
    selectedCharacterReadings_risk_min_lower u hu hs Q z a hz M hfar δ h₀ h₁ (cubicHaarMass O)
      (cubicHaarMass_nonneg O) (cubicHaarMass_total O) (cubicHaarExtend O) 1
      (cubicHaarExtend O restricted) (Equiv.addRight restricted) (fun _ => rfl) hshift hc
  dsimp only at h ⊢
  simpa only [Function.comp_apply, ho] using h

end
end U1.Chi
