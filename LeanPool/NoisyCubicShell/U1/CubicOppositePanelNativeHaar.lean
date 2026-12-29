/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.C202AlgebraicModel
public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelHaar

/-! # Cubic Opposite Panel Native Haar -/

@[expose] public section

namespace U1.Chi
open Submodule
noncomputable section

theorem oppositePanelNativeSites_subset (R : ℕ) : oppositePanelNativeSites R ⊆ sites R :=
  by
  intro p hp
  classical
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  exact oppositePanelSite_mem_sites R i

/-- The original native observation carrier with the actual center label included. -/
abbrev OppositePanelNativeSpan (R : ℕ) :=
  labSpan (fun p : ↥(oppositePanelNativeSites R) => siteM p.val) 1

/-- The native clean dual used by the original finite Haar observation law. -/
abbrev OppositePanelNativeDual (R : ℕ) :=
  Module.Dual F₂ ↥(OppositePanelNativeSpan R)

/-- Rescaling the exact native Laurent labels by the inverse corner is invertible. -/
def oppositePanelNormalization (R : ℕ) : RF ≃ₗ[F₂] RF :=
  LinearEquiv.ofBijective (LinearMap.mulLeft F₂ (siteM (lowerPanelCorner R))⁻¹)
    ⟨fun _ _ h => mul_left_cancel₀ (inv_ne_zero (siteM_nonzero _)) h, fun p =>
      ⟨siteM (lowerPanelCorner R) * p, inv_mul_cancel_left₀ (siteM_nonzero _) p⟩⟩

theorem oppositePanelNormalization_site (R : ℕ) (p : Site) :
    oppositePanelNormalization R (siteM p) = oppositePanelNormalizedLabel R p :=
  rfl

theorem oppositePanelNormalization_center (R : ℕ) :
    oppositePanelNormalization R 1 = oppositePanelNormalizedLabel R 0 := by
  rw [← oppositePanelNormalization_site, show siteM (0 : Site) = 1 by simp [siteM]]

/-- The actual raw observation span transports onto the joint normalized span. -/
theorem oppositePanelNativeSpan_map (R : ℕ) :
    (OppositePanelNativeSpan R).map (oppositePanelNormalization R : RF →ₗ[F₂] RF) =
      lowerPanelSpan R ⊔ upperPanelSpan R :=
  by
  classical
  let T := (OppositePanelNativeSpan R).map (oppositePanelNormalization R : RF →ₗ[F₂] RF)
  have hlabel (i : OppositePanelIndex R ⊕ OppositePanelIndex R) :
    oppositePanelNormalizedLabel R (oppositePanelNativeSite R i) ∈ T :=
    by
    rw [← oppositePanelNormalization_site]
    apply mem_map_of_mem
    let p : oppositePanelNativeSites R :=
      ⟨oppositePanelNativeSite R i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    exact (labelV _ 1 p).property
  have hl : lowerPanelSpan R ≤ lowerPanelSpan R ⊔ upperPanelSpan R := le_sup_left
  have hu : upperPanelSpan R ≤ lowerPanelSpan R ⊔ upperPanelSpan R := le_sup_right
  apply le_antisymm
  · change
      (span F₂
              (insert (1 : RF)
                (Set.range (fun p : ↥(oppositePanelNativeSites R) => siteM p.val)))).map
          (oppositePanelNormalization R : RF →ₗ[F₂] RF) ≤
        _
    rw [map_span]
    apply span_le.mpr
    rintro _ ⟨q, hq, rfl⟩
    rcases Set.mem_insert_iff.mp hq with rfl | ⟨p, rfl⟩
    · rw [LinearEquiv.coe_toLinearMap, oppositePanelNormalization_center]
      exact hl (centerPanelNormalizedLabel_mem_lowerPanelSpan R)
    · have hp := p.property
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp
      change oppositePanelNormalization R (siteM p.val) ∈ _
      rw [← hi, oppositePanelNormalization_site]
      cases i with
      | inl a => exact hl (subset_span (Set.mem_range_self a))
      | inr a => exact hu (subset_span (Set.mem_range_self a))
  · apply sup_le
    · apply span_le.mpr
      rintro _ ⟨a, rfl⟩
      exact hlabel (Sum.inl a)
    · apply span_le.mpr
      rintro _ ⟨a, rfl⟩
      exact hlabel (Sum.inr a)

/-- The native observation span and the normalized joint span are linearly equivalent. -/
def oppositePanelNativeSpanEquiv (R : ℕ) :
    ↥(OppositePanelNativeSpan R) ≃ₗ[F₂] ↥(lowerPanelSpan R ⊔ upperPanelSpan R) :=
  (oppositePanelNormalization R).ofSubmodules _ _ (oppositePanelNativeSpan_map R)

theorem oppositePanelNativeSpanEquiv_val (R : ℕ) (p : OppositePanelNativeSpan R) :
    (oppositePanelNativeSpanEquiv R p : RF) = oppositePanelNormalization R p.val :=
  rfl

/-- Uniform native clean characters can be read in the normalized panel coordinates. -/
def oppositePanelNativeDualEquiv (R : ℕ) :
    OppositePanelNativeDual R ≃ₗ[F₂] OppositePanelDual R :=
  LinearEquiv.arrowCongr (oppositePanelNativeSpanEquiv R) (LinearEquiv.refl F₂ F₂)

theorem oppositePanelNativeDualEquiv_apply (R : ℕ) (l : OppositePanelNativeDual R)
    (p : OppositePanelNativeSpan R) :
    oppositePanelNativeDualEquiv R l (oppositePanelNativeSpanEquiv R p) = l p :=
  by
  change l ((oppositePanelNativeSpanEquiv R).symm (oppositePanelNativeSpanEquiv R p)) = l p
  rw [LinearEquiv.symm_apply_apply]

private theorem projectedUniform_equiv {A B C : Type*} (e : A ≃ B) (f : B → C) (y : C) :
    projectedUniform (fun a => f (e a)) y = projectedUniform f y :=
  by
  unfold projectedUniform
  change
    (Nat.card { a : A // f (e a) = y } : ℝ) / (Nat.card A : ℝ) =
      (Nat.card { b : B // f b = y } : ℝ) / (Nat.card B : ℝ)
  rw [Nat.card_congr (e.subtypeEquivOfSubtype (p := fun b => f b = y)), Nat.card_congr e]

theorem oppositePanelNativeHaar_key (R : ℕ) (b : F₂) :
    projectedUniform
        (fun l : OppositePanelNativeDual R =>
          oppositePanelNativeDualEquiv R l (oppositePanelKey R))
        b =
      1 / 2 :=
  by
  exact
    (projectedUniform_equiv (oppositePanelNativeDualEquiv R).toEquiv
          (fun l => l (oppositePanelKey R)) b).trans
      (oppositePanelHaar_key R b)

/-- The unconditioned actual native panel law has support precisely on the matching pairs. -/
theorem oppositePanelNativeHaar_pair (R : ℕ) (f : LowerPanelDual R) (g : UpperPanelDual R) :
    projectedUniform
        (fun l : OppositePanelNativeDual R =>
          oppositePanelDualRestrict R (oppositePanelNativeDualEquiv R l))
        (f, g) =
      if f (lowerPanelKey R) = g (upperPanelKey R) then
        1 / (Nat.card (OppositePanelDual R) : ℝ)
      else 0 :=
  by
  exact
    (projectedUniform_equiv (oppositePanelNativeDualEquiv R).toEquiv
          (oppositePanelDualRestrict R) (f, g)).trans
      (oppositePanelHaar_pair R f g)

/-- The actual native panel character law, conditioned on its common key, factors. -/
theorem oppositePanelNativeHaar_conditioned (R : ℕ) (b : F₂) (f : LowerPanelDual R)
    (g : UpperPanelDual R) :
    projectedUniform
        (fun l :
            { l : OppositePanelNativeDual R //
              oppositePanelNativeDualEquiv R l (oppositePanelKey R) = b } =>
          oppositePanelDualRestrict R (oppositePanelNativeDualEquiv R l.val))
        (f, g) =
      projectedUniform (Subtype.val : { l : LowerPanelDual R // l (lowerPanelKey R) = b } → _)
          f *
        projectedUniform
          (Subtype.val : { l : UpperPanelDual R // l (upperPanelKey R) = b } → _) g :=
  by
  let e :=
    (oppositePanelNativeDualEquiv R).toEquiv.subtypeEquivOfSubtype (p := fun l =>
      l (oppositePanelKey R) = b)
  exact
    (projectedUniform_equiv e (fun l => oppositePanelDualRestrict R l.val) (f, g)).trans
      (oppositePanelHaar_conditioned R b f g)

end
end U1.Chi
