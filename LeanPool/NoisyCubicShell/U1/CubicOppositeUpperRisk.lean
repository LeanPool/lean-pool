/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelRisk
public import LeanPool.NoisyCubicShell.U1.CubicMissingBitPanels

/-! # Cubic Opposite Upper Risk -/

@[expose] public section

namespace U1.N5
open Finset U1.Chi U1.OpenFace Submodule
noncomputable section
attribute [local instance] Classical.propDecidable

instance upperPanelDualFintype (R : ℕ) : Fintype (UpperPanelDual R) :=
  Fintype.ofFinite _

/-- The upper-panel ground character, heat word, and detector flags. -/
abbrev UpperPanelLatent (R : ℕ) :=
  UpperPanelDual R × ((OppositePanelIndex R → Bit) × (OppositePanelIndex R → Bool))

/-- The normalized label at the upper-panel site, regarded as an element of its span. -/
def upperPanelLabel (R : ℕ) (i : OppositePanelIndex R) : upperPanelSpan R :=
  ⟨oppositePanelNormalizedLabel R (upperPanelSite R i.1 i.2),
    subset_span (Set.mem_range_self i)⟩

/-- Product mass of the selected upper-panel heat word and the independent detector flags. -/
def upperPanelHeatDetectorMass (R : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ) :
    ((OppositePanelIndex R → Bit) × (OppositePanelIndex R → Bool)) → ℝ :=
  spinDataProduct
    (selectedThermalAtom u hu hs (fun i : OppositePanelIndex R => upperPanelSite R i.1 i.2))
    (physicalDetectorMass δ)

/-- The uniform upper-panel ground character sampled independently of the heat and detector
words. -/
def upperPanelMass (R : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ) :
    UpperPanelLatent R → ℝ :=
  spinDataProduct (fun _ : UpperPanelDual R => 1 / (Nat.card (UpperPanelDual R) : ℝ))
    (upperPanelHeatDetectorMass R u hu hs δ)

/-- The upper-panel reading obtained by adding the ground, heat, and detector bits at one site. -/
def upperPanelRead (R : ℕ) (z : UpperPanelLatent R) (i : OppositePanelIndex R) : Bit :=
  z.1 (upperPanelLabel R i) + z.2.1 i + detectorBit (z.2.2 i)

/-- Evaluate the upper-panel ground character on the key label. -/
def upperPanelKeyRead (R : ℕ) (z : UpperPanelLatent R) : Bit :=
  z.1 (upperPanelKey R)

theorem upperPanelMass_nonneg (R : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (z : UpperPanelLatent R) : 0 ≤ upperPanelMass R u hu hs δ z :=
  spinDataProduct_nonneg _ _ (fun _ => by positivity)
    (spinDataProduct_nonneg _ _ (selectedThermalAtom_nonneg u hu hs _)
      (physicalDetectorMass_nonneg δ hδ₀ hδ₁))
    z

theorem upperPanelUniform_total (R : ℕ) :
    (∑ _ : UpperPanelDual R, (1 : ℝ) / (Nat.card (UpperPanelDual R) : ℝ)) = 1 :=
  by
  have h : (Nat.card (UpperPanelDual R) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := UpperPanelDual R)).ne'
  rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  exact mul_one_div_cancel h

private theorem complete_sum (A : Type*) (i j : Fintype A) (f : A → ℝ) :
    @Finset.sum A ℝ _ (@univ A i) f = @Finset.sum A ℝ _ (@univ A j) f :=
  by
  refine sum_congr ?_ (fun _ _ => rfl)
  ext a
  exact ⟨fun _ => @mem_univ A j a, fun _ => @mem_univ A i a⟩

theorem upperPanelMass_total (R : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ) :
    (∑ z, upperPanelMass R u hu hs δ z) = 1 :=
  by
  let Q (i : OppositePanelIndex R) := upperPanelSite R i.1 i.2
  unfold upperPanelMass upperPanelHeatDetectorMass
  apply spinDataProduct_total _ _ (upperPanelUniform_total R)
  apply spinDataProduct_total
  · exact (complete_sum _ _ _ _).trans (selectedThermalAtom_total u hu hs Q)
  · exact
      (complete_sum _ _ _ _).trans (physicalDetectorMass_total (W := OppositePanelIndex R) δ)

private def rawUpperExtension (R : ℕ) (g : UpperPanelDual R) : RF →+ Bit :=
  let W := (Submodule.exists_isCompl (upperPanelSpan R)).choose
  (g.comp
      (((upperPanelSpan R).projectionOnto W
            (Submodule.exists_isCompl (upperPanelSpan R)).choose_spec).comp
        (oppositePanelNormalization R).toLinearMap)).toAddMonoidHom

private theorem rawUpperExtension_eval (R : ℕ) (g : UpperPanelDual R) (v : Site)
    (hv : oppositePanelNormalizedLabel R v ∈ upperPanelSpan R) :
    rawUpperExtension R g (siteM v) = g ⟨oppositePanelNormalizedLabel R v, hv⟩ :=
  by
  unfold rawUpperExtension
  dsimp only [LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply]
  change
    g
        ((upperPanelSpan R).projectionOnto _ _
          (↑(⟨oppositePanelNormalizedLabel R v, hv⟩ : upperPanelSpan R) : RF)) =
      _
  rw [Submodule.projectionOnto_apply_left]

/-- The checked missing-bit decoder estimates precisely the shared key from
this panel's actual heat marginal, actual Haar characters and detector. -/
theorem upperPanelKey_error (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ) (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1) (k : ℕ) :
    ∃ D : ℝ,
      0 < D ∧
        ∀ R : ℕ,
          ∃ decode : (OppositePanelIndex R → Bit) → Bit,
            bitRisk (upperPanelMass R u hu hs δ) (decode ∘ upperPanelRead R)
                (upperPanelKeyRead R) ≤
              D / (1 + (R : ℝ)) ^ k :=
  by
  obtain ⟨D, hD, h⟩ := missingBitObservation_polynomial u hu hs δ hδ₀ hδ₁ k
  refine ⟨D, hD, ?_⟩
  intro R
  let Q (i : OppositePanelIndex R) : Site := upperPanelSite R i.1 i.2
  have hcover (q : Site)
    (hq : missingBitNortheastSquare (missingBitUpperAnchor R) (R / 2) q) :
    ∃ i, Q (id i) = q := by
    obtain ⟨hx₀, hx₁, hy₀, hy₁, hz, _⟩ := hq
    change -(R : ℤ) ≤ q.1 at hx₀
    change q.1 ≤ -(R : ℤ) + ((R / 2 : ℕ) : ℤ) at hx₁
    change -(R : ℤ) ≤ q.2.1 at hy₀
    change q.2.1 ≤ -(R : ℤ) + ((R / 2 : ℕ) : ℤ) at hy₁
    change q.2.2 = (R : ℤ) at hz
    have hp : q ∈ {p | IsZPanelSite R (R : ℤ) p} := ⟨hx₀, by omega, hy₀, by omega, hz⟩
    rw [← range_upperPanelSite] at hp
    exact hp
  obtain ⟨d, hd⟩ := h Q id (missingBitUpperAnchor R) R hcover
  refine ⟨d, ?_⟩
  let μ := upperPanelHeatDetectorMass R u hu hs δ
  let c (g : UpperPanelDual R) : ℝ := 1 / (Nat.card (UpperPanelDual R) : ℝ)
  have hgr (g : UpperPanelDual R) :
    bitRisk μ (fun p => d (upperPanelRead R (g, p))) (fun _ => g (upperPanelKey R)) ≤
      D / (1 + (R : ℝ)) ^ k :=
    by
    have hr (p : (OppositePanelIndex R → Bit) × (OppositePanelIndex R → Bool)) :
      missingBitRead Q id (rawUpperExtension R g) p.1 p.2 = upperPanelRead R (g, p) :=
      by
      funext i
      change rawUpperExtension R g (siteM (Q i)) + p.1 i + detectorBit (p.2 i) = _
      rw [rawUpperExtension_eval R g (Q i) ((upperPanelLabel R i).property)]
      rfl
    have hk : rawUpperExtension R g (siteM (missingBitUpperAnchor R)) = g (upperPanelKey R) :=
      by
      have hh := missingBitUpperAnchor_normalizedLabel R
      have hm : oppositePanelNormalizedLabel R (missingBitUpperAnchor R) ∈ upperPanelSpan R :=
        hh.symm ▸ (upperPanelKey R).property
      rw [rawUpperExtension_eval R g _ hm]
      exact congrArg g (Subtype.ext hh)
    have h := hd (rawUpperExtension R g)
    simp only [hr, hk] at h
    exact (bitRisk_complete _ _ _ _ _ _).le.trans h
  let E (g : UpperPanelDual R)
    (p : (OppositePanelIndex R → Bit) × (OppositePanelIndex R → Bool)) :=
    d (upperPanelRead R (g, p)) ≠ g (upperPanelKey R)
  have he :
    bitRisk (upperPanelMass R u hu hs δ) (d ∘ upperPanelRead R) (upperPanelKeyRead R) =
      ∑ g,
        c g *
          bitRisk μ (fun p => d (upperPanelRead R (g, p))) (fun _ => g (upperPanelKey R)) :=
    by
    unfold bitRisk finiteEventMass upperPanelMass
    rw [Fintype.sum_prod_type (α₁ := UpperPanelDual R)]
    apply sum_congr rfl
    intro g _
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    by_cases hp : E g p <;> simp [E] at hp <;>
      simp [hp, Function.comp_apply, upperPanelKeyRead, spinDataProduct, c, μ]
  rw [he]
  calc
    _ ≤ ∑ g, c g * (D / (1 + (R : ℝ)) ^ k) :=
      sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hgr g) (by positivity)
    _ = _ := by rw [← sum_mul, upperPanelUniform_total, one_mul]

end
end U1.N5
