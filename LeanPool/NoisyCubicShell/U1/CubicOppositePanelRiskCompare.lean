/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module
public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelExperiment

/-! # Cubic Opposite Panel Risk Compare -/

@[expose] public section

namespace U1.N5
open Finset U1.Chi U1.OpenFace Submodule
noncomputable section

private theorem oppositePanelIndependentRead_left (R : ℕ) (hR : 0 < R)
    (z : OppositePanelIndependentLatent R) (i : OppositePanelIndex R) :
    oppositePanelIndependentRead R hR z (oppositePanelSiteEquiv R hR (Sum.inl i)) =
      (oppositePanelDualRestrict R (oppositePanelNormalizedCharacter R z.2.1)).1
            (lowerPanelLabel R i) +
          z.1.1 i +
        detectorBit ((oppositePanelWordEquiv R hR Bool z.2.2).1 i) :=
  by
  let p := oppositePanelSiteEquiv R hR (Sum.inl i)
  have hp : siteM p.val ∈ OppositePanelNativeSpan R := siteM_mem_groundSpan p.property
  have hc :=
    oppositePanelNormalizedCharacter_eval R z.2.1 _ hp
      (lowerIntoPanels R (lowerPanelLabel R i)) rfl
  unfold oppositePanelIndependentRead
  rw [Equiv.symm_apply_apply]
  change cubicHaarExtend _ z.2.1 (siteM p.val) + z.1.1 i + detectorBit (z.2.2 p) = _
  rw [← hc]
  rfl

private theorem oppositePanelIndependentRead_right (R : ℕ) (hR : 0 < R)
    (z : OppositePanelIndependentLatent R) (i : OppositePanelIndex R) :
    oppositePanelIndependentRead R hR z (oppositePanelSiteEquiv R hR (Sum.inr i)) =
      (oppositePanelDualRestrict R (oppositePanelNormalizedCharacter R z.2.1)).2
            (upperPanelLabel R i) +
          z.1.2 i +
        detectorBit ((oppositePanelWordEquiv R hR Bool z.2.2).2 i) :=
  by
  let p := oppositePanelSiteEquiv R hR (Sum.inr i)
  have hp : siteM p.val ∈ OppositePanelNativeSpan R := siteM_mem_groundSpan p.property
  have hc :=
    oppositePanelNormalizedCharacter_eval R z.2.1 _ hp
      (upperIntoPanels R (upperPanelLabel R i)) rfl
  unfold oppositePanelIndependentRead
  rw [Equiv.symm_apply_apply]
  change cubicHaarExtend _ z.2.1 (siteM p.val) + z.1.2 i + detectorBit (z.2.2 p) = _
  rw [← hc]
  rfl

private theorem oppositePanelIndependentTarget_read (R : ℕ)
    (z : OppositePanelIndependentLatent R) :
    oppositePanelIndependentTarget R z =
      (oppositePanelDualRestrict R (oppositePanelNormalizedCharacter R z.2.1)).1
        (lowerPanelCenter R) :=
  by
  have h : (1 : RF) ∈ OppositePanelNativeSpan R := subset_span (Set.mem_insert _ _)
  exact
    (oppositePanelNormalizedCharacter_eval R z.2.1 1 h
        (lowerIntoPanels R (lowerPanelCenter R))
        (oppositePanelNormalization_center R).symm).symm

theorem oppositePanelProductEquiv_read (R : ℕ) (hR : 0 < R) (τ : LowerPanelDual R)
    (hτ : τ (lowerPanelKey R) = 1)
    (hread :
      ∀ i : OppositePanelIndex R, τ (lowerPanelLabel R i) = if i = (0, 0) then 1 else 0)
    (z : OppositePanelIndependentLatent R × Bit) :
    oppositePanelWordEquiv R hR Bit (oppositePanelIndependentRead R hR z.1) =
      (let p := oppositePanelProductEquiv R hR τ hτ z
      (orientLowerPanelRead R (upperPanelKeyRead R p.2) (lowerPanelOrientedRead R p.1),
        upperPanelRead R p.2)) :=
  by
  let c := oppositePanelNormalizedCharacter R z.1.2.1
  let f := (oppositePanelDualRestrict R c).1
  let g := (oppositePanelDualRestrict R c).2
  let k := c (oppositePanelKey R)
  let e := oppositePanelWordEquiv R hR Bool z.1.2.2
  have hkf : f (lowerPanelKey R) = k := oppositePanelDualRestrict_leftKey R c
  have hkg : g (upperPanelKey R) = k := (oppositePanelDualRestrict_keys_eq R c).symm.trans hkf
  have hb : (f + (z.2 + k) • τ) (lowerPanelKey R) = z.2 :=
    by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, hkf, hτ, smul_eq_mul, mul_one]
    rw [add_left_comm, bit_add_self_eq_zero, add_zero]
  rw [oppositePanelWordEquiv_apply, oppositePanelProductEquiv_apply]
  apply Prod.ext
  · funext i
    change
      oppositePanelIndependentRead R hR z.1 (oppositePanelSiteEquiv R hR (Sum.inl i)) =
        orientLowerPanelRead R (g (upperPanelKey R))
          (lowerPanelOrientedRead R (f + (z.2 + k) • τ, z.1.1.1, e.1)) i
    rw [oppositePanelIndependentRead_left]
    simp only [orientLowerPanelRead, lowerPanelOrientedRead, lowerPanelRead, hkg, hb,
      LinearMap.add_apply, LinearMap.smul_apply, hread, smul_eq_mul]
    change
      f (lowerPanelLabel R i) + z.1.1.1 i + detectorBit (e.1 i) =
        f (lowerPanelLabel R i) + ((z.2 + k) * (if i = (0, 0) then 1 else 0)) + z.1.1.1 i +
              detectorBit (e.1 i) +
            (if i = (0, 0) then z.2 else 0) +
          (if i = (0, 0) then k else 0)
    by_cases hi : i = (0, 0)
    · simp only [hi, ite_true, mul_one]
      have hc : z.2 + k + z.2 + k = 0 := by
        rw [add_right_comm z.2 k z.2, bit_add_self_eq_zero, zero_add, bit_add_self_eq_zero]
      calc
        _ =
            f (lowerPanelLabel R (0, 0)) + z.1.1.1 (0, 0) + detectorBit (e.1 (0, 0)) +
              (z.2 + k + z.2 + k) :=
          by rw [hc, add_zero]
        _ = _ := by abel
    · simp [hi]
  · funext i
    exact oppositePanelIndependentRead_right R hR z.1 i

theorem oppositePanelProductEquiv_target (R : ℕ) (hR : 0 < R) (τ : LowerPanelDual R)
    (hτ : τ (lowerPanelKey R) = 1) (ht : τ (lowerPanelCenter R + lowerPanelKey R) = 0)
    (z : OppositePanelIndependentLatent R × Bit) :
    oppositePanelIndependentTarget R z.1 =
      (let p := oppositePanelProductEquiv R hR τ hτ z
      lowerPanelOrientedTarget R p.1 + upperPanelKeyRead R p.2) :=
  by
  rw [oppositePanelProductEquiv_apply, oppositePanelIndependentTarget_read]
  dsimp only [lowerPanelOrientedTarget, upperPanelKeyRead]
  rw [LinearMap.add_apply, LinearMap.smul_apply, ht, smul_zero, add_zero, map_add, ←
    oppositePanelDualRestrict_keys_eq, add_assoc, bit_add_self_eq_zero, add_zero]

private theorem lowerPanelMass_nonneg (R : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (z : LowerPanelLatent R) :
    0 ≤ lowerPanelMass R u hu hs δ z :=
  spinDataProduct_nonneg _ _ (fun _ => by positivity)
    (spinDataProduct_nonneg _ _ (selectedThermalAtom_nonneg u hu hs _)
      (physicalDetectorMass_nonneg δ hδ₀ hδ₁))
    z

private theorem complete_sum (A : Type*) (i j : Fintype A) (f : A → ℝ) :
    @Finset.sum A ℝ _ (@univ A i) f = @Finset.sum A ℝ _ (@univ A j) f :=
  by
  refine sum_congr ?_ (fun _ _ => rfl)
  ext a
  exact ⟨fun _ => @mem_univ A j a, fun _ => @mem_univ A i a⟩

private theorem lowerPanelMass_total (R : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (δ : ℝ) : ∑ z, lowerPanelMass R u hu hs δ z = 1 :=
  by
  unfold lowerPanelMass
  apply spinDataProduct_total
  · have h : (Nat.card (LowerPanelDual R) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := LowerPanelDual R)).ne'
    rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    exact mul_one_div_cancel h
  · apply spinDataProduct_total
    · exact
        (complete_sum _ _ _ _).trans
          (selectedThermalAtom_total u hu hs
            (fun i : OppositePanelIndex R => lowerPanelSite R i.1 i.2))
    · exact
        (complete_sum _ _ _ _).trans
          (physicalDetectorMass_total (W := OppositePanelIndex R) δ)

/-- The lower key-oriented decision has the exact product-law comparison,
with reverse loss bounded by the real upper-panel decoder's error. -/
theorem oppositePanelIndependentRisk_compare (R : ℕ) (hR : 0 < R) (τ : LowerPanelDual R)
    (hτ : τ (lowerPanelKey R) = 1)
    (hread :
      ∀ i : OppositePanelIndex R, τ (lowerPanelLabel R i) = if i = (0, 0) then 1 else 0)
    (ht : τ (lowerPanelCenter R + lowerPanelKey R) = 0) (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (estimate : (OppositePanelIndex R → Bit) → Bit) :
    lowerPanelOrientedRisk R u hu hs δ ≤ oppositePanelIndependentRisk R hR u hu hs δ ∧
      oppositePanelIndependentRisk R hR u hu hs δ - lowerPanelOrientedRisk R u hu hs δ ≤
        bitRisk (upperPanelMass R u hu hs δ) (estimate ∘ upperPanelRead R)
          (upperPanelKeyRead R) :=
  by
  let μ := lowerPanelMass R u hu hs δ
  let ν := upperPanelMass R u hu hs δ
  let read (z : LowerPanelLatent R × UpperPanelLatent R) :=
    (orientLowerPanelRead R (upperPanelKeyRead R z.2) (lowerPanelOrientedRead R z.1),
      upperPanelRead R z.2)
  let target (z : LowerPanelLatent R × UpperPanelLatent R) :=
    lowerPanelOrientedTarget R z.1 + upperPanelKeyRead R z.2
  have he :
    oppositePanelIndependentRisk R hR u hu hs δ =
      finiteBitMinimum (fun d => bitRisk (spinDataProduct μ ν) (d ∘ read) target) :=
    by
    unfold oppositePanelIndependentRisk
    let mass := oppositePanelIndependentMass R u hu hs δ
    let O := ↥(oppositePanelNativeSites R) → Bit
    have ha :
      ∀ d : O → Bit,
        bitRisk mass (d ∘ oppositePanelIndependentRead R hR)
            (oppositePanelIndependentTarget R) =
          bitRisk (spinDataProduct mass (fun _ : Bit => 1 / 2))
            (d ∘ oppositePanelIndependentRead R hR ∘ Prod.fst)
            (oppositePanelIndependentTarget R ∘ Prod.fst) :=
      fun d => (bitRisk_add_unused_bit mass _ _).symm
    refine Eq.trans (congrArg finiteBitMinimum (funext ha)) ?_
    exact
      finiteBitMinimum_reindex (oppositePanelProductEquiv R hR τ hτ)
        (oppositePanelWordEquiv R hR Bit) _ _
        (oppositePanelProductEquiv_mass R hR τ hτ u hu hs δ) _ _
        (oppositePanelProductEquiv_read R hR τ hτ hread) _ _
        (oppositePanelProductEquiv_target R hR τ hτ ht)
  rw [he]
  exact
    finiteBitMinimum_key_reduction μ ν (lowerPanelMass_nonneg R u hu hs δ hδ₀ hδ₁)
      (lowerPanelMass_total R u hu hs δ) (upperPanelMass_nonneg R u hu hs δ hδ₀ hδ₁)
      (upperPanelMass_total R u hu hs δ) (lowerPanelOrientedRead R) (upperPanelRead R)
      (lowerPanelOrientedTarget R) (upperPanelKeyRead R) (orientLowerPanelRead R)
      (orientLowerPanelRead_involutive R) estimate

end
end U1.N5
