/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicMissingBitProductRule
public import LeanPool.NoisyCubicShell.U1.CubicSelectedThermalLeaves

/-! # Cubic Missing Bit Selected Error -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace

noncomputable section

/-- A shell restriction supplies exactly the bit read by the missing-bit decoder. -/
theorem missingBitActualRead_shell {J K R : ℕ} (C : RF →+ Bit) (n : ℕ) (p : Site)
    (hShell : ∀ i : MissingBitLeaf J K, missingBitLeafSite n p i ∈ sites R) (v : CubeOutput R)
    (e : ↥(sites R) → Bool) :
    missingBitActualRead C n p (fun i => v ⟨_, hShell i⟩) (fun i => e ⟨_, hShell i⟩) =
      fun i => selectedShellOutput C v e ⟨_, hShell i⟩ :=
  by
  funext i
  simp only [missingBitActualRead, selectedShellOutput, add_assoc]

/-- Detector-averaged error of the actual decoder conditional on one hidden heat word. -/
private def conditionalError {J K : ℕ} (δ : ℝ) (C : RF →+ Bit) (n : ℕ) (p : Site)
    (heat : MissingBitLeaf J K → Bit) : ℝ :=
  finiteEventMass (physicalDetectorMass δ)
    (fun e => missingBitDecode (missingBitActualRead C n p heat e) ≠ C (siteM p))

private theorem risk_eq_expectation {J K : ℕ} (δ : ℝ) (C : RF →+ Bit) (n : ℕ) (p : Site)
    (T : (MissingBitLeaf J K → Bit) → ℝ) :
    bitRisk (spinDataProduct T (physicalDetectorMass δ))
        (fun x => missingBitDecode (missingBitActualRead C n p x.1 x.2))
        (fun _ => C (siteM p)) =
      ∑ h, T h * (conditionalError δ C n p h) :=
  by
  classical
  unfold bitRisk conditionalError finiteEventMass spinDataProduct
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro h _
  rw [mul_sum]
  exact
    sum_congr rfl fun e _ => by
      by_cases he : missingBitDecode (missingBitActualRead C n p h e) ≠ C (siteM p) <;>
        simp [he]

/-- Error envelope for actual selected heat on all literal leaves and independent
physical detector noise. Both stages of the decoder are the fixed majority rule. -/
theorem missingBitDecode_selected_error {J K : ℕ} (hK : 0 < K) (C : RF →+ Bit) (n : ℕ)
    (p : Site) (M : ℕ) (hM : 3 * M < (2 ^ n : ℕ)) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    let q := @missingBitLeafSite J K n p
    let m := 1 - 2 * (157464 * u / (1 - 157464 * u))
    bitRisk (spinDataProduct (selectedThermalAtom u hu hs q) (physicalDetectorMass δ))
        (fun x => missingBitDecode (missingBitActualRead C n p x.1 x.2))
        (fun _ => C (siteM p)) ≤
      2 ^ J * (2 * Real.exp (-((m * δ) ^ 2) ^ 2 * (K : ℝ) / 8)) ^ ((J + 1) / 2) +
        (4 * (K : ℝ) * J) * ((629856 * u) ^ M / (1 - 629856 * u)) :=
  by
  classical
  let q := @missingBitLeafSite J K n p
  let m := 1 - 2 * (157464 * u / (1 - 157464 * u))
  let μ (i : MissingBitLeaf J K) := selectedThermalSiteMass u hu hs (q i)
  let E : (MissingBitLeaf J K → Bit) → ℝ := conditionalError δ C n p
  have hE (h : MissingBitLeaf J K → Bit) : 0 ≤ E h ∧ E h ≤ 1 :=
    ⟨finiteEventMass_nonneg _ (physicalDetectorMass_nonneg δ hδ₀ hδ₁) _,
      finiteEventMass_le_one_of_total _ (physicalDetectorMass_nonneg δ hδ₀ hδ₁)
        (physicalDetectorMass_total δ) _⟩
  have hfar (i j : MissingBitLeaf J K) (hne : i ≠ j) : ¬cubicShort (3 * M) (q i - q j) :=
    fun h => missingBitLeafSite_separated n p hne (cubicShort_mono (by omega) h)
  have hc := selectedThermal_leaves_compare u hu hs q M hfar E hE
  have hc' := (abs_le.mp hc).2
  have hProd :=
    missingBitDecode_product_error hK C n p μ
      (fun i => selectedThermalSiteMass_nonneg u hu hs (q i))
      (fun i => selectedThermalSiteMass_total u hu hs (q i)) δ m hδ₀ hδ₁
      (selectedThermalBiasLower_pos u hs).le
      (fun i => selectedThermalSiteMass_bias u hu hs (q i))
  rw [risk_eq_expectation] at hProd
  change (∑ v, (∏ i, selectedThermalSiteMass u hu hs (q i) (v i)) * E v) ≤ _ at hProd
  dsimp only
  rw [risk_eq_expectation]
  change (∑ v, selectedThermalAtom u hu hs q v * E v) ≤ _
  rw [missingBitLeaf_card, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hc'
  have hDiff :
    (∑ v, selectedThermalAtom u hu hs q v * E v) -
        (∑ v, (∏ i, selectedThermalSiteMass u hu hs (q i) (v i)) * E v) ≤
      (4 * (K : ℝ) * J) * ((629856 * u) ^ M / (1 - 629856 * u)) :=
    by
    convert hc' using 2 <;> exact sum_congr (by ext i; simp only [mem_univ]) (fun _ _ => rfl)
  change
    (∑ v, selectedThermalAtom u hu hs q v * E v) ≤
      2 ^ J * (2 * Real.exp (-((m * δ) ^ 2) ^ 2 * (K : ℝ) / 8)) ^ ((J + 1) / 2) +
        (4 * (K : ℝ) * J) * ((629856 * u) ^ M / (1 - 629856 * u))
  linarith only [hDiff, hProd]

end
end U1.Chi
