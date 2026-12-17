/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ThermalRestrictedSwap
public import LeanPool.NoisyCubicShell.U1.ThermalClusterCovariance

/-! # Thermal Restricted Comparison -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

variable {Γ V W : Type*} [DecidableEq Γ] [Fintype Γ]

/-- Mixed gas probability of fixed occupancies factors into its two deletion laws. -/
theorem mixed_gas_occupation_factor (μ ν : Finset Γ → ℝ) (S T : Finset Γ) :
    finiteEventMass (mixedGasMass μ ν) (fun p => S ⊆ p.1 ∧ T ⊆ p.2) =
      jointOccupation μ gasOcc S * jointOccupation ν gasOcc T :=
  by
  have he (R U : Finset Γ) : (∀ γ ∈ R, gasOcc U γ = true) ↔ R ⊆ U := by
    simp [gasOcc, Finset.subset_iff]
  simp only [jointOccupation, finiteEventMass, mixedGasMass, he]
  rw [Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  by_cases hp : S ⊆ p <;> by_cases hq : T ⊆ q <;> simp [hp, hq]

omit [Fintype Γ] in
/-- A successful restricted swap exchanges all observed correction coordinates.
A species is marked if its fill reaches any one of these coordinates. -/
theorem restrictedSwap_exchanges_fills (C : Γ → Γ → Prop) (inside : Γ → Prop)
    (fill : Γ → V → Bit) (observe : W → V) (G : Finset Γ × Finset Γ)
    (hG : restrictedSwapGood C inside (fun γ => ∃ w, fill γ (observe w) ≠ 0) G) :
    let H := restrictedSwap C inside (fun γ => ∃ w, fill γ (observe w) ≠ 0) G
    (∀ w, fillParity fill H.1 (observe w) = fillParity fill G.2 (observe w)) ∧
      (∀ w, fillParity fill H.2 (observe w) = fillParity fill G.1 (observe w)) :=
  by
  let root (γ : Γ) := ∃ w, fill γ (observe w) ≠ 0
  let K := clusterSpecies C root (G.1 ∪ G.2)
  have hEq : restrictedSwap C inside root G = swapSpecies K G := ite_eq_left hG
  change
    (∀ w, fillParity fill (restrictedSwap C inside root G).1 (observe w) = _) ∧
      (∀ w, fillParity fill (restrictedSwap C inside root G).2 (observe w) = _)
  rw [hEq]
  constructor <;> intro w <;> apply fillParity_eq_of_occ <;> intro γ hf
  all_goals
    by_cases h : γ ∈ G.1 ∪ G.2
    · have hk : K γ := root_mem_clusterSpecies C root h ⟨w, hf⟩
      first
      | rw [mem_swapSpecies_left, ite_eq_left hk]
      | rw [mem_swapSpecies_right, ite_eq_left hk]
    · have hL : γ ∉ G.1 := fun k => h (mem_union_left _ k)
      have hR : γ ∉ G.2 := fun k => h (mem_union_right _ k)
      simp [mem_swapSpecies_left, mem_swapSpecies_right, hL, hR]

omit [DecidableEq Γ] in
theorem mixed_difference_expectation (μ ν : Finset Γ → ℝ) (hμ : ∑ x, μ x = 1)
    (hν : ∑ x, ν x = 1) (f : Finset Γ → ℝ) :
    ∑ p, mixedGasMass μ ν p * (f p.1 - f p.2) = (∑ p, μ p * f p) - (∑ p, ν p * f p) := by
  calc
    _ = ∑ p : Finset Γ, ∑ q : Finset Γ, (μ p * f p * ν q - μ p * (ν q * f q)) :=
      by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun p _ => ?_
      refine sum_congr rfl fun q _ => ?_
      unfold mixedGasMass
      ring
    _ = _ := by
      simp only [sum_sub_distrib, ← mul_sum]
      rw [hν]
      simp only [mul_one]
      rw [← sum_mul, hμ, one_mul]

/-- Total variation comparison against a restricted copy. The cost is the
chance of an observed cluster touching an excluded species, not the excluded
partition mass, and the same estimate controls any observable in [0,1]. -/
theorem restricted_thermal_compare (C : Γ → Γ → Prop) (hC : ∀ ⦃a b⦄, C a b → C b a)
    (inside : Γ → Prop) (act : Γ → ℝ) (ha : ∀ γ, 0 ≤ act γ) (fill : Γ → V → Bit)
    (observe : W → V) (f : (W → Bit) → ℝ) (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1) :
    let μ := gasMass (pairAllowed C) act
    let ν := gasMass (restrictedAllowed C inside) act
    let g := fun G => f (fun w => fillParity fill G (observe w))
    |(∑ G, μ G * g G) - (∑ G, ν G * g G)| ≤
      finiteEventMass (mixedGasMass μ ν)
        (fun G => ¬restrictedSwapGood C inside (fun γ => ∃ w, fill γ (observe w) ≠ 0) G) :=
  by
  let μ := gasMass (pairAllowed C) act
  let ν := gasMass (restrictedAllowed C inside) act
  let τ := mixedGasMass μ ν
  let g (G : Finset Γ) := f (fun w => fillParity fill G (observe w))
  let rt (γ : Γ) := ∃ w, fill γ (observe w) ≠ 0
  let ok := restrictedSwapGood C inside rt
  let dif (G : Finset Γ × Finset Γ) := g G.1 - g G.2
  let sw := restrictedSwap C inside rt
  let e : (Finset Γ × Finset Γ) ≃ (Finset Γ × Finset Γ) :=
    (restrictedSwap_involutive C hC inside rt).toPerm sw
  have hμ := gasMass_nonneg _ (pairAllowed_empty C) act ha
  have hν := gasMass_nonneg _ (restrictedAllowed_empty C inside) act ha
  have hμ₁ := gasMass_total _ (pairAllowed_empty C) act ha
  have hν₁ := gasMass_total _ (restrictedAllowed_empty C inside) act ha
  have hτ (G : Finset Γ × Finset Γ) : 0 ≤ τ G := mul_nonneg (hμ _) (hν _)
  let goodF (G : Finset Γ × Finset Γ) := if ok G then τ G * dif G else 0
  have hFlip (G : Finset Γ × Finset Γ) : goodF G = -goodF (e G) :=
    by
    have hOk : ok (e G) ↔ ok G := restrictedSwap_good_iff C hC inside rt G
    by_cases hG : ok G
    · obtain ⟨hL, hR⟩ := restrictedSwap_exchanges_fills C inside fill observe G hG
      have heL : g (e G).1 = g G.2 := congrArg f (funext hL)
      have heR : g (e G).2 = g G.1 := congrArg f (funext hR)
      have heτ : τ (e G) = τ G := restrictedSwap_gas_invariant C hC inside rt act G
      dsimp only [goodF, dif]
      rw [ite_eq_left hG, ite_eq_left (hOk.mpr hG), heτ, heL, heR]
      ring
    · simp only [goodF, hG, hOk, ite_false, neg_zero]
  have hc : ∑ G, goodF G = 0 :=
    by
    have hh := Fintype.sum_equiv e goodF (fun G => -goodF G) hFlip
    rw [sum_neg_distrib] at hh
    linarith only [hh]
  have hs : (∑ G, τ G * dif G) = ∑ G, if ¬ok G then τ G * dif G else 0 :=
    by
    have he (G : Finset Γ × Finset Γ) :
      τ G * dif G = goodF G + (if ¬ok G then τ G * dif G else 0) := by
      by_cases h : ok G <;> simp [goodF, h]
    calc
      _ = ∑ G, (goodF G + (if ¬ok G then τ G * dif G else 0)) := sum_congr rfl fun G _ => he G
      _ = _ := by rw [sum_add_distrib, hc, zero_add]
  change |(∑ G, μ G * g G) - (∑ G, ν G * g G)| ≤ finiteEventMass τ (fun G => ¬ok G)
  rw [← mixed_difference_expectation μ ν hμ₁ hν₁ g]
  change |∑ G, τ G * dif G| ≤ _
  rw [hs]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold finiteEventMass
  apply sum_le_sum
  intro G _
  by_cases h : ok G
  · simp [h]
  · simp only [h, not_false_eq_true, ite_true, abs_mul, abs_of_nonneg (hτ G)]
    refine mul_le_of_le_one_right (hτ G) (abs_le.mpr ⟨?_, ?_⟩)
    · change -1 ≤ g G.1 - g G.2
      have h₁ : 0 ≤ g G.1 := hf₀ _
      have h₂ : g G.2 ≤ 1 := hf₁ _
      linarith only [h₁, h₂]
    · change g G.1 - g G.2 ≤ 1
      have h₁ : g G.1 ≤ 1 := hf₁ _
      have h₂ : 0 ≤ g G.2 := hf₀ _
      linarith only [h₁, h₂]

end
end U1.OpenFace
