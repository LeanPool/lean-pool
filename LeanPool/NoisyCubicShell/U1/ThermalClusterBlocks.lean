/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ThermalClusterCovariance
public import LeanPool.NoisyCubicShell.U1.ThermalTwoCopyDeletion

/-! # Thermal Cluster Blocks -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

variable {Γ V A B : Type*} [DecidableEq Γ] [Fintype Γ]

omit [Fintype Γ] in
/-- Swapping all clusters rooted at the left panel exchanges that panel
as a vector and preserves the right vector whenever no left site bridges. -/
theorem clusterSwap_block_readback (C : Γ → Γ → Prop) (fill : Γ → V → Bit) (left : A → V)
    (right : B → V) (p : Finset Γ × Finset Γ)
    (h : ∀ i, ¬clusterBridge C fill (left i) right p) :
    let q := clusterSwap C (fun γ => ∃ i, fill γ (left i) ≠ 0) p
    (fun i => fillParity fill q.1 (left i)) = (fun i => fillParity fill p.2 (left i)) ∧
      (fun j => fillParity fill q.1 (right j)) = (fun j => fillParity fill p.1 (right j)) :=
  by
  classical
  let root : Γ → Prop := fun γ => ∃ i, fill γ (left i) ≠ 0
  let K := clusterSpecies C root (p.1 ∪ p.2)
  change
    (fun i => fillParity fill (clusterSwap C root p).1 (left i)) = _ ∧
      (fun j => fillParity fill (clusterSwap C root p).1 (right j)) = _
  by_cases hvalid : pairAllowed C p.1 ∧ pairAllowed C p.2
  · have he : clusterSwap C root p = swapSpecies K p := ite_eq_left hvalid
    rw [he]
    have hleft (γ : Γ) (hγ : γ ∈ p.1 ∪ p.2) (i : A) (hf : fill γ (left i) ≠ 0) : K γ :=
      root_mem_clusterSpecies C root hγ ⟨i, hf⟩
    have hright (γ : Γ) (hγ : γ ∈ p.1 ∪ p.2) (j : B) (hf : fill γ (right j) ≠ 0) : ¬K γ :=
      by
      rintro ⟨δ, hδ, ⟨i, hi⟩, hpath⟩
      exact h i (Or.inr ⟨γ, hγ, ⟨δ, hδ, hi, hpath⟩, j, hf⟩)
    constructor
    · funext i
      apply fillParity_eq_of_occ
      intro γ hf
      rw [mem_swapSpecies_left]
      by_cases hγ : γ ∈ p.1 ∪ p.2
      · rw [ite_eq_left (hleft γ hγ i hf)]
      · have h₁ : γ ∉ p.1 := fun hm => hγ (mem_union_left _ hm)
        have h₂ : γ ∉ p.2 := fun hm => hγ (mem_union_right _ hm)
        simp [h₁, h₂]
    · funext j
      apply fillParity_eq_of_occ
      intro γ hf
      rw [mem_swapSpecies_left]
      by_cases hγ : γ ∈ p.1 ∪ p.2
      · rw [ite_eq_right (hright γ hγ j hf)]
      · have h₁ : γ ∉ p.1 := fun hm => hγ (mem_union_left _ hm)
        have h₂ : γ ∉ p.2 := fun hm => hγ (mem_union_right _ hm)
        simp [h₁, h₂]
  · have he : clusterSwap C root p = p := ite_eq_right hvalid
    rw [he]
    exact ⟨funext fun i => (h i (Or.inl hvalid)).elim, rfl⟩

/-- The whole left panel and the whole right panel become independent
under the coupling off the union of the rooted bridge events. -/
theorem gas_cluster_blocks_compare [Fintype A] (C : Γ → Γ → Prop)
    (hC : ∀ ⦃a b⦄, C a b → C b a) (act : Γ → ℝ) (ha : ∀ γ, 0 ≤ act γ) (fill : Γ → V → Bit)
    (left : A → V) (right : B → V) (f : (A → Bit) → (B → Bit) → ℝ)
    (hf : ∀ a b, 0 ≤ f a b ∧ f a b ≤ 1) :
    let μ := gasMass (pairAllowed C) act
    let X := fun G i => fillParity fill G (left i)
    let Y := fun G j => fillParity fill G (right j)
    |(∑ G, μ G * f (X G) (Y G)) - (∑ G, ∑ H, μ G * μ H * f (X G) (Y H))| ≤
      ∑ i, finiteEventMass (doubleMass μ) (clusterBridge C fill (left i) right) :=
  by
  classical
  let μ := gasMass (pairAllowed C) act
  let ν := doubleMass μ
  let X : Finset Γ → A → Bit := fun G i => fillParity fill G (left i)
  let Y : Finset Γ → B → Bit := fun G j => fillParity fill G (right j)
  let F : Finset Γ × Finset Γ → ℝ := fun p => f (X p.1) (Y p.1)
  let G' : Finset Γ × Finset Γ → ℝ := fun p => f (X p.2) (Y p.1)
  let root : Γ → Prop := fun γ => ∃ i, fill γ (left i) ≠ 0
  let swap := (clusterSwap_involutive C hC root).toPerm (clusterSwap C root)
  let bridge : Finset Γ × Finset Γ → Prop := fun p =>
    ∃ i, clusterBridge C fill (left i) right p
  have hμ := gasMass_nonneg _ (pairAllowed_empty C) act ha
  have hν (p : Finset Γ × Finset Γ) : 0 ≤ ν p := mul_nonneg (hμ _) (hμ _)
  have htotal : ∑ U, μ U = 1 := gasMass_total _ (pairAllowed_empty C) act ha
  have hJoint : (∑ U, μ U * f (X U) (Y U)) = ∑ p, ν p * F p :=
    by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro U _
    change μ U * f (X U) (Y U) = ∑ T, (μ U * μ T) * f (X U) (Y U)
    symm
    calc
      _ = ∑ T, (μ U * f (X U) (Y U)) * μ T :=
        sum_congr rfl fun T _ => mul_right_comm (μ U) (μ T) _
      _ = _ := by rw [← mul_sum, htotal, mul_one]
  have hIndep : (∑ U, ∑ T, μ U * μ T * f (X U) (Y T)) = ∑ p, ν p * G' p := by
    calc
      _ = ∑ T, ∑ U, μ U * μ T * f (X U) (Y T) := sum_comm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro T _
        apply sum_congr rfl
        intro U _
        exact congrArg (fun t => t * f (X U) (Y T)) (mul_comm (μ U) (μ T))
  have hweighted : (∑ p, ν p * F p) = ∑ p, ν p * F (swap p) :=
    by
    symm
    apply Fintype.sum_equiv swap
    intro p
    have hmass : ν (swap p) = ν p := clusterSwap_gas_invariant C hC root act p
    rw [hmass]
  change |(∑ U, μ U * f (X U) (Y U)) - (∑ U, ∑ T, μ U * μ T * f (X U) (Y T))| ≤ _
  rw [hJoint, hIndep, hweighted, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ finiteEventMass ν bridge := by
      unfold finiteEventMass
      apply sum_le_sum
      intro p _
      rw [← mul_sub, abs_mul, abs_of_nonneg (hν p)]
      by_cases hp : bridge p
      · rw [ite_eq_left hp]
        have hF := hf (X (swap p).1) (Y (swap p).1)
        have hG := hf (X p.2) (Y p.1)
        have hdist : |F (swap p) - G' p| ≤ 1 := by
          apply abs_le.mpr
          constructor
          · dsimp only [F, G']
            linarith only [hF.1, hG.2]
          · dsimp only [F, G']
            linarith only [hF.2, hG.1]
        exact (mul_le_mul_of_nonneg_left hdist (hν p)).trans_eq (mul_one _)
      · have hn (i : A) : ¬clusterBridge C fill (left i) right p := fun h => hp ⟨i, h⟩
        obtain ⟨hl, hr⟩ := clusterSwap_block_readback C fill left right p hn
        have hval : F (swap p) = G' p := congrArg₂ f hl hr
        simp [hp, hval]
    _ ≤ _ :=
      finiteEventMass_cover_sum ν hν bridge univ
        (fun i => clusterBridge C fill (left i) right)
        (by
          rintro p ⟨i, hi⟩
          exact ⟨i, mem_univ _, hi⟩)

end
end U1.OpenFace
