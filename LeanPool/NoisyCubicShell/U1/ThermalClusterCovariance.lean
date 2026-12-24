/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ThermalSpeciesColorSwap

/-! # Thermal Cluster Covariance -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

variable {Γ V W : Type*} [DecidableEq Γ] [Fintype Γ]

/-- Physical binary correction at a site is the parity of its occupied fills. -/
def fillParity (fill : Γ → V → Bit) (U : Finset Γ) (x : V) : Bit :=
  ∑ γ ∈ U, fill γ x

omit [DecidableEq Γ] [Fintype Γ] in
theorem fillParity_eq_of_occ (fill : Γ → V → Bit) (U T : Finset Γ) (x : V)
    (he : ∀ γ, fill γ x ≠ 0 → (γ ∈ U ↔ γ ∈ T)) : fillParity fill U x = fillParity fill T x := by
  classical
  have hs (S : Finset Γ) (hS : S ⊆ U ∪ T) :
      fillParity fill S x = ∑ γ ∈ U ∪ T, if γ ∈ S then fill γ x else 0 := by
    rw [← sum_filter]
    have hfilter : (U ∪ T).filter (· ∈ S) = S := by
      ext γ
      simp only [mem_filter]
      exact ⟨And.right, fun h => ⟨hS h, h⟩⟩
    rw [hfilter, fillParity]
  rw [hs U subset_union_left, hs T subset_union_right]
  apply sum_congr rfl
  intro γ _
  by_cases h : fill γ x = 0
  · simp [h]
  · simp [he γ h]

/-- A rooted conflict component reaches a nonzero fill on one of the remote sites.
Invalid pairs have zero Boltzmann mass and are included to give a total map. -/
def clusterBridge (C : Γ → Γ → Prop) (fill : Γ → V → Bit) (root : V) (remote : W → V)
    (p : Finset Γ × Finset Γ) : Prop :=
  ¬(pairAllowed C p.1 ∧ pairAllowed C p.2) ∨
    ∃ γ ∈ p.1 ∪ p.2,
      clusterSpecies C (fun a => fill a root ≠ 0) (p.1 ∪ p.2) γ ∧ ∃ x, fill γ (remote x) ≠ 0

omit [Fintype Γ] in
theorem clusterBridge_swap_iff (C : Γ → Γ → Prop) (hC : ∀ ⦃a b⦄, C a b → C b a)
    (fill : Γ → V → Bit) (root : V) (remote : W → V) (p : Finset Γ × Finset Γ) :
    clusterBridge C fill root remote (clusterSwap C (fun a => fill a root ≠ 0) p) ↔
      clusterBridge C fill root remote p :=
  by
  classical
  by_cases h : pairAllowed C p.1 ∧ pairAllowed C p.2
  · have hswap :
      clusterSwap C (fun a => fill a root ≠ 0) p =
        swapSpecies (clusterSpecies C (fun a => fill a root ≠ 0) (p.1 ∪ p.2)) p :=
      by simp [clusterSwap, h]
    have hsep := clusterSpecies_separated C (fun a => fill a root ≠ 0) (p.1 ∪ p.2)
    have ha := swapSpecies_allowed C _ p hC hsep h.1 h.2
    simp only [clusterBridge, hswap, ha, h, swapSpecies_union]
  · simp [clusterBridge, clusterSwap, h]

omit [Fintype Γ] in
theorem clusterSwap_no_bridge (C : Γ → Γ → Prop) (fill : Γ → V → Bit) (root : V)
    (remote : W → V) (p : Finset Γ × Finset Γ) (h : ¬clusterBridge C fill root remote p) :
    let q := clusterSwap C (fun a => fill a root ≠ 0) p
    fillParity fill q.1 root = fillParity fill p.2 root ∧
      fillParity fill q.2 root = fillParity fill p.1 root ∧
        (∀ x, fillParity fill q.1 (remote x) = fillParity fill p.1 (remote x)) ∧
          (∀ x, fillParity fill q.2 (remote x) = fillParity fill p.2 (remote x)) :=
  by
  classical
  let K := clusterSpecies C (fun a => fill a root ≠ 0) (p.1 ∪ p.2)
  have hvalid : pairAllowed C p.1 ∧ pairAllowed C p.2 := by by_contra hn; exact h (Or.inl hn)
  have he : clusterSwap C (fun a => fill a root ≠ 0) p = swapSpecies K p := by
    simp [clusterSwap, hvalid, K]
  have hlocal (γ : Γ) (hγ : γ ∈ p.1 ∪ p.2) (hf : fill γ root ≠ 0) : K γ :=
    root_mem_clusterSpecies C _ hγ hf
  have hremote (x : W) (γ : Γ) (hγ : γ ∈ p.1 ∪ p.2) (hf : fill γ (remote x) ≠ 0) : ¬K γ :=
    fun hm => h (Or.inr ⟨γ, hγ, hm, ⟨x, hf⟩⟩)
  dsimp only
  rw [he]
  refine
    ⟨fillParity_eq_of_occ fill _ _ _ ?_, fillParity_eq_of_occ fill _ _ _ ?_, fun x =>
      fillParity_eq_of_occ fill _ _ _ ?_, fun x => fillParity_eq_of_occ fill _ _ _ ?_⟩
  all_goals
    intro γ hf
    by_cases hmem : γ ∈ p.1 ∪ p.2
    · first
      | rw [mem_swapSpecies_left]
      | rw [mem_swapSpecies_right]
      first
      | rw [ite_eq_left (hlocal γ hmem hf)]
      | rw [ite_eq_right (hremote _ γ hmem hf)]
    · have h₁ : γ ∉ p.1 := fun h' => hmem (mem_union_left _ h')
      have h₂ : γ ∉ p.2 := fun h' => hmem (mem_union_right _ h')
      simp [mem_swapSpecies_left, mem_swapSpecies_right, h₁, h₂]

/-- The finite contour gas satisfies the manuscript's covariance inequality with
the actual rooted-cluster bridge event. Geometric exponential decay of its mass
is a separate step. -/
theorem gas_cluster_covariance_bound (C : Γ → Γ → Prop) (hC : ∀ ⦃a b⦄, C a b → C b a)
    (act : Γ → ℝ) (ha : ∀ γ, 0 ≤ act γ) (fill : Γ → V → Bit) (root : V) (remote : W → V)
    (G : (W → Bit) → ℝ) (hG : ∀ v, |G v| ≤ 1) :
    let μ := gasMass (pairAllowed C) act
    |fCovariance μ (fun p => bitSign (fillParity fill p root))
          (fun p => G (fun x => fillParity fill p (remote x)))| ≤
      2 * finiteEventMass (doubleMass μ) (clusterBridge C fill root remote) :=
  by
  classical
  let root' : Γ → Prop := fun a => fill a root ≠ 0
  let sw : (Finset Γ × Finset Γ) ≃ (Finset Γ × Finset Γ) :=
    (clusterSwap_involutive C hC root').toPerm (clusterSwap C root')
  apply
    color_swap_covariance_bound _ _ _ (gasMass_nonneg _ (pairAllowed_empty C) act ha)
      (gasMass_total _ (pairAllowed_empty C) act ha) ?_ (fun _ => hG _) _ sw
      (clusterSwap_gas_invariant C hC root' act)
      (clusterBridge_swap_iff C hC fill root remote)
  · intro p hp
    obtain ⟨h₁, h₂, h₃, h₄⟩ := clusterSwap_no_bridge C fill root remote p hp
    exact
      ⟨congrArg bitSign h₁, congrArg bitSign h₂, congrArg G (funext h₃),
        congrArg G (funext h₄)⟩
  · intro p
    rcases bit_cases (fillParity fill p root) with h | h <;> simp [h, bitSign]

end
end U1.OpenFace
