/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187SobolevTiling
public import LeanPool.C187.C187ParityTiling
import Mathlib.Topology.Connected.PathConnected

/-! Arbitrary-population star exchange paths act on the physical nodal components. -/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace C187.PassB

/-- The adjacent exchange at a specified longitudinal position. -/
def adjacentSwap {n : ℕ} (i : Fin n) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap i.castSucc i.succ

private theorem adjacentSwap_sq {n : ℕ} (i : Fin n) : adjacentSwap i * adjacentSwap i = 1 := by
  exact Equiv.swap_mul_self _ _

private theorem adjacentSwap_sign {n : ℕ} (i : Fin n) :
    Equiv.Perm.sign (adjacentSwap i) = -1 := by
  apply Equiv.Perm.sign_swap
  intro he
  have hv := congrArg Fin.val he
  change i.val = i.val + 1 at hv
  omega

private def parityCorrection {α G : Type*} [Fintype α] [DecidableEq α] [Group G] (s : G)
    (p : Equiv.Perm α) : G :=
  if Equiv.Perm.sign p = 1 then 1 else s

private theorem parityCorrection_mul {α G : Type*} [Fintype α] [DecidableEq α] [Group G]
    {s : G} (hs : s * s = 1) (p q : Equiv.Perm α) :
    parityCorrection s (p * q) = parityCorrection s p * parityCorrection s q := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with hp | hp <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign q) with hq | hq <;>
      simp [parityCorrection, Equiv.Perm.sign_mul, hp, hq, hs]

/-- The two arms of the star generate the full equal-sign subgroup for any
two populations of at least two. This uses generation by actual adjacent swaps. -/
theorem mem_submonoid_of_adjacent_star {n m : ℕ} (i₀ : Fin n) (j₀ : Fin m)
    (H : Submonoid (SpeciesPermutations (n + 1) (m + 1)))
    (hleft : ∀ i, (adjacentSwap i, adjacentSwap j₀) ∈ H)
    (hright : ∀ j, (adjacentSwap i₀, adjacentSwap j) ∈ H)
    (p : SpeciesPermutations (n + 1) (m + 1)) (hp : permutationSign p = 1) :
    p ∈ H := by
  let s₀ := adjacentSwap i₀
  let t₀ := adjacentSwap j₀
  have h₁ (a : Equiv.Perm (Fin (n + 1))) : (a, parityCorrection t₀ a) ∈ H := by
    have hm : a ∈ Submonoid.closure (Set.range (adjacentSwap (n := n))) := by
      rw [show Submonoid.closure (Set.range (adjacentSwap (n := n))) = ⊤ from
        Equiv.Perm.mclosure_swap_castSucc_succ n]
      trivial
    refine Submonoid.closure_induction (motive := fun a _ => (a, parityCorrection t₀ a) ∈ H)
      ?_ ?_ ?_ hm
    · rintro _ ⟨i, rfl⟩
      simpa [parityCorrection, adjacentSwap_sign, t₀] using hleft i
    · simpa [parityCorrection] using (show ((1, 1) : SpeciesPermutations (n + 1) (m + 1)) ∈ H
          from H.one_mem)
    · intro a b _ _ ha hb
      rw [parityCorrection_mul (adjacentSwap_sq j₀)]
      exact H.mul_mem ha hb
  have h₂ (b : Equiv.Perm (Fin (m + 1))) : (parityCorrection s₀ b, b) ∈ H := by
    have hm : b ∈ Submonoid.closure (Set.range (adjacentSwap (n := m))) := by
      rw [show Submonoid.closure (Set.range (adjacentSwap (n := m))) = ⊤ from
        Equiv.Perm.mclosure_swap_castSucc_succ m]
      trivial
    refine Submonoid.closure_induction (motive := fun b _ => (parityCorrection s₀ b, b) ∈ H)
      ?_ ?_ ?_ hm
    · rintro _ ⟨j, rfl⟩
      simpa [parityCorrection, adjacentSwap_sign, s₀] using hright j
    · simpa [parityCorrection] using (show ((1, 1) : SpeciesPermutations (n + 1) (m + 1)) ∈ H
          from H.one_mem)
    · intro a b _ _ ha hb
      rw [parityCorrection_mul (adjacentSwap_sq i₀)]
      exact H.mul_mem ha hb
  obtain ⟨a, b⟩ := p
  rcases Int.units_eq_one_or (Equiv.Perm.sign a) with ha | ha <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign b) with hb | hb
  · simpa [parityCorrection, ha, hb, Prod.mul_def] using H.mul_mem (h₁ a) (h₂ b)
  · norm_num [permutationSign, ha, hb] at hp
  · norm_num [permutationSign, ha, hb] at hp
  · have full := H.mul_mem (H.mul_mem (h₁ a) (hleft i₀)) (h₂ b)
    have hl : a * s₀ * s₀ = a := by rw [mul_assoc, adjacentSwap_sq i₀, mul_one]
    have hr : t₀ * t₀ * b = b := by rw [adjacentSwap_sq j₀, one_mul]
    have hfull : (a * s₀ * s₀, t₀ * t₀ * b) ∈ H := by
      simpa [parityCorrection, ha, hb, Prod.mul_def, s₀, t₀] using full
    rwa [hl, hr] at hfull

/-- Genuine paths in the exact nonzero configuration space for the two star arms,
combined with the weak ground data, imply exactly two nodal domains. -/
theorem two_nodalDomains_of_groundState_star_paths
    {n m : ℕ} (i₀ : Fin n) (j₀ : Fin m) {ωx ωy g E : ℝ} {w : KatoPlane → ℝ}
    {f : Configuration (n + 1) (m + 1) → ℝ}
    (hf : Continuous f) (hL2 : MemLp f 2 volume)
    (hform : hL2.toLp f ∈ physicalFormDomain ωx ωy w)
    (hweak : ∀ v ∈ physicalFormDomain ωx ωy w,
      physicalForm ωx ωy g w (hL2.toLp f) v = E * ⟪hL2.toLp f, v⟫_ℝ)
    (hsimple : ∀ v ∈ physicalFormDomain ωx ωy w,
      physicalForm ωx ωy g w v v = E * ‖v‖ ^ 2 → ∃ c : ℝ, v = c • hL2.toLp f)
    (base : {x : Configuration (n + 1) (m + 1) // f x ≠ 0})
    (hleft : ∀ i, Joined base
      (relabelNonzero (separatelyAntisymmetric_of_mem_formDomain hf hL2 hform)
        (adjacentSwap i, adjacentSwap j₀) base))
    (hright : ∀ j, Joined base
      (relabelNonzero (separatelyAntisymmetric_of_mem_formDomain hf hL2 hform)
        (adjacentSwap i₀, adjacentSwap j) base)) :
    Nonempty (NodalDomains f ≃ Fin 2) := by
  let ha := separatelyAntisymmetric_of_mem_formDomain hf hL2 hform
  let H : Submonoid (SpeciesPermutations (n + 1) (m + 1)) := {
    carrier := {p | (relabelNonzero ha p base : NodalDomains f) = base}
    one_mem' := by simp [relabelNonzero_one]
    mul_mem' := by
      intro p q hp hq
      change (relabelNonzero ha p base : NodalDomains f) = base at hp
      change (relabelNonzero ha q base : NodalDomains f) = base at hq
      change (relabelNonzero ha (p * q) base : NodalDomains f) = base
      rw [relabelNonzero_mul]
      exact (relabelNonzero_component ha p hq).trans hp }
  have fromPath {p : SpeciesPermutations (n + 1) (m + 1)}
      (h : Joined base (relabelNonzero ha p base)) : p ∈ H :=
    ConnectedComponents.coe_eq_coe'.mpr (pathComponent_subset_component base h)
  have hn : 2 ≤ n + 1 := by
    have hn' := i₀.isLt
    omega
  exact two_nodalDomains_of_positive_stabilizer hf ha hn base
    (physical_groundState_nodal_tiling hf hL2 hform hweak hsimple base)
    (mem_submonoid_of_adjacent_star i₀ j₀ H
      (fun i => fromPath (hleft i)) (fun j => fromPath (hright j)))

end C187.PassB

end
