/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ThermalColorTransfer
public import LeanPool.NoisyCubicShell.U1.ThermalGasDeletion

/-! # Thermal Species Color Swap -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

variable {Γ : Type*} [DecidableEq Γ]

/-- Compatible sets of distinct object species in a finite repulsive gas. -/
def pairAllowed (conflict : Γ → Γ → Prop) (S : Finset Γ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬conflict x y

omit [DecidableEq Γ] in
theorem pairAllowed_empty (conflict : Γ → Γ → Prop) : pairAllowed conflict ∅ := by
  simp [pairAllowed]

/-- Swap the colors of the chosen species. A species occurring in both copies stays
in both; this accounts for identical-placement conflicts without extra bookkeeping. -/
def swapSpecies (K : Γ → Prop) (p : Finset Γ × Finset Γ) : Finset Γ × Finset Γ := by
  classical
    exact
    (p.1.filter (fun x => ¬K x) ∪ p.2.filter K, p.2.filter (fun x => ¬K x) ∪ p.1.filter K)

theorem mem_swapSpecies_left (K : Γ → Prop) (p : Finset Γ × Finset Γ) (x : Γ) :
    x ∈ (swapSpecies K p).1 ↔ if K x then x ∈ p.2 else x ∈ p.1 := by
  classical by_cases h : K x <;> simp [swapSpecies, h]

theorem mem_swapSpecies_right (K : Γ → Prop) (p : Finset Γ × Finset Γ) (x : Γ) :
    x ∈ (swapSpecies K p).2 ↔ if K x then x ∈ p.1 else x ∈ p.2 := by
  classical by_cases h : K x <;> simp [swapSpecies, h]

theorem swapSpecies_involutive (K : Γ → Prop) : Function.Involutive (swapSpecies K) := by
  classical
  intro p
  apply Prod.ext <;>
    (ext x; by_cases h : K x <;> simp [mem_swapSpecies_left, mem_swapSpecies_right, h])

theorem swapSpecies_union (K : Γ → Prop) (p : Finset Γ × Finset Γ) :
    (swapSpecies K p).1 ∪ (swapSpecies K p).2 = p.1 ∪ p.2 := by
  classical
  ext x
  by_cases h : K x <;> simp [mem_swapSpecies_left, mem_swapSpecies_right, h, or_comm]

/-- A species component interfaces neither color with conflicts outside the component. -/
theorem swapSpecies_allowed (C : Γ → Γ → Prop) (K : Γ → Prop) (p : Finset Γ × Finset Γ)
    (hC : ∀ ⦃a b⦄, C a b → C b a)
    (hSep : ∀ x ∈ p.1 ∪ p.2, ∀ y ∈ p.1 ∪ p.2, K x → ¬K y → ¬C x y) (hp₁ : pairAllowed C p.1)
    (hp₂ : pairAllowed C p.2) :
    pairAllowed C (swapSpecies K p).1 ∧ pairAllowed C (swapSpecies K p).2 := by
  classical
  constructor <;> intro x hx y hy hxy
  · rw [mem_swapSpecies_left] at hx hy
    by_cases hkx : K x <;> by_cases hky : K y
    · exact hp₂ x (by simpa [hkx] using hx) y (by simpa [hky] using hy) hxy
    · exact
        hSep x (mem_union_right _ (by simpa [hkx] using hx)) y
          (mem_union_left _ (by simpa [hky] using hy)) hkx hky
    · exact fun hc =>
        hSep y (mem_union_right _ (by simpa [hky] using hy)) x
          (mem_union_left _ (by simpa [hkx] using hx)) hky hkx (hC hc)
    · exact hp₁ x (by simpa [hkx] using hx) y (by simpa [hky] using hy) hxy
  · rw [mem_swapSpecies_right] at hx hy
    by_cases hkx : K x <;> by_cases hky : K y
    · exact hp₁ x (by simpa [hkx] using hx) y (by simpa [hky] using hy) hxy
    · exact
        hSep x (mem_union_left _ (by simpa [hkx] using hx)) y
          (mem_union_right _ (by simpa [hky] using hy)) hkx hky
    · exact fun hc =>
        hSep y (mem_union_left _ (by simpa [hky] using hy)) x
          (mem_union_right _ (by simpa [hkx] using hx)) hky hkx (hC hc)
    · exact hp₂ x (by simpa [hkx] using hx) y (by simpa [hky] using hy) hxy

/-- Exact unnormalized joint product weight is unchanged by reversing species colors. -/
theorem swapSpecies_prod (K : Γ → Prop) (p : Finset Γ × Finset Γ) (act : Γ → ℝ) :
    (∏ i ∈ (swapSpecies K p).1, act i) * (∏ i ∈ (swapSpecies K p).2, act i) =
      (∏ i ∈ p.1, act i) * (∏ i ∈ p.2, act i) :=
  by
  classical
  have hdis (s t : Finset Γ) : Disjoint (s.filter (fun x => ¬K x)) (t.filter K) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
  have hprod (s : Finset Γ) :
    (∏ i ∈ s.filter (fun x => ¬K x), act i) * (∏ i ∈ s.filter K, act i) = ∏ i ∈ s, act i :=
    by
    rw [← prod_union (hdis s s)]
    congr 1
    ext i
    by_cases hi : K i <;> simp [hi]
  simp only [swapSpecies, prod_union (hdis _ _)]
  rw [← hprod p.1, ← hprod p.2]
  ring

/-- Finite color cluster in the union of the two species configurations. With valid
configurations, edges between distinct conflicting species are necessarily across
colors. A duplicated species may be collapsed to one vertex as both copies swap. -/
def clusterSpecies (C : Γ → Γ → Prop) (root : Γ → Prop) (U : Finset Γ) (x : Γ) : Prop :=
  ∃ y ∈ U, root y ∧ Relation.ReflTransGen (fun a b => a ∈ U ∧ b ∈ U ∧ C a b) y x

omit [DecidableEq Γ] in
theorem root_mem_clusterSpecies (C : Γ → Γ → Prop) (root : Γ → Prop) {U : Finset Γ} {x : Γ}
    (hx : x ∈ U) (hr : root x) : clusterSpecies C root U x :=
  ⟨x, hx, hr, Relation.ReflTransGen.refl⟩

omit [DecidableEq Γ] in
theorem clusterSpecies_separated (C : Γ → Γ → Prop) (root : Γ → Prop) (U : Finset Γ) (x : Γ)
    (hx : x ∈ U) (y : Γ) (hy : y ∈ U) (hKx : clusterSpecies C root U x)
    (hKy : ¬clusterSpecies C root U y) : ¬C x y :=
  by
  rintro hc
  obtain ⟨z, hz, hr, hpath⟩ := hKx
  exact hKy ⟨z, hz, hr, hpath.tail ⟨hx, hy, hc⟩⟩

/-- Swap all rooted clusters in the two valid copies, and leave pairs containing a
forbidden configuration unchanged. -/
def clusterSwap (C : Γ → Γ → Prop) (root : Γ → Prop) (p : Finset Γ × Finset Γ) :
    Finset Γ × Finset Γ := by
  classical
    exact
    if pairAllowed C p.1 ∧ pairAllowed C p.2 then
      swapSpecies (clusterSpecies C root (p.1 ∪ p.2)) p
    else p

theorem clusterSwap_union (C : Γ → Γ → Prop) (root : Γ → Prop) (p : Finset Γ × Finset Γ) :
    (clusterSwap C root p).1 ∪ (clusterSwap C root p).2 = p.1 ∪ p.2 := by
  classical
  unfold clusterSwap
  split
  · exact swapSpecies_union _ _
  · rfl

theorem clusterSwap_involutive (C : Γ → Γ → Prop) (hC : ∀ ⦃a b⦄, C a b → C b a)
    (root : Γ → Prop) : Function.Involutive (clusterSwap C root) := by
  classical
  intro p
  by_cases hp : pairAllowed C p.1 ∧ pairAllowed C p.2
  · have he : clusterSwap C root p = swapSpecies (clusterSpecies C root (p.1 ∪ p.2)) p := by
      simp [clusterSwap, hp]
    have h' := swapSpecies_allowed C _ p hC (clusterSpecies_separated C root _) hp.1 hp.2
    rw [he]
    unfold clusterSwap
    rw [ite_eq_left h', swapSpecies_union]
    exact swapSpecies_involutive _ _
  · simp [clusterSwap, hp]

variable [Fintype Γ]

/-- Exact Boltzmann probability preservation for full rooted-cluster color exchange. -/
theorem clusterSwap_gas_invariant (C : Γ → Γ → Prop) (hC : ∀ ⦃a b⦄, C a b → C b a)
    (root : Γ → Prop) (act : Γ → ℝ) (p : Finset Γ × Finset Γ) :
    doubleMass (gasMass (pairAllowed C) act) (clusterSwap C root p) =
      doubleMass (gasMass (pairAllowed C) act) p :=
  by
  classical
  by_cases h : pairAllowed C p.1 ∧ pairAllowed C p.2
  · have hs := swapSpecies_allowed C _ p hC (clusterSpecies_separated C root _) h.1 h.2
    have he : clusterSwap C root p = swapSpecies (clusterSpecies C root (p.1 ∪ p.2)) p := by
      simp [clusterSwap, h]
    rw [he]
    simp only [doubleMass, gasMass, gasWeight, hs.1, hs.2, h.1, h.2, ite_true]
    rw [div_mul_div_comm, div_mul_div_comm, swapSpecies_prod]
  · simp [clusterSwap, h]

end
end U1.OpenFace
