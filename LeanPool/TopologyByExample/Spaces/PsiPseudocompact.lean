/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.PsiSpace
public import LeanPool.TopologyByExample.Theorems.AlmostDisjointFamily

/-!
# Pseudocompactness of the maximal almost-disjoint family space

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopologyByExample.PsiSpace

variable {𝒜 : Set (Set ℕ)}

/-- Maximality bounds every continuous real function on the natural-number points. -/
theorem bddAbove_range_nat (h𝒜 : IsMaximalAlmostDisjointFamily 𝒜)
    (f : C(PsiSpace 𝒜, ℝ)) : BddAbove (range fun n => f (nat n)) := by
  classical
  by_contra hn
  have hex (n : ℕ) : ∃ m : ℕ, (n : ℝ) < f (nat m) := by
    obtain ⟨r, ⟨m, rfl⟩, hr⟩ := not_bddAbove_iff.mp hn (n : ℝ)
    exact ⟨m, hr⟩
  choose u hu using hex
  have hinf : (range u).Infinite := by
    intro hfin
    obtain ⟨M, hM⟩ := (hfin.image (fun n => f (nat n))).bddAbove
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have hle := hM (mem_image_of_mem (fun n => f (nat n)) (mem_range_self n))
    exact (not_lt_of_ge hle) (hn.trans (hu n))
  obtain ⟨A, hA, hAi⟩ := h𝒜.meets_infinite (range u) hinf
  let a : 𝒜 := ⟨A, hA⟩
  let U : Set (PsiSpace 𝒜) := {x | f x < f (point a) + 1}
  have hU : IsOpen U := isOpen_lt f.continuous continuous_const
  have hpa : point a ∈ U := by dsimp [U]; linarith
  have hF : (A \ nat ⁻¹' U).Finite := hU a hpa
  obtain ⟨N, hN⟩ := exists_nat_gt (f (point a) + 1)
  obtain ⟨v, hv, hvnot⟩ := hAi.exists_notMem_finite
    (hF.union ((finite_Iic N).image u))
  have hfv : f (nat v) < f (point a) + 1 := by
    by_contra h
    exact hvnot (Or.inl ⟨hv.1, h⟩)
  obtain ⟨n, rfl⟩ := hv.2
  have hNn : N < n := by
    by_contra h
    exact hvnot (Or.inr ⟨n, Nat.le_of_not_gt h, rfl⟩)
  have hNn' : (N : ℝ) < n := by exact_mod_cast hNn
  have hnu := hu n
  linarith

/-- Every continuous real function on a maximal almost-disjoint family space is bounded above. -/
theorem bddAbove_range (h𝒜 : IsMaximalAlmostDisjointFamily 𝒜)
    (f : C(PsiSpace 𝒜, ℝ)) : BddAbove (range f) := by
  obtain ⟨M, hM⟩ := bddAbove_range_nat h𝒜 f
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hsub : range (nat : ℕ → PsiSpace 𝒜) ⊆ {x | f x ≤ M} := by
    rintro _ ⟨n, rfl⟩
    exact hM (mem_range_self n)
  exact closure_minimal hsub (isClosed_le f.continuous continuous_const)
    (denseRange_nat h𝒜.infinite_members x)

/-- The space associated to a maximal almost-disjoint family is pseudocompact. -/
theorem pseudocompactSpace (h𝒜 : IsMaximalAlmostDisjointFamily 𝒜) :
    PseudocompactSpace (PsiSpace 𝒜) := by
  constructor
  intro f
  refine ⟨bddAbove_range h𝒜 f, ?_⟩
  obtain ⟨M, hM⟩ := bddAbove_range h𝒜 (-f)
  refine ⟨-M, ?_⟩
  rintro _ ⟨x, rfl⟩
  have h := hM (mem_range_self x)
  change -f x ≤ M at h
  linarith

end TopologyByExample.PsiSpace
