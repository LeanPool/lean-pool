/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.Compactness.Compact

/-! # Fixed neighborhoods inside finitely many parameter dependent open tubes

Source: source §2.4, lines 269–280; analytic support construction step 4.
This is the compact tube lemma with a common parameter neighborhood for a finite family.
-/

@[expose] public section

open Set
open scoped Topology

namespace Hilbert16

/-- Compact spatial cores in the base slices of finitely many open tubes have fixed open
neighborhoods contained in every nearby parameter slice. The common parameter neighborhood
can be chosen inside any prescribed open neighborhood.

Source: §2.4, lines 269–280, expanding the omitted uniform regular-neighborhood step.
Proof: apply `IsCompact.mem_prod_nhdsSet_of_forall` to each open tube, extract open
product neighborhoods, and intersect their finitely many parameter factors with `U`.
Empty cores and an empty index type require no nonemptiness assumption.
-/
theorem finiteCompactTube {P X ι : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [Finite ι] (p₀ : P) (U : Set P) (hU : IsOpen U) (hp₀ : p₀ ∈ U)
    (K : ι → Set X) (hK : ∀ i, IsCompact (K i))
    (O : ι → Set (P × X)) (hO : ∀ i, IsOpen (O i))
    (hbase : ∀ i, ∀ x ∈ K i, (p₀, x) ∈ O i) :
    ∃ (V : Set P) (W : ι → Set X), IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧
      ∀ i, IsOpen (W i) ∧ K i ⊆ W i ∧ V ×ˢ W i ⊆ O i := by
  have hone (i : ι) : ∃ (V : Set P) (W : Set X),
      IsOpen V ∧ p₀ ∈ V ∧ IsOpen W ∧ K i ⊆ W ∧ V ×ˢ W ⊆ O i := by
    have hm : O i ∈ 𝓝 p₀ ×ˢ 𝓝ˢ (K i) := by
      apply (hK i).mem_prod_nhdsSet_of_forall
      intro x hx
      rw [← nhds_prod_eq]
      exact (hO i).mem_nhds (hbase i x hx)
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hm
    obtain ⟨V, hVA, hV, hpV⟩ := mem_nhds_iff.mp hA
    obtain ⟨W, hW, hKW, hWB⟩ := mem_nhdsSet_iff_exists.mp hB
    exact ⟨V, W, hV, hpV, hW, hKW, (Set.prod_mono hVA hWB).trans hAB⟩
  choose V W hV hpV hW hKW hVW using hone
  refine ⟨U ∩ ⋂ i, V i, W, hU.inter (isOpen_iInter_of_finite hV),
    ⟨hp₀, mem_iInter.mpr hpV⟩, inter_subset_left, ?_⟩
  intro i
  exact ⟨hW i, hKW i, fun z hz ↦ hVW i ⟨mem_iInter.mp hz.1.2 i, hz.2⟩⟩

end Hilbert16
