/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A compact corridor regular for nearby parameters

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–274;
the compact-neighborhood step of `G09E_LocalPassageConstruction`.
-/

@[expose] public section

open Set
open scoped Topology

namespace Hilbert16

/-- A compact regular set has a compact neighborhood remaining regular for all parameters
in one open neighborhood.

Source: source §2.4, lines 269–274, expanded in local-passage construction step 1.
Proof: the joint regular locus is open by continuity on the open field domain. Its slice
at the base parameter contains K. Local compactness supplies C with K in its interior
and C in that slice. The compact tube lemma makes membership in the joint regular locus
uniform on C. Intersect that parameter neighborhood with U. Empty K and zero-dimensional
parameter spaces are allowed; no trajectory injectivity or global regularity is used.
-/
theorem compactRegularCorridor
    {Q E : Type*} [TopologicalSpace Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set Q) (p₀ : Q) (Ω : Set (Q × E)) (X : Q → E → E)
    (hU : IsOpen U) (hp₀ : p₀ ∈ U) (hΩ : IsOpen Ω)
    (hX : ContinuousOn (fun z : Q × E ↦ X z.1 z.2) Ω)
    (K : Set E) (hK : IsCompact K)
    (hKΩ : ∀ z ∈ K, (p₀, z) ∈ Ω) (hKreg : ∀ z ∈ K, X p₀ z ≠ 0) :
    ∃ (V : Set Q) (C : Set E), IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧
      IsCompact C ∧ K ⊆ interior C ∧
      (∀ p ∈ V, ∀ z ∈ C, (p, z) ∈ Ω ∧ X p z ≠ 0) := by
  let G : Set (Q × E) := Ω ∩ {z | X z.1 z.2 ≠ 0}
  have hG : IsOpen G :=
    hX.isOpen_inter_preimage hΩ isClosed_singleton.isOpen_compl
  have hslice : IsOpen {z | (p₀, z) ∈ G} :=
    hG.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨C, hC, hKC, hCG⟩ := exists_compact_between hK hslice
    (fun z hz ↦ ⟨hKΩ z hz, hKreg z hz⟩)
  have hev : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ C, (p, z) ∈ G :=
    hC.eventually_forall_of_forall_eventually (fun z hz ↦ hG.mem_nhds (hCG hz))
  obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (hU.mem_nhds hp₀) hev)
  exact ⟨V, C, hV, hpV, (fun _ hp ↦ (hVsub hp).1), hC, hKC,
    fun p hp z hz ↦ (hVsub hp).2 z hz⟩

end Hilbert16
