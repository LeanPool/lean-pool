/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Continuity of a compactly confined hit selector

Source: the finite-passage continuity argument in §2.3, lines 232–249, and §2.4,
lines 265–267 of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
This topological lemma separates time selection from existence of geometric hits.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Hilbert16

/-- Hits in a fixed compact set admit a selector continuous at the reference parameter
if the reference hit is unique there. Only continuity at the reference parameter and
each time in the compact set is required; nearby hits need not be unique.

Source: the finite-passage argument of §2.3, lines 232–249; agent expansion of the
compactness step. Choose any certified hit, using the reference time off the existence
set. Its reference value is forced by uniqueness. Given an open neighborhood of that
time, the compact complement contains no reference hit. Joint continuity and the
Hausdorff property give a product neighborhood avoiding equality at each point of
that complement. Compactness gives a common parameter neighborhood. Every selected
hit there must lie in the prescribed time neighborhood, which proves continuity. -/
theorem compactHitSelection
    {Q H E : Type*} [TopologicalSpace Q] [TopologicalSpace H]
    [TopologicalSpace E] [T2Space E]
    (q₀ : Q) (r : H) (K : Set H) (hK : IsCompact K)
    (c : Q → H → E) (u : Q → E)
    (hc : ∀ t ∈ K, ContinuousAt (fun z : Q × H ↦ c z.1 z.2) (q₀, t))
    (hu : ContinuousAt u q₀)
    (hunique : ∀ t ∈ K, c q₀ t = u q₀ → t = r)
    (hhit : ∀ᶠ q in 𝓝 q₀, ∃ t ∈ K, c q t = u q) :
    ∃ τ : Q → H, ContinuousAt τ q₀ ∧ τ q₀ = r ∧
      ∀ᶠ q in 𝓝 q₀, τ q ∈ K ∧ c q (τ q) = u q := by
  classical
  let τ : Q → H := fun q ↦ if h : ∃ t ∈ K, c q t = u q then h.choose else r
  have hτ : ∀ᶠ q in 𝓝 q₀, τ q ∈ K ∧ c q (τ q) = u q := by
    filter_upwards [hhit] with q hq
    simpa only [τ, dite_eq_left hq] using hq.choose_spec
  have hτ₀ : τ q₀ = r := hunique _ hτ.self_of_nhds.1 hτ.self_of_nhds.2
  refine ⟨τ, ?_, hτ₀, hτ⟩
  rw [ContinuousAt, hτ₀, tendsto_def]
  intro S hS
  obtain ⟨W, hWS, hW, hrW⟩ := mem_nhds_iff.mp hS
  let F := K ∩ Wᶜ
  have hF : IsCompact F := hK.inter_right hW.isClosed_compl
  have havoid : {z : Q × H | c z.1 z.2 ≠ u z.1} ∈ 𝓝 q₀ ×ˢ nhdsSet F := by
    apply hF.mem_prod_nhdsSet_of_forall
    intro t ht
    rw [← nhds_prod_eq]
    apply ((hc t ht.1).ne_iff_eventually_ne
      (hu.comp (x := (q₀, t)) continuous_fst.continuousAt)).mp
    intro heq
    exact ht.2 ((hunique t ht.1 heq) ▸ hrW)
  obtain ⟨P, hP, Y, hY, hPY⟩ := Filter.mem_prod_iff.mp havoid
  have hFY : F ⊆ Y := subset_of_mem_nhdsSet hY
  filter_upwards [hP, hτ] with q hq hτq
  apply hWS
  by_contra hnot
  exact hPY (a := (q, τ q)) ⟨hq, hFY ⟨hτq.1, hnot⟩⟩ hτq.2

end Hilbert16
