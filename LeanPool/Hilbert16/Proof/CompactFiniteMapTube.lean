/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A common tube for finitely many maps into an open set

This compactness lemma implements the simultaneous chart-domain restriction in
§3.3, lines 350–355 of the source. It requires continuity only along the compact
reference slice, and does not assume that the maps preserve their source.
-/

@[expose] public section

open Set Filter Topology

namespace Hilbert16

/-- Finitely many maps continuous along a compact zero-parameter slice remain in
an open target on one product neighborhood. Proof: intersect the finitely many
preimage neighborhoods at each point, apply the compact product-neighborhood
lemma, and extract an open spatial neighborhood and a symmetric parameter interval. -/
theorem compact_finite_map_tube {ι : Type*} [Finite ι]
    (K O V : Set ℝ) (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hV : IsOpen V) (f : ι → ℝ × ℝ → ℝ)
    (hf : ∀ i x, x ∈ K → ContinuousAt (f i) (0, x))
    (hzero : ∀ i x, x ∈ K → f i (0, x) ∈ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ U : Set ℝ, IsOpen U ∧ K ⊆ U ∧ U ⊆ O ∧
      ∀ η : ℝ, |η| < ε → ∀ x ∈ U, ∀ i, f i (η, x) ∈ V := by
  let S : Set (ℝ × ℝ) := {p | p.2 ∈ O ∧ ∀ i, f i p ∈ V}
  have hlocal : ∀ x ∈ K, S ∈ 𝓝 (0, x) := by
    intro x hx
    have hmaps : ∀ᶠ p in 𝓝 (0, x), ∀ i, f i p ∈ V := by
      apply Filter.eventually_all.mpr
      intro i
      exact (hf i x hx).preimage_mem_nhds (hV.mem_nhds (hzero i x hx))
    have hsource : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, x), p.2 ∈ O :=
      continuousAt_snd.preimage_mem_nhds (hO.mem_nhds (hKO hx))
    exact hsource.and hmaps
  have hS : S ∈ (𝓝 (0 : ℝ)) ×ˢ (𝓝ˢ K) :=
    hK.mem_prod_nhdsSet_of_forall (fun x hx ↦ by rw [← nhds_prod_eq]; exact hlocal x hx)
  obtain ⟨T, hT, B, hB, hTB⟩ := Filter.mem_prod_iff.mp hS
  obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhds_iff.mp hT
  obtain ⟨U, hU, hKU, hUB⟩ := mem_nhdsSet_iff_exists.mp hB
  have hzeroT : (0 : ℝ) ∈ T := mem_of_mem_nhds hT
  refine ⟨ε, hε, U, hU, hKU, fun x hx ↦ (hTB (show (0, x) ∈ T ×ˢ B from ⟨hzeroT, hUB hx⟩)).1, ?_⟩
  intro η hη x hx i
  exact (hTB (show (η, x) ∈ T ×ˢ B from
    ⟨hεT (by simpa [Real.dist_eq] using hη), hUB hx⟩)).2 i

end Hilbert16
