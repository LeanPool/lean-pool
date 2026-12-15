/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Excluding remote crossings of a short section

Source: the compact-separation step implicit in §2.3, lines 232–250, expanded in
PROOF_ROUTE Section 2 items 3–4. This topological lemma does not use an ODE theorem.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Hilbert16.SeparatrixGap

/-- A locally isolated crossing is globally isolated after shortening the section,
provided the reference curve never revisits its center and its two endpoint limits
differ from that center.

Source: §2.3 lines 232–250; agent expansion of the compact-separation argument in
G05_ConnectionSmoothBranches. Separate the two endpoint limits from the center by
disjoint neighborhoods. Convergence puts both tails in the endpoint neighborhoods.
The image of the remaining compact time interval outside the local crossing window
is compact and misses the center. Intersect its complement with the two center
neighborhoods, and use continuity of the section at zero to shorten its radius.
Every crossing is then in the local time window, where the assumed local uniqueness
applies. No injectivity away from the center, metric, or differential equation is needed. -/
theorem isolatedReferenceSection
    {E : Type*} [TopologicalSpace E] [T2Space E]
    (γ σ : ℝ → E) (hγ : Continuous γ) (hσ : ContinuousAt σ 0)
    (a b : E) (hbackward : Tendsto γ atBot (𝓝 a))
    (hforward : Tendsto γ atTop (𝓝 b))
    (ha : a ≠ γ 0) (hb : b ≠ γ 0) (hcenter : σ 0 = γ 0)
    (hunique : ∀ t, γ t = γ 0 → t = 0)
    (δ ρ R : ℝ) (hδ : 0 < δ) (hρ : 0 < ρ) (hR : 0 < R)
    (hlocal : ∀ t ∈ Ioo (-δ) δ, ∀ s ∈ Ioo (-ρ) ρ, γ t = σ s → t = 0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      ∀ t : ℝ, γ t ∈ σ '' Ioo (-r) r → t = 0 := by
  obtain ⟨A, Oa, hA, hOa, haA, hcOa, hdisja⟩ := t2_separation ha
  obtain ⟨B, Ob, hB, hOb, hbB, hcOb, hdisjb⟩ := t2_separation hb
  obtain ⟨L, hL⟩ := eventually_atBot.mp (hbackward (hA.mem_nhds haA))
  obtain ⟨H, hH⟩ := eventually_atTop.mp (hforward (hB.mem_nhds hbB))
  let K := γ '' (Icc L H \ Ioo (-δ) δ)
  have hK : IsCompact K :=
    (isCompact_Icc.diff isOpen_Ioo).image hγ
  have hcK : γ 0 ∉ K := by
    rintro ⟨t, ht, he⟩
    have ht0 := hunique t he
    exact ht.2 (ht0 ▸ ⟨neg_neg_of_pos hδ, hδ⟩)
  have hN : Oa ∩ Ob ∩ Kᶜ ∈ 𝓝 (γ 0) :=
    inter_mem (inter_mem (hOa.mem_nhds hcOa) (hOb.mem_nhds hcOb))
      (hK.isClosed.compl_mem_nhds hcK)
  have hpre : σ ⁻¹' (Oa ∩ Ob ∩ Kᶜ) ∈ 𝓝 (0 : ℝ) :=
    hσ (hcenter.symm ▸ hN)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hpre
  let r := min R (min ρ ε)
  have hr : 0 < r := lt_min hR (lt_min hρ hε)
  refine ⟨r, hr, min_le_left _ _, ?_⟩
  rintro t ⟨s, hs, he⟩
  have hrρ : r ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hrε : r ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  have hsρ : s ∈ Ioo (-ρ) ρ := Ioo_subset_Ioo (neg_le_neg hrρ) hrρ hs
  have hsN : σ s ∈ Oa ∩ Ob ∩ Kᶜ := by
    apply hεsub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact Ioo_subset_Ioo (neg_le_neg hrε) hrε hs
  have htL : L < t := by
    by_contra ht
    exact Set.disjoint_left.mp hdisja (hL t (le_of_not_gt ht)) (he ▸ hsN.1.1)
  have htH : t < H := by
    by_contra ht
    exact Set.disjoint_left.mp hdisjb (hH t (le_of_not_gt ht)) (he ▸ hsN.1.2)
  have htδ : t ∈ Ioo (-δ) δ := by
    by_contra ht
    exact hsN.2 ⟨t, ⟨⟨htL.le, htH.le⟩, ht⟩, he.symm⟩
  exact hlocal t htδ s hsρ he.symm

end Hilbert16.SeparatrixGap
