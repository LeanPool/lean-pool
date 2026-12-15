/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

/-! Increasing coordinates for a complete orbit on an embedded closed arc.
Source: source TeX §2.3, lines 239–250; the reference spatial cuts in
G11D_SourceSectionLocalData. DAG node G11D_EmbeddedArcCoordinate. -/

@[expose] public section

open Set Filter
open scoped Topology

namespace Hilbert16

/-- Recover the increasing spatial coordinate of a continuous injective trajectory
covering the interior of an embedded arc and approaching its initial endpoint at
negative infinite time. Source: §2.3, lines 239–250 (expanded reference-arc argument).
Proof: the restriction of c to the compact interval is an embedding. Pull γ back
through it to obtain a continuous injective coordinate θ with range (0,1). The
embedding also transfers the negative-time endpoint limit to θ. A continuous real
injection is strictly monotone or strictly antitone; the latter would force every
θ(t) ≤ 0, contradicting its range. -/
theorem embeddedArcCoordinate {E : Type*} [TopologicalSpace E] [T2Space E]
    (c : ℝ → E) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hinj : InjOn c (Icc (0 : ℝ) 1))
    (γ : ℝ → E) (hγ : Continuous γ) (hγinj : Function.Injective γ)
    (hrange : range γ = c '' Ioo (0 : ℝ) 1)
    (hback : Tendsto γ atBot (𝓝 (c 0))) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧ range θ = Ioo (0 : ℝ) 1 ∧
      (∀ t, c (θ t) = γ t) := by
  classical
  have hex (t : ℝ) : ∃ r ∈ Ioo (0 : ℝ) 1, c r = γ t := by
    have : γ t ∈ range γ := mem_range_self t
    rw [hrange] at this
    exact this
  choose θ hmem heq using hex
  let η : ℝ → Icc (0 : ℝ) 1 := fun t ↦ ⟨θ t, Ioo_subset_Icc_self (hmem t)⟩
  have hemb := (hc.domRestrict.isClosedEmbedding hinj.injective).isEmbedding
  have hη : Continuous η := hemb.continuous_iff.mpr (by
    simpa only [Function.comp_def, domRestrict_apply, η, heq] using hγ)
  have hθ : Continuous θ := continuous_subtype_val.comp hη
  have hθinj : Function.Injective θ := by
    intro t u h
    apply hγinj
    rw [← heq t, ← heq u, h]
  have hηback : Tendsto η atBot (𝓝 (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Icc (0 : ℝ) 1)) :=
    hemb.tendsto_nhds_iff.mpr (by
      simpa only [Function.comp_def, domRestrict_apply, η, heq] using hback)
  have hθback : Tendsto θ atBot (𝓝 (0 : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hηback
  have hmono : StrictMono θ := (hθ.strictMono_of_inj hθinj).resolve_right (by
    intro hanti
    exact (not_le_of_gt (hmem 0).1) (hanti.antitone.ge_of_tendsto hθback 0))
  refine ⟨θ, hθ, hmono, ?_, heq⟩
  apply Subset.antisymm
  · rintro r ⟨t, rfl⟩
    exact hmem t
  · intro r hr
    have : c r ∈ range γ := hrange.symm ▸ mem_image_of_mem c hr
    obtain ⟨t, ht⟩ := this
    exact ⟨t, hinj (Ioo_subset_Icc_self (hmem t)) (Ioo_subset_Icc_self hr)
      ((heq t).trans ht)⟩

end Hilbert16
