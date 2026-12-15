/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Compactness of convergent half-orbits

Source: §2.3, lines 232–249 of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
-/

@[expose] public section

open Set Filter
open scoped Topology
namespace Hilbert16

/-- A continuous half-orbit together with its limiting endpoint is compact.
Source: the convergent separatrix tails in §2.3, lines 232–249.
Proof: regard the half-line as a subtype. Its cocompact filter is its unique infinite
end; apply the compact-range-with-limit theorem, then rewrite its range as an image. -/
theorem isCompact_halfOrbit {E : Type*} [TopologicalSpace E]
    (γ : ℝ → E) (e : E) (J : Set ℝ)
    (hJ : J = Ici 0 ∨ J = Iic 0) (hc : ContinuousOn γ J)
    (hl : (J = Ici 0 → Tendsto γ atTop (𝓝 e)) ∧
      (J = Iic 0 → Tendsto γ atBot (𝓝 e))) :
    IsCompact (insert e (γ '' J)) := by
  rcases hJ with rfl | rfl
  · have : CompactIccSpace (Ici (0 : ℝ)) := ⟨fun {a b} ↦
      isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage
        (isCompact_Icc (a := (a : ℝ)) (b := (b : ℝ)))⟩
    have ht : Tendsto (fun t : Ici (0 : ℝ) ↦ γ t) atTop (𝓝 e) :=
      (hl.1 rfl).comp (by simp [Filter.Tendsto])
    rw [← cocompact_eq_atTop] at ht
    simpa only [Set.image_eq_range] using
      ht.isCompact_insert_range_of_cocompact hc.domRestrict
  · have : CompactIccSpace (Iic (0 : ℝ)) := ⟨fun {a b} ↦
      isClosed_Iic.isClosedEmbedding_subtypeVal.isCompact_preimage
        (isCompact_Icc (a := (a : ℝ)) (b := (b : ℝ)))⟩
    have ht : Tendsto (fun t : Iic (0 : ℝ) ↦ γ t) atBot (𝓝 e) :=
      (hl.2 rfl).comp (by simp [Filter.Tendsto])
    rw [← cocompact_eq_atBot] at ht
    simpa only [Set.image_eq_range] using
      ht.isCompact_insert_range_of_cocompact hc.domRestrict

end Hilbert16
