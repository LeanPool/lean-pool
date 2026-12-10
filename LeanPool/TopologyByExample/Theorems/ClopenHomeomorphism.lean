/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ClopenPatterns
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Recovering a homeomorphism from clopen patterns

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Topology TopologicalSpace
namespace TopologyByExample.ClopenPatterns

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A family containing every clopen set distinguishes points. -/
theorem signature_injective [ZeroDimensionalSpace X] [T1Space X]
    {A : ι → Clopens X} (hA : Function.Surjective A) : Function.Injective (signature A) := by
  classical
  intro x y he
  by_contra hxy
  obtain ⟨U, hU, hxU, hUy⟩ := exists_isClopen_mem_of_isOpen
    (isClosed_singleton (x := y)).isOpen_compl hxy
  obtain ⟨i, hi⟩ := hA ⟨U, hU⟩
  have h := congrFun he i
  have hx : x ∈ A i := by simpa only [hi, Clopens.mem_mk] using hxU
  have hy : y ∉ A i := by
    intro hy
    exact hUy (by simpa only [hi, Clopens.mem_mk] using hy) rfl
  simp [signature, hx, hy] at h

/-- A map respecting all target clopen coordinates is continuous. -/
theorem continuous_of_signature [ZeroDimensionalSpace Y]
    {A : ι → Clopens X} {B : ι → Clopens Y} (hB : Function.Surjective B)
    {f : X → Y} (hf : ∀ x, signature B (f x) = signature A x) : Continuous f := by
  classical
  apply isTopologicalBasis_isClopen.continuous_iff.mpr
  intro U hU
  obtain ⟨i, hi⟩ := hB ⟨U, hU⟩
  have he : f ⁻¹' U = (A i : Set X) := by
    ext x
    have h := congrFun (hf x) i
    simpa [signature, hi] using h
  rw [he]
  exact (A i).isOpen

/-- Exhaustive matching clopen patterns determine a homeomorphism preserving every signature. -/
theorem SamePatterns.exists_homeomorph_signature [CompactSpace X] [CompactSpace Y]
    [ZeroDimensionalSpace X] [ZeroDimensionalSpace Y] [T2Space X] [T2Space Y]
    {A : ι → Clopens X} {B : ι → Clopens Y} (h : SamePatterns A B)
    (hA : Function.Surjective A) (hB : Function.Surjective B) :
    ∃ e : X ≃ₜ Y, ∀ x, signature B (e x) = signature A x := by
  classical
  choose f hf using h.exists_signature
  have hi : Function.Injective f := by
    intro x z hxz
    apply signature_injective hA
    rw [← hf x, ← hf z, hxz]
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := h.symm.exists_signature y
    refine ⟨x, signature_injective hB ?_⟩
    exact (hf x).trans hx
  have hc : Continuous f := continuous_of_signature hB hf
  exact ⟨(Equiv.ofBijective f ⟨hi, hs⟩).toHomeomorphOfContinuousClosed hc hc.isClosedMap, hf⟩

/-- Equivalent finite clopen patterns, exhaustive on both sides, determine a homeomorphism. -/
theorem SamePatterns.nonempty_homeomorph [CompactSpace X] [CompactSpace Y]
    [ZeroDimensionalSpace X] [ZeroDimensionalSpace Y] [T2Space X] [T2Space Y]
    {A : ι → Clopens X} {B : ι → Clopens Y} (h : SamePatterns A B)
    (hA : Function.Surjective A) (hB : Function.Surjective B) : Nonempty (X ≃ₜ Y) := by
  obtain ⟨e, _⟩ := h.exists_homeomorph_signature hA hB
  exact ⟨e⟩

end TopologyByExample.ClopenPatterns
