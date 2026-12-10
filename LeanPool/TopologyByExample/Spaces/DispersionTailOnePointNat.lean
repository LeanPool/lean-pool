/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import LeanPool.TopologyByExample.Theorems.DispersionTail

/-!
# The dispersion tail over the one-point compactification of ℕ

Applying `TopologyByExample.DispersionTail` to `OnePoint ℕ` produces a compact (hence countably
metacompact), `T₀`, non-`T₁`, non-normal, strongly connected, scattered space with a closed
dispersion point that is neither locally connected nor path connected.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopologyByExample

/-- The dispersion tail over the one-point compactification of `ℕ`. -/
abbrev DispersionTailOnePointNat : Type := DispersionTail (OnePoint ℕ)

namespace DispersionTailOnePointNat

private theorem isClopen_some (n : ℕ) :
    IsClopen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
  refine ⟨isClosed_singleton, ?_⟩
  simpa only [image_singleton] using
    OnePoint.isOpenEmbedding_coe.isOpenMap ({n} : Set ℕ) (isOpen_discrete _)

private theorem totallySeparatedSpace_onePointNat : TotallySeparatedSpace (OnePoint ℕ) := by
  refine ⟨fun x _ y _ hxy ↦ ?_⟩
  cases x with
  | infty =>
    cases y with
    | infty => exact (hxy rfl).elim
    | coe n =>
      have hcl := isClopen_some n
      exact ⟨{(n : OnePoint ℕ)}ᶜ, {(n : OnePoint ℕ)}, hcl.isClosed.isOpen_compl, hcl.isOpen,
        by simp, rfl, by simp, disjoint_compl_left⟩
  | coe n =>
    have hcl := isClopen_some n
    exact ⟨{(n : OnePoint ℕ)}, {(n : OnePoint ℕ)}ᶜ, hcl.isOpen, hcl.isClosed.isOpen_compl,
      rfl, by simpa using hxy.symm, by simp, disjoint_compl_right⟩

private theorem scatteredSpace_onePointNat : ScatteredSpace (OnePoint ℕ) := by
  refine ⟨fun s hs ↦ ?_⟩
  have hno_coe (n : ℕ) : (n : OnePoint ℕ) ∉ s := by
    intro hmem
    obtain ⟨y, ⟨hyU, _⟩, hyne⟩ :=
      (accPt_iff_nhds.mp (hs _ hmem)) {(n : OnePoint ℕ)}
        ((isClopen_some n).isOpen.mem_nhds rfl)
    exact hyne hyU
  ext x
  simp only [mem_empty_iff_false, iff_false]
  intro hx
  cases x with
  | coe n => exact hno_coe n hx
  | infty =>
    obtain ⟨y, ⟨_, hys⟩, hyne⟩ :=
      (accPt_iff_nhds.mp (hs _ hx)) univ Filter.univ_mem
    cases y with
    | infty => exact hyne rfl
    | coe n => exact hno_coe n hys

/-- `DispersionTailOnePointNat` is nonempty. -/
theorem nonempty : Nonempty DispersionTailOnePointNat := inferInstance

/-- `DispersionTailOnePointNat` is nontrivial. -/
theorem nontrivial : Nontrivial DispersionTailOnePointNat := inferInstance

/-- `DispersionTailOnePointNat` is `T₀`. -/
theorem t0Space : T0Space DispersionTailOnePointNat := inferInstance

/-- `DispersionTailOnePointNat` is not `T₁`. -/
theorem not_t1Space : ¬T1Space DispersionTailOnePointNat := DispersionTail.not_t1Space

/-- `DispersionTailOnePointNat` is not normal. -/
theorem not_normalSpace : ¬NormalSpace DispersionTailOnePointNat :=
  DispersionTail.not_normalSpace

/-- `DispersionTailOnePointNat` has a closed point. -/
theorem hasClosedPoint : HasClosedPoint DispersionTailOnePointNat := inferInstance

/-- `DispersionTailOnePointNat` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace DispersionTailOnePointNat :=
  inferInstance

/-- `DispersionTailOnePointNat` has a dispersion point. -/
theorem hasDispersionPoint : HasDispersionPoint DispersionTailOnePointNat := by
  let _ := totallySeparatedSpace_onePointNat
  infer_instance

/-- `DispersionTailOnePointNat` is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace DispersionTailOnePointNat := by
  let _ := totallySeparatedSpace_onePointNat
  exact DispersionTail.not_locallyConnectedSpace

/-- `DispersionTailOnePointNat` is not path connected. -/
theorem not_pathPreconnectedSpace : ¬PathPreconnectedSpace DispersionTailOnePointNat := by
  let _ := totallySeparatedSpace_onePointNat
  exact DispersionTail.not_pathPreconnectedSpace

/-- `DispersionTailOnePointNat` is scattered. -/
theorem scatteredSpace : ScatteredSpace DispersionTailOnePointNat :=
  DispersionTail.scatteredSpace_iff.mpr scatteredSpace_onePointNat

/-- `DispersionTailOnePointNat` is compact. -/
theorem compactSpace : CompactSpace DispersionTailOnePointNat := inferInstance

/-- `DispersionTailOnePointNat` is countably metacompact. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace DispersionTailOnePointNat :=
  DispersionTail.countablyMetacompactSpace

end DispersionTailOnePointNat

end TopologyByExample
