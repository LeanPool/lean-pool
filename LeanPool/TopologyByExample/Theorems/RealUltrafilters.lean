/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.HewittRealcompactification
public import LeanPool.TopologyByExample.Theorems.PSpaces
public import Mathlib.Topology.Ultrafilter
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Real-convergent ultrafilters and countable clopen intersections

An ultrafilter whose images under all continuous real functions converge is
countably complete on clopen subsets of a P-space. If every such ultrafilter
converges, the real evaluation embedding has closed image.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X]

/-- Every continuous real-valued function has a finite real limit along the filter. -/
def RealConvergent (F : Filter X) : Prop :=
  ∀ f : C(X, ℝ), ∃ r : ℝ, Tendsto f F (𝓝 r)

/-- The first failed set of a countable family, with zero used if none fails. -/
def firstClopenFailure (s : ℕ → Set X) (x : X) : ℕ := by
  classical
  exact if h : ∃ n, x ∉ s n then Nat.find h else 0

/-- For a countable clopen family on a P-space, the first-failure function is locally constant. -/
theorem isLocallyConstant_firstClopenFailure [PSpace X] (s : ℕ → Set X)
    (hs : ∀ n, IsClopen (s n)) : IsLocallyConstant (firstClopenFailure s) := by
  classical
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  by_cases hx : ∃ n, x ∉ s n
  · let k := Nat.find hx
    let U : Set X := (s k)ᶜ ∩ ⋂ n : Fin k, s n.val
    have hU : IsOpen U := (hs k).isClosed.isOpen_compl.inter
      (isOpen_iInter_of_finite fun n ↦ (hs n.val).isOpen)
    refine ⟨U, hU, ⟨Nat.find_spec hx, mem_iInter.2 ?_⟩, ?_⟩
    · intro n
      exact not_not.1 (Nat.find_min hx n.isLt)
    · intro y hy
      have hybad : ∃ n, y ∉ s n := ⟨k, hy.1⟩
      simp only [firstClopenFailure, dite_eq_left hx, dite_eq_left hybad]
      apply (Nat.find_eq_iff hybad).2
      refine ⟨hy.1, fun n hn ↦ ?_⟩
      exact not_not.2 (mem_iInter.1 hy.2 ⟨n, hn⟩)
  · have hxall : ∀ n, x ∈ s n := by simpa using hx
    refine ⟨⋂ n, s n, PSpace.isOpen_iInter _ (fun n ↦ (hs n).isOpen),
      mem_iInter.2 hxall, ?_⟩
    intro y hy
    have hynone : ¬∃ n, y ∉ s n := by simpa using mem_iInter.1 hy
    simp only [firstClopenFailure, dite_eq_right hx, dite_eq_right hynone]

/-- Real convergence forces closure under countable intersections of clopen members. -/
theorem RealConvergent.iInter_mem [PSpace X] {F : Ultrafilter X}
    (hF : RealConvergent (F : Filter X)) (s : ℕ → Set X)
    (hs : ∀ n, IsClopen (s n)) (hmem : ∀ n, s n ∈ F) : (⋂ n, s n) ∈ F := by
  classical
  by_contra hbad
  have hc : (⋂ n, s n)ᶜ ∈ F := Ultrafilter.compl_mem_iff_notMem.2 hbad
  have ht : Tendsto (firstClopenFailure s) (F : Filter X) atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    have hm : (⋂ k : Fin n, s k.val) ∈ F := Filter.iInter_mem.2 (fun k ↦ hmem k.val)
    filter_upwards [hc, hm] with x hx hxs
    have hex : ∃ k, x ∉ s k := by simpa using hx
    simp only [firstClopenFailure, dite_eq_left hex]
    by_contra hn
    exact Nat.find_spec hex (mem_iInter.1 hxs ⟨Nat.find hex, Nat.lt_of_not_ge hn⟩)
  let f : C(X, ℝ) := ⟨fun x ↦ (firstClopenFailure s x : ℝ),
    continuous_of_discreteTopology.comp (isLocallyConstant_firstClopenFailure s hs).continuous⟩
  obtain ⟨r, hr⟩ := hF f
  have hat : Tendsto f (F : Filter X) atTop := tendsto_natCast_atTop_atTop.comp ht
  exact not_tendsto_atTop_of_tendsto_nhds hr hat

/-- An evaluation-closure point is approached by an ultrafilter on the original space. -/
theorem exists_real_ultrafilter_of_mem_evaluation_closure
    {z : C(X, ℝ) → ℝ} (hz : z ∈ closure (range (realEvaluation (X := X)))) :
    ∃ F : Ultrafilter X, Tendsto realEvaluation (F : Filter X) (𝓝 z) := by
  have hn : NeBot (comap (realEvaluation (X := X)) (𝓝 z)) := by
    apply comap_neBot
    intro U hU
    obtain ⟨y, hyU, x, rfl⟩ := (mem_closure_iff_nhds.1 hz U hU)
    exact ⟨x, hyU⟩
  let := hn
  exact ⟨Ultrafilter.of (comap realEvaluation (𝓝 z)),
    tendsto_iff_comap.2 (Ultrafilter.of_le _)⟩

/-- If every real-convergent ultrafilter converges, a Tychonoff space is realcompact. -/
theorem RealcompactSpace.of_real_ultrafilters [T35Space X]
    (h : ∀ F : Ultrafilter X, RealConvergent (F : Filter X) →
      ∃ x : X, (F : Filter X) ≤ 𝓝 x) : RealcompactSpace X := by
  refine ⟨⟨isEmbedding_realEvaluation, isClosed_of_closure_subset ?_⟩⟩
  intro z hz
  obtain ⟨F, hF⟩ := exists_real_ultrafilter_of_mem_evaluation_closure hz
  have hr : RealConvergent (F : Filter X) := by
    intro f
    exact ⟨z f, (continuous_apply f).continuousAt.tendsto.comp hF⟩
  obtain ⟨x, hx⟩ := h F hr
  have he : realEvaluation x = z := tendsto_nhds_unique
    (continuous_realEvaluation.continuousAt.tendsto.mono_left hx) hF
  exact ⟨x, he⟩

end TopologyByExample
