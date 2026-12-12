/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Metrizable.Basic
public import LeanPool.TopologyByExample.Spaces.ClopenDispersionTree
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffProperties
public import LeanPool.TopologyByExample.Theorems.PSpaces
public import LeanPool.TopologyByExample.Theorems.PolishSpacesProperties

/-!
# Sharpenings and Counterexamples from Open-Problem Triage Batch 4

This module formalizes five knock-out results surfaced in Batch 4:

1. `clopenDispersionTree_not_subsingleton`: the clopen dispersion tree has at least two points
   (resolving eleven `biconnected` frontier pairs in the Polish spaces study).
2. `rigid_t0Space`: every rigid space is `T₀` (swapping two indistinguishable points gives a
   nontrivial autohomeomorphism, knocking out `t1` sharpness on rigid zero-dimensional spaces).
3. `alexandrov_pSpace`: every Alexandrov space is a P-space (knocking out `p-space => anticompact`
   and `p-space => sequentially-discrete` without `T₁`).
4. `finite_hereditarilyParacompactSpace`: every finite space is hereditarily paracompact (knocking
   out `hereditarily-paracompact => completely-normal` without `T₂` via `pseudocircle`).
5. `connected_locallyCompact_metrizable_sigmaCompact` (Alexandroff 1924): every connected, locally
   compact, metrizable space is `σ`-compact (and hence separable, knocking out dropping `separable`
   from connected/locally-compact Polish theorems).

This file was written by Antigravity (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

/-! ## 1. Clopen dispersion tree is not a subsingleton -/

/-- The clopen dispersion tree has at least two points. -/
theorem clopenDispersionTree_not_subsingleton :
    ¬ Subsingleton ClopenDispersionTree.Space :=
  not_subsingleton_iff_nontrivial.mpr inferInstance

/-! ## 2. Every rigid space is `T₀` -/

/-- Every rigid topological space is `T₀`: if two distinct points were topologically
indistinguishable, transposing them would be a non-identity autohomeomorphism. -/
theorem rigid_t0Space {X : Type*} [TopologicalSpace X] [RigidSpace X] : T0Space X := by
  classical
  refine ⟨fun x y hxy ↦ ?_⟩
  have hcont : Continuous (Equiv.swap x y) := by
    rw [continuous_def]
    intro U hU
    have hpre : (Equiv.swap x y) ⁻¹' U = U := by
      ext z
      simp only [mem_preimage]
      by_cases hzx : z = x
      · subst hzx
        simp only [Equiv.swap_apply_left]
        exact hxy.mem_open_iff hU |>.symm
      · by_cases hzy : z = y
        · subst hzy
          simp only [Equiv.swap_apply_right]
          exact hxy.mem_open_iff hU
        · simp [Equiv.swap_apply_of_ne_of_ne hzx hzy]
    rwa [hpre]
  let h : X ≃ₜ X :=
    { toEquiv := Equiv.swap x y
      continuous_toFun := hcont
      continuous_invFun := by simpa [Equiv.symm_swap] using hcont }
  have hEq : h = Homeomorph.refl X := RigidSpace.out h
  have hx : h x = x := congrArg (fun f : X ≃ₜ X ↦ f x) hEq
  simpa [h] using hx.symm

/-! ## 3. Every Alexandrov space is a P-space -/

/-- Every Alexandrov topological space is a P-space: arbitrary (hence countable) intersections of
open sets are open. -/
theorem alexandrov_pSpace {X : Type*} [TopologicalSpace X] [AlexandrovDiscrete X] :
    PSpace X where
  isOpen_of_isGδ _ h := by
    obtain ⟨T, hT, _, rfl⟩ := h
    exact isOpen_sInter hT

/-! ## 4. Every finite space is hereditarily paracompact -/

/-- Every finite topological space is hereditarily paracompact: every subspace is finite, hence
compact, hence paracompact. -/
theorem finite_hereditarilyParacompactSpace {X : Type*} [TopologicalSpace X] [Finite X] :
    HereditarilyParacompactSpace X where
  out S := by
    have : CompactSpace S := inferInstance
    infer_instance

/-! ## 5. Alexandroff's theorem: connected, locally compact, metrizable implies `σ`-compact -/

/-- Every connected, locally compact, metrizable space is `σ`-compact (Alexandroff 1924). -/
theorem connected_locallyCompact_metrizable_sigmaCompact {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] [LocallyCompactSpace X] [MetrizableSpace X] : SigmaCompactSpace X := by
  classical
  rcases isEmpty_or_nonempty X with hE | hNE
  · exact ⟨⟨fun _ ↦ ∅, fun _ ↦ isCompact_empty, by ext x; exact (hE.false x).elim⟩⟩
  obtain ⟨x₀⟩ := hNE
  have : ConnectedSpace X := { toPreconnectedSpace := inferInstance, toNonempty := ⟨x₀⟩ }
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  -- Cover `X` by open sets with compact closure.
  have hloc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsCompact (closure U) := by
    intro x
    obtain ⟨K, hKcomp, hKnhds⟩ := exists_compact_mem_nhds x
    obtain ⟨U, hUK, hUopen, hxU⟩ := mem_nhds_iff.mp hKnhds
    exact ⟨U, hUopen, hxU, hKcomp.of_isClosed_subset isClosed_closure
      (closure_minimal hUK hKcomp.isClosed)⟩
  choose s hsOpen hxs hsComp using hloc
  have hsCov : (⋃ x : X, s x) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, hxs x⟩
  obtain ⟨β, t, htOpen, htCov, htLF, htSub⟩ :=
    ParacompactSpace.locallyFinite_refinement X s hsOpen hsCov
  have htComp : ∀ b : β, IsCompact (closure (t b)) := fun b ↦ by
    obtain ⟨a, hba⟩ := htSub b
    exact (hsComp a).of_isClosed_subset isClosed_closure (closure_mono hba)
  -- Build an ascending sequence of compact sets starting from a basepoint `x₀`.
  let step : Set X → Set X := fun A ↦ ⋃ b : {b : β // (t b ∩ A).Nonempty}, closure (t b.val)
  let K : ℕ → Set X := Nat.rec {x₀} (fun _ A ↦ A ∪ step A)
  have hKcomp : ∀ n : ℕ, IsCompact (K n) := by
    intro n
    induction n with
    | zero => exact isCompact_singleton
    | succ n ih =>
      refine ih.union ?_
      have hfin : {b : β | (t b ∩ K n).Nonempty}.Finite :=
        htLF.finite_nonempty_inter_compact ih
      have : Finite {b : β // (t b ∩ K n).Nonempty} := hfin.to_subtype
      exact isCompact_iUnion (fun b ↦ htComp b.val)
  let W : Set X := ⋃ n : ℕ, K n
  have hWne : W.Nonempty := ⟨x₀, mem_iUnion.mpr ⟨0, mem_singleton x₀⟩⟩
  have hWopen : IsOpen W := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨n, hyn⟩ := mem_iUnion.mp hy
    have hyCov : y ∈ ⋃ b : β, t b := by rw [htCov]; trivial
    obtain ⟨b, hyb⟩ := mem_iUnion.mp hyCov
    refine ⟨t b, ?_, htOpen b, hyb⟩
    intro z hzb
    refine mem_iUnion.mpr ⟨n + 1, Or.inr ?_⟩
    exact mem_iUnion.mpr ⟨⟨b, y, hyb, hyn⟩, subset_closure hzb⟩
  have hWclosed : IsClosed W := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    have hyCov : y ∈ ⋃ b : β, t b := by rw [htCov]; trivial
    obtain ⟨b, hyb⟩ := mem_iUnion.mp hyCov
    obtain ⟨w, hwb, hwW⟩ := mem_closure_iff.mp hy (t b) (htOpen b) hyb
    obtain ⟨n, hwn⟩ := mem_iUnion.mp hwW
    refine mem_iUnion.mpr ⟨n + 1, Or.inr ?_⟩
    exact mem_iUnion.mpr ⟨⟨b, w, hwb, hwn⟩, subset_closure hyb⟩
  have hWuniv : W = univ := IsClopen.eq_univ ⟨hWclosed, hWopen⟩ hWne
  exact ⟨⟨K, hKcomp, hWuniv⟩⟩

end TopologyByExample
