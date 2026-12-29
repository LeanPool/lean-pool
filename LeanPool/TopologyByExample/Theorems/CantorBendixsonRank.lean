/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Separation.Regular
public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.GridProperties

/-!
# Finite Cantor–Bendixson rank

For a subset `s` of a topological space `X`, the *derived set* `cbDerivedSet s` is the set of
points of `s` that are not isolated in `s`, i.e. `{x ∈ s | x ∈ closure (s \ {x})}`. Iterating
`cbDerivedSet` finitely many times defines `cbDerivedSetIter n s`.

A space `X` has *finite Cantor–Bendixson rank* (`FiniteCantorBendixsonRankSpace X`) if
`cbDerivedSetIter n Set.univ = ∅` for some `n : ℕ`.

## Main statements

* `TopologyByExample.Homeomorph.finiteCantorBendixsonRankSpace_iff`: homeomorphism invariance.
* `TopologyByExample.finiteCantorBendixsonRankSpace_of_discreteTopology`: every discrete space has
  finite Cantor–Bendixson rank.
* `TopologyByExample.finiteCantorBendixsonRankSpace_of_finite_of_t0Space`: every finite `T₀` space
  has finite Cantor–Bendixson rank.
* `TopologyByExample.scatteredSpace_of_finiteCantorBendixsonRankSpace`: every space of finite
  Cantor–Bendixson rank is scattered.
* `TopologyByExample.zeroDimensionalSpace_of_regularSpace_of_normalSpace_of_finiteCBRank`: every
  regular, normal space of finite Cantor–Bendixson rank is zero-dimensional.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopologyByExample

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The Cantor–Bendixson derived set of `s`: the points of `s` that are not isolated in `s`. -/
def cbDerivedSet (s : Set X) : Set X :=
  {x ∈ s | x ∈ closure (s \ {x})}

/-- The `n`-th iterated Cantor–Bendixson derived set of `s`. -/
def cbDerivedSetIter : ℕ → Set X → Set X
  | 0, s => s
  | n + 1, s => cbDerivedSet (cbDerivedSetIter n s)

/-- A topological space has *finite Cantor–Bendixson rank* if some finite iterate of the derived
set of `Set.univ` is empty. -/
@[MeasureTheory.unifIntegrable_iff_tendsto]
class FiniteCantorBendixsonRankSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Some finite derived set is empty. -/
  exists_cbDerivedSetIter_eq_empty : ∃ n : ℕ, cbDerivedSetIter n (univ : Set X) = ∅

private theorem cbDerivedSet_subset (s : Set X) : cbDerivedSet s ⊆ s :=
  fun _ hx ↦ hx.1

private theorem cbDerivedSetIter_succ_eq (k : ℕ) (s : Set X) :
    cbDerivedSetIter (k + 1) s = cbDerivedSetIter k (cbDerivedSet s) := by
  induction k with
  | zero => rfl
  | succ m hm =>
    change cbDerivedSet (cbDerivedSetIter (m + 1) s) =
      cbDerivedSet (cbDerivedSetIter m (cbDerivedSet s))
    rw [hm]

private theorem cbDerivedSet_image (e : X ≃ₜ Y) (s : Set X) :
    cbDerivedSet (e '' s) = e '' cbDerivedSet s := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp only [cbDerivedSet, mem_ofPred_eq, mem_image, e.injective.eq_iff, exists_eq_right]
  refine and_congr Iff.rfl ?_
  have hdiff : e '' s \ {e x} = e '' (s \ {x}) := by
    ext z
    obtain ⟨w, rfl⟩ := e.surjective z
    simp [e.injective.eq_iff]
  rw [hdiff, ← e.image_closure]
  exact ⟨fun ⟨w, hw, hwx⟩ ↦ e.injective hwx ▸ hw, fun hx ↦ ⟨x, hx, rfl⟩⟩

private theorem cbDerivedSetIter_image (e : X ≃ₜ Y) (n : ℕ) (s : Set X) :
    cbDerivedSetIter n (e '' s) = e '' cbDerivedSetIter n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change cbDerivedSet (cbDerivedSetIter n (e '' s)) = e '' cbDerivedSet (cbDerivedSetIter n s)
    rw [ih, cbDerivedSet_image]

/-- Homeomorphism invariance of `FiniteCantorBendixsonRankSpace`. -/
theorem Homeomorph.finiteCantorBendixsonRankSpace_iff (e : X ≃ₜ Y) :
    FiniteCantorBendixsonRankSpace X ↔ FiniteCantorBendixsonRankSpace Y := by
  rw [TopologyByExample.finiteCantorBendixsonRankSpace_iff,
    TopologyByExample.finiteCantorBendixsonRankSpace_iff]
  refine exists_congr fun n ↦ ?_
  have huniv : (univ : Set Y) = e '' (univ : Set X) := by
    rw [image_univ, e.range_coe]
  rw [huniv, cbDerivedSetIter_image, image_eq_empty]

/-- Every discrete space has finite Cantor–Bendixson rank (at most `1`). -/
theorem finiteCantorBendixsonRankSpace_of_discreteTopology [DiscreteTopology X] :
    FiniteCantorBendixsonRankSpace X := by
  refine ⟨1, ?_⟩
  ext x
  simp only [cbDerivedSetIter, cbDerivedSet, mem_ofPred_eq, mem_univ, true_and, mem_empty_iff_false,
    iff_false]
  rw [(isClosed_discrete _).closure_eq]
  simp

/-- Every space of finite Cantor–Bendixson rank is scattered. -/
theorem scatteredSpace_of_finiteCantorBendixsonRankSpace [FiniteCantorBendixsonRankSpace X] :
    ScatteredSpace X := by
  refine ⟨fun s hs ↦ ?_⟩
  obtain ⟨n, hn⟩ := FiniteCantorBendixsonRankSpace.exists_cbDerivedSetIter_eq_empty (X := X)
  have hsub : ∀ k : ℕ, s ⊆ cbDerivedSetIter k (univ : Set X) := by
    intro k
    induction k with
    | zero => exact subset_univ s
    | succ k ih =>
      intro x hxs
      refine ⟨ih hxs, ?_⟩
      have hacc : x ∈ closure (s \ {x}) := by
        rw [mem_closure_iff_nhds]
        intro U hU
        obtain ⟨y, ⟨hyU, hys⟩, hyx⟩ := accPt_iff_nhds.mp (hs x hxs) U hU
        exact ⟨y, hyU, hys, hyx⟩
      exact closure_mono (sdiff_subset_sdiff_left ih) hacc
  exact subset_empty_iff.mp (hn ▸ hsub n)

/-- Every finite `T₀` space has finite Cantor–Bendixson rank. -/
theorem finiteCantorBendixsonRankSpace_of_finite_of_t0Space [Finite X] [T0Space X] :
    FiniteCantorBendixsonRankSpace X := by
  cases nonempty_fintype X
  have : ScatteredSpace X := inferInstance
  suffices h : ∀ (k : ℕ) (s : Set X), s.ncard ≤ k → cbDerivedSetIter k s = ∅ by
    exact ⟨Fintype.card X, h (Fintype.card X) univ (by simp)⟩
  intro k
  induction k with
  | zero =>
    intro s hs
    have : s = ∅ := (Set.ncard_eq_zero (Set.toFinite s)).mp (Nat.eq_zero_of_le_zero hs)
    simpa [cbDerivedSetIter] using this
  | succ k ih =>
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl | hne
    · have hemp : cbDerivedSet (∅ : Set X) = ∅ := by simp [cbDerivedSet]
      rw [cbDerivedSetIter_succ_eq, hemp]
      exact ih ∅ (by simp)
    · obtain ⟨x, hxs, U, hU, hUs⟩ := scatteredSpace_iff_exists_isolated.mp ‹_› s hne
      have hx_not : x ∉ cbDerivedSet s := by
        rintro ⟨-, hxcl⟩
        obtain ⟨y, hyU, hys, hyx⟩ := mem_closure_iff_nhds.mp hxcl U hU
        exact hyx (mem_singleton_iff.mp (hUs ⟨hyU, hys⟩))
      have hssub : cbDerivedSet s ⊂ s :=
        ssubset_iff_subset_ne.mpr ⟨cbDerivedSet_subset s, fun heq ↦ hx_not (heq.symm ▸ hxs)⟩
      have hlt : (cbDerivedSet s).ncard < s.ncard := Set.ncard_lt_ncard hssub (Set.toFinite s)
      rw [cbDerivedSetIter_succ_eq]
      exact ih (cbDerivedSet s) (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hs))

/-- A point lies outside `cbDerivedSet univ` if and only if its singleton is open. -/
private theorem not_mem_cbDerivedSet_univ_iff_isOpen_singleton {x : X} :
    x ∉ cbDerivedSet (univ : Set X) ↔ IsOpen ({x} : Set X) := by
  simp only [cbDerivedSet, mem_ofPred_eq, mem_univ, true_and, mem_closure_iff_nhds]
  constructor
  · intro h
    push Not at h
    obtain ⟨U, hU, hdisj⟩ := h
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
    have heq : V = {x} := by
      refine subset_antisymm (fun y hyV ↦ ?_) (singleton_subset_iff.mpr hxV)
      by_contra hyx
      exact (Set.eq_empty_iff_forall_notMem.mp hdisj) y ⟨hVU hyV, mem_univ y, hyx⟩
    exact heq ▸ hVo
  · intro hopen h
    obtain ⟨y, hyx, -, hyne⟩ := h {x} (hopen.mem_nhds rfl)
    exact hyne (mem_singleton_iff.mp hyx)

/-- `cbDerivedSet univ` is always closed. -/
private theorem isClosed_cbDerivedSet_univ : IsClosed (cbDerivedSet (univ : Set X)) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  have hxopen : IsOpen ({x} : Set X) := not_mem_cbDerivedSet_univ_iff_isOpen_singleton.mp hx
  exact ⟨{x}, singleton_subset_iff.mpr hx, hxopen, rfl⟩

/-- For any subset `D` of `X`, the derived set inside the subtype `D` corresponds to `cbDerivedSet`
in `X`. -/
private theorem cbDerivedSet_subtype_val {D : Set X} (s : Set D) :
    Subtype.val '' cbDerivedSet s = cbDerivedSet (Subtype.val '' s) := by
  ext x
  constructor
  · rintro ⟨⟨x, hxD⟩, ⟨hxs, hxcl⟩, rfl⟩
    refine ⟨⟨⟨x, hxD⟩, hxs, rfl⟩, ?_⟩
    rw [mem_closure_iff]
    intro U hUo hxU
    have hpre : IsOpen (Subtype.val ⁻¹' U : Set D) := hUo.preimage continuous_subtypeVal
    obtain ⟨y, hyU, hys, hyx⟩ := mem_closure_iff.mp hxcl _ hpre hxU
    exact ⟨y.val, hyU, ⟨y, hys, rfl⟩, fun h ↦ hyx (Subtype.ext h)⟩
  · rintro ⟨⟨⟨x, hxD⟩, hxs, rfl⟩, hxcl⟩
    refine ⟨⟨x, hxD⟩, ⟨hxs, ?_⟩, rfl⟩
    rw [mem_closure_iff]
    intro U hUo hxU
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hUo
    obtain ⟨y, hyW, ⟨z, hzs, rfl⟩, hzx⟩ := mem_closure_iff.mp hxcl W hWo hxU
    exact ⟨z, hyW, hzs, fun h ↦ hzx (congrArg Subtype.val h)⟩

private theorem cbDerivedSetIter_subtype_val {D : Set X} (n : ℕ) (s : Set D) :
    Subtype.val '' cbDerivedSetIter n s = cbDerivedSetIter n (Subtype.val '' s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Subtype.val '' cbDerivedSet (cbDerivedSetIter n s) =
      cbDerivedSet (cbDerivedSetIter n (Subtype.val '' s))
    rw [cbDerivedSet_subtype_val, ih]

/-- A closed subspace of a normal space is normal. -/
private theorem normalSpace_of_isClosed {D : Set X} [NormalSpace X] (hD : IsClosed D) :
    NormalSpace D := by
  refine ⟨fun s t hs ht hst ↦ ?_⟩
  have hs' : IsClosed (Subtype.val '' s) := hD.isClosedEmbedding_subtypeVal.isClosedMap _ hs
  have ht' : IsClosed (Subtype.val '' t) := hD.isClosedEmbedding_subtypeVal.isClosedMap _ ht
  have hdisj : Disjoint (Subtype.val '' s) (Subtype.val '' t) :=
    Set.disjoint_image_of_injective Subtype.val_injective hst
  obtain ⟨U, V, hUo, hVo, hsU, htV, hUV⟩ := normal_separation hs' ht' hdisj
  refine ⟨Subtype.val ⁻¹' U, Subtype.val ⁻¹' V, hUo.preimage continuous_subtypeVal,
    hVo.preimage continuous_subtypeVal, fun a ha ↦ hsU ⟨a, ha, rfl⟩,
    fun b hb ↦ htV ⟨b, hb, rfl⟩, hUV.preimage Subtype.val⟩

/-- Every regular, normal space of finite Cantor–Bendixson rank is zero-dimensional. -/
theorem zeroDimensionalSpace_of_regularSpace_of_normalSpace_of_finiteCBRank
    [RegularSpace X] [NormalSpace X] [FiniteCantorBendixsonRankSpace X] :
    ZeroDimensionalSpace X := by
  obtain ⟨n, hn⟩ := FiniteCantorBendixsonRankSpace.exists_cbDerivedSetIter_eq_empty (X := X)
  suffices h : ∀ (n : ℕ) (Y : Type _) [TopologicalSpace Y] [RegularSpace Y] [NormalSpace Y],
      cbDerivedSetIter n (univ : Set Y) = ∅ → ZeroDimensionalSpace Y from
    h n X hn
  intro n
  induction n with
  | zero =>
    intro Y _ _ _ h0
    have : IsEmpty Y := ⟨fun y ↦ by
      have : y ∈ (∅ : Set Y) := h0 ▸ mem_univ y
      exact this⟩
    exact inferInstance
  | succ n ih =>
    intro Y _ _ _ hn1
    let D : Set Y := cbDerivedSet (univ : Set Y)
    have hD_closed : IsClosed D := isClosed_cbDerivedSet_univ
    have : RegularSpace D := inferInstance
    have : NormalSpace D := normalSpace_of_isClosed hD_closed
    have hDn : cbDerivedSetIter n (univ : Set D) = ∅ := by
      have himg : Subtype.val '' cbDerivedSetIter n (univ : Set D) = ∅ := by
        rw [cbDerivedSetIter_subtype_val, Subtype.coe_image_univ, ← cbDerivedSetIter_succ_eq, hn1]
      exact image_eq_empty.mp himg
    have hD_zd : ZeroDimensionalSpace D := ih D hDn
    rw [zeroDimensionalSpace_iff_nhds_hasBasis_isClopen]
    intro x
    refine ⟨fun s ↦ ⟨fun hs ↦ ?_, fun ⟨W, ⟨hWclop, hxW⟩, hWs⟩ ↦
      hWclop.isOpen.mem_nhds hxW |> fun h ↦ Filter.mem_of_superset h hWs⟩⟩
    obtain ⟨U, hUs, hUo, hxU⟩ := mem_nhds_iff.mp hs
    by_cases hxD : x ∈ D
    · obtain ⟨C, ⟨hCnhds, hCcl⟩, hCU⟩ := (closed_nhds_basis x).mem_iff.mp (hUo.mem_nhds hxU)
      obtain ⟨V, hVC, hVo, hxV⟩ := mem_nhds_iff.mp hCnhds
      have hVclU : closure V ⊆ U := (closure_minimal hVC hCcl).trans hCU
      have hVD_open : IsOpen (Subtype.val ⁻¹' V : Set D) := hVo.preimage continuous_subtypeVal
      obtain ⟨K, ⟨hKclop, hxK⟩, hKsub⟩ :=
        (zeroDimensionalSpace_iff_nhds_hasBasis_isClopen.mp hD_zd ⟨x, hxD⟩).mem_iff.mp
          (hVD_open.mem_nhds hxV)
      let K' : Set Y := Subtype.val '' K
      let L' : Set Y := Subtype.val '' Kᶜ
      have hK'_closed : IsClosed K' :=
        hD_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hKclop.isClosed
      have hL'_closed : IsClosed L' :=
        hD_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hKclop.isOpen.isClosed_compl
      have hdisj : Disjoint K' (L' ∪ Vᶜ) := by
        rw [Set.disjoint_left]
        rintro z ⟨w, hwK, rfl⟩ (⟨w', hw'K, heq⟩ | hzVc)
        · exact hw'K ((Subtype.ext heq) ▸ hwK)
        · exact hzVc (hKsub hwK)
      obtain ⟨G, H, hGo, hHo, hKG, hLVH, hGH⟩ :=
        normal_separation hK'_closed (hL'_closed.union hVo.isClosed_compl) hdisj
      have hxG : x ∈ G := hKG ⟨⟨x, hxD⟩, hxK, rfl⟩
      have hGU : G ⊆ U := fun z hzG ↦ by
        have hz_notH : z ∉ H := Set.disjoint_left.mp hGH hzG
        have hzV : z ∈ V := by_contra fun hzVc ↦ hz_notH (hLVH (Or.inr hzVc))
        exact hVclU (subset_closure hzV)
      have hG_closed : IsClosed G := by
        rw [← closure_eq_iff_isClosed]
        refine subset_antisymm (fun z hzcl ↦ ?_) subset_closure
        by_cases hzD : z ∈ D
        · have hz_notH : z ∉ H := fun hzH ↦ by
            obtain ⟨w, hwH, hwG⟩ := mem_closure_iff.mp hzcl H hHo hzH
            exact Set.disjoint_left.mp hGH hwG hwH
          have hzK : ⟨z, hzD⟩ ∈ K := by_contra fun hzKc ↦
            hz_notH (hLVH (Or.inl ⟨⟨z, hzD⟩, hzKc, rfl⟩))
          exact hKG ⟨⟨z, hzD⟩, hzK, rfl⟩
        · have hz_open : IsOpen ({z} : Set Y) :=
            not_mem_cbDerivedSet_univ_iff_isOpen_singleton.mp hzD
          obtain ⟨w, hwz, hwG⟩ := mem_closure_iff.mp hzcl {z} hz_open rfl
          exact (mem_singleton_iff.mp hwz) ▸ hwG
      exact ⟨G, ⟨⟨hG_closed, hGo⟩, hxG⟩, hGU.trans hUs⟩
    · have hx_open : IsOpen ({x} : Set Y) :=
        not_mem_cbDerivedSet_univ_iff_isOpen_singleton.mp hxD
      obtain ⟨C, ⟨hCnhds, hCcl⟩, hCx⟩ := (closed_nhds_basis x).mem_iff.mp (hx_open.mem_nhds rfl)
      have hxeq : C = {x} :=
        subset_antisymm hCx (singleton_subset_iff.mpr (mem_of_mem_nhds hCnhds))
      have hx_closed : IsClosed ({x} : Set Y) := hxeq ▸ hCcl
      exact ⟨{x}, ⟨⟨hx_closed, hx_open⟩, rfl⟩, (singleton_subset_iff.mpr hxU).trans hUs⟩

end TopologyByExample
