/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.PlaneChainCharts

/-!
# Metric crookedness and hereditary indecomposability

Metric crookedness asks for ordered return links uniformly close to the two
endpoint links. Arbitrarily small such covers force intersecting subcontinua
to be nested. This is a sufficient metric formulation; it is not a definition
of crookedness relative to a specified coarser chain.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set

namespace TopologyByExample.PseudoArcChains

variable {X : Type*} [TopologicalSpace X]

/-- A connected subset meeting two links meets every link between them, including endpoints. -/
theorem OpenChain.inter_nonempty_of_between (C : OpenChain X) {A : Set X}
    (hA : IsPreconnected A) (hAC : A ⊆ C.support) {i j k : Fin C.length}
    (hik : i ≤ k) (hkj : k ≤ j) (hi : (A ∩ C.link i).Nonempty)
    (hj : (A ∩ C.link j).Nonempty) : (A ∩ C.link k).Nonempty := by
  classical
  by_cases hki : k = i
  · simpa only [hki] using hi
  by_cases hkj' : k = j
  · simpa only [hkj'] using hj
  have hik' : i < k := lt_of_le_of_ne hik (Ne.symm hki)
  have hkj'' : k < j := lt_of_le_of_ne hkj hkj'
  by_contra hn
  let L := ⋃ a : Fin C.length, ⋃ (_ : a < k), C.link a
  let R := ⋃ a : Fin C.length, ⋃ (_ : k < a), C.link a
  have hL : IsOpen L := isOpen_iUnion fun a ↦ isOpen_iUnion fun _ ↦ C.isOpen_link a
  have hR : IsOpen R := isOpen_iUnion fun a ↦ isOpen_iUnion fun _ ↦ C.isOpen_link a
  have hdis : Disjoint L R := by
    apply disjoint_left.mpr
    intro x hxL hxR
    obtain ⟨a, hak, hxa⟩ := mem_iUnion₂.mp hxL
    obtain ⟨b, hkb, hxb⟩ := mem_iUnion₂.mp hxR
    have hab := (C.inter_nonempty a b).mp ⟨x, hxa, hxb⟩
    have ha : a.val < k.val := hak
    have hb : k.val < b.val := hkb
    omega
  have hcover : A ⊆ L ∪ R := by
    intro x hx
    obtain ⟨a, hxa⟩ := mem_iUnion.mp (hAC hx)
    rcases lt_trichotomy a k with hak | rfl | hka
    · exact Or.inl (mem_iUnion₂.mpr ⟨a, hak, hxa⟩)
    · exact (hn ⟨x, hx, hxa⟩).elim
    · exact Or.inr (mem_iUnion₂.mpr ⟨a, hka, hxa⟩)
  obtain ⟨x, hxA, hxi⟩ := hi
  obtain ⟨y, hyA, hyj⟩ := hj
  obtain ⟨z, _, hzL, hzR⟩ := hA L R hL hR hcover
    ⟨x, hxA, mem_iUnion₂.mpr ⟨i, hik', hxi⟩⟩
    ⟨y, hyA, mem_iUnion₂.mpr ⟨j, hkj'', hyj⟩⟩
  exact hdis.notMem_of_mem_left hzL hzR

variable {Y : Type*} [MetricSpace Y]

/-- Every ordered passage has two return links close to its endpoint links in reversed order. -/
def OpenChain.MetricCrooked (C : OpenChain Y) (ε : ℝ) : Prop :=
  ∀ i j : Fin C.length, i ≤ j → ∃ k l : Fin C.length,
    i ≤ k ∧ k ≤ l ∧ l ≤ j ∧
      (∀ x ∈ C.link k, ∀ y ∈ C.link j, dist x y < ε) ∧
      (∀ x ∈ C.link l, ∀ y ∈ C.link i, dist x y < ε)

/-- Metric crookedness also bounds the mesh, by taking the two endpoint links equal. -/
theorem OpenChain.MetricCrooked.hasMesh {C : OpenChain Y} {ε : ℝ}
    (h : C.MetricCrooked ε) : C.HasMesh ε := by
  intro i
  obtain ⟨k, l, hik, hkl, hli, hk, _⟩ := h i i le_rfl
  have hki : k = i := le_antisymm (hkl.trans hli) hik
  simpa only [hki] using hk

/-- Increasing the error bound preserves metric crookedness. -/
theorem OpenChain.MetricCrooked.mono {C : OpenChain Y} {ε δ : ℝ}
    (h : C.MetricCrooked ε) (hεδ : ε ≤ δ) : C.MetricCrooked δ := by
  intro i j hij
  obtain ⟨k, l, hik, hkl, hlj, hk, hl⟩ := h i j hij
  exact ⟨k, l, hik, hkl, hlj, fun x hx y hy ↦ (hk x hx y hy).trans_le hεδ,
    fun x hx y hy ↦ (hl x hx y hy).trans_le hεδ⟩

/-- A Lipschitz change of coordinates rescales the metric crookedness bound. -/
theorem OpenChain.MetricCrooked.map {Z : Type*} [MetricSpace Z] {C : OpenChain Y} {ε : ℝ}
    (h : C.MetricCrooked ε) (g : Y ≃ₜ Z) {K : NNReal} (hK : 0 < K)
    (hlip : LipschitzWith K g) : (C.map g).MetricCrooked (K * ε) := by
  intro i j hij
  obtain ⟨k, l, hik, hkl, hlj, hk, hl⟩ := h i j hij
  refine ⟨k, l, hik, hkl, hlj, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hlip.dist_le_mul x y).trans_lt
      (mul_lt_mul_of_pos_left (hk x hx y hy) (by exact_mod_cast hK))
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hlip.dist_le_mul x y).trans_lt
      (mul_lt_mul_of_pos_left (hl x hx y hy) (by exact_mod_cast hK))

/-- Intersecting connected sets crossing a crooked chain approach one another's endpoint. -/
theorem OpenChain.MetricCrooked.near_endpoint {C : OpenChain Y} {ε : ℝ}
    (h : C.MetricCrooked ε) {A B : Set Y}
    (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hAC : A ⊆ C.support) (hBC : B ⊆ C.support) (hAB : (A ∩ B).Nonempty)
    {i j : Fin C.length} (hij : i ≤ j)
    {x y : Y} (hxA : x ∈ A) (hxi : x ∈ C.link i) (hyB : y ∈ B) (hyj : y ∈ C.link j) :
    (∃ a ∈ A, dist a y < ε) ∨ ∃ b ∈ B, dist b x < ε := by
  obtain ⟨k, l, hik, hkl, hlj, hk, hl⟩ := h i j hij
  obtain ⟨z, hzA, hzB⟩ := hAB
  obtain ⟨r, hzr⟩ := mem_iUnion.mp (hAC hzA)
  by_cases hkr : k ≤ r
  · obtain ⟨a, haA, hak⟩ := C.inter_nonempty_of_between hA hAC hik hkr
      ⟨x, hxA, hxi⟩ ⟨z, hzA, hzr⟩
    exact Or.inl ⟨a, haA, hk a hak y hyj⟩
  · have hrl : r ≤ l := (le_of_not_ge hkr).trans hkl
    obtain ⟨b, hbB, hbl⟩ := C.inter_nonempty_of_between hB hBC hrl hlj
      ⟨z, hzB, hzr⟩ ⟨y, hyB, hyj⟩
    exact Or.inr ⟨b, hbB, hl b hbl x hxi⟩

/-- Arbitrarily crooked chain covers force any two intersecting subcontinua to be nested. -/
theorem nested_subcontinua_of_metricCrooked {K : Set Y} (C : ℕ → OpenChain Y)
    (hcover : ∀ n, K ⊆ (C n).support)
    (hcrooked : ∀ ε > 0, ∃ n, (C n).MetricCrooked ε)
    {A B : Set Y} (hAcompact : IsCompact A) (hA : IsPreconnected A)
    (hBcompact : IsCompact B) (hB : IsPreconnected B)
    (hAK : A ⊆ K) (hBK : B ⊆ K) (hAB : (A ∩ B).Nonempty) : A ⊆ B ∨ B ⊆ A := by
  classical
  by_contra! hn
  obtain ⟨x, hxA, hxB⟩ := Set.not_subset.mp hn.1
  obtain ⟨y, hyB, hyA⟩ := Set.not_subset.mp hn.2
  obtain ⟨r, hr, hrball⟩ := Metric.isOpen_iff.mp hBcompact.isClosed.isOpen_compl x hxB
  obtain ⟨s, hs, hsball⟩ := Metric.isOpen_iff.mp hAcompact.isClosed.isOpen_compl y hyA
  obtain ⟨n, hCn⟩ := hcrooked (min r s) (lt_min hr hs)
  have hAC : A ⊆ (C n).support := hAK.trans (hcover n)
  have hBC : B ⊆ (C n).support := hBK.trans (hcover n)
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hAC hxA)
  obtain ⟨j, hyj⟩ := mem_iUnion.mp (hBC hyB)
  have hnear : (∃ a ∈ A, dist a y < min r s) ∨ ∃ b ∈ B, dist b x < min r s := by
    rcases le_total i j with hij | hji
    · exact hCn.near_endpoint hA hB hAC hBC hAB hij hxA hxi hyB hyj
    · exact (hCn.near_endpoint hB hA hBC hAC (by simpa [inter_comm] using hAB)
        hji hyB hyj hxA hxi).symm
  rcases hnear with ⟨a, haA, ha⟩ | ⟨b, hbB, hb⟩
  · exact hsball (ha.trans_le (min_le_right r s)) haA
  · exact hrball (hb.trans_le (min_le_left r s)) hbB

/-- Every subcontinuum of an arbitrarily crooked chain-covered set is indecomposable. -/
theorem indecomposable_subcontinuum_of_metricCrooked {K : Set Y} (C : ℕ → OpenChain Y)
    (hcover : ∀ n, K ⊆ (C n).support)
    (hcrooked : ∀ ε > 0, ∃ n, (C n).MetricCrooked ε)
    {S A B : Set Y} (hS : IsPreconnected S) (hSK : S ⊆ K)
    (hAcompact : IsCompact A) (hA : IsPreconnected A)
    (hBcompact : IsCompact B) (hB : IsPreconnected B) (hunion : S = A ∪ B) :
    S = A ∨ S = B := by
  have hAS : A ⊆ S := hunion ▸ subset_union_left
  have hBS : B ⊆ S := hunion ▸ subset_union_right
  rcases (A ∩ B).eq_empty_or_nonempty with hempty | hnonempty
  · have hdis : Disjoint A B := disjoint_iff_inter_eq_empty.mpr hempty
    have hsplit := (isPreconnected_iff_subset_of_disjoint_closed.mp hS)
      A B hAcompact.isClosed hBcompact.isClosed (by rw [hunion])
      (by simp [hempty])
    exact hsplit.imp (fun h ↦ h.antisymm hAS) (fun h ↦ h.antisymm hBS)
  · rcases nested_subcontinua_of_metricCrooked C hcover hcrooked
      hAcompact hA hBcompact hB (hAS.trans hSK) (hBS.trans hSK) hnonempty with h | h
    · exact Or.inr (hunion.trans (union_eq_right.mpr h))
    · exact Or.inl (hunion.trans (union_eq_left.mpr h))

end TopologyByExample.PseudoArcChains
